// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-044: FSL readers consume package vocabulary and never carry its spellings.

use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

use syn::{
    spanned::Spanned, visit::Visit, Attribute, Expr, ExprCall, ExprMatch, File, Lit, Macro, Member,
};

use crate::error::{Error, Result};

mod data;
use data::CHECKED_OCCURRENCE_ROLE_READER_CALLS;

#[derive(Default)]
struct Findings {
    role_calls: Vec<(String, usize)>,
    reader_spellings: Vec<(String, usize)>,
    checked_occurrence_role_reader_allowlist_matches: bool,
}

#[derive(Default)]
struct SourceScan {
    relative: String,
    role_calls: BTreeMap<String, usize>,
    function_stack: Vec<String>,
    reader_spellings: Vec<usize>,
}

impl<'ast> Visit<'ast> for SourceScan {
    fn visit_expr_call(&mut self, call: &'ast ExprCall) {
        if is_occurrence_role_decoder(&call.func) {
            *self
                .role_calls
                .entry(self.function_stack.join("::"))
                .or_default() += 1;
        }
        syn::visit::visit_expr_call(self, call);
    }

    fn visit_item_fn(&mut self, function: &'ast syn::ItemFn) {
        if is_test_cfg(&function.attrs) {
            return;
        }
        self.function_stack.push(function.sig.ident.to_string());
        syn::visit::visit_item_fn(self, function);
        self.function_stack.pop();
    }

    fn visit_impl_item_fn(&mut self, function: &'ast syn::ImplItemFn) {
        if is_test_cfg(&function.attrs) {
            return;
        }
        self.function_stack.push(function.sig.ident.to_string());
        syn::visit::visit_impl_item_fn(self, function);
        self.function_stack.pop();
    }

    fn visit_trait_item_fn(&mut self, function: &'ast syn::TraitItemFn) {
        if is_test_cfg(&function.attrs) {
            return;
        }
        self.function_stack.push(function.sig.ident.to_string());
        syn::visit::visit_trait_item_fn(self, function);
        self.function_stack.pop();
    }

    fn visit_expr_binary(&mut self, expr: &'ast syn::ExprBinary) {
        if is_wire_member(&expr.left) && is_string_literal(&expr.right)
            || is_wire_member(&expr.right) && is_string_literal(&expr.left)
        {
            self.reader_spellings.push(expr.span().start().line);
        }
        syn::visit::visit_expr_binary(self, expr);
    }

    fn visit_expr_assign(&mut self, expr: &'ast syn::ExprAssign) {
        if is_wire_member(&expr.left) && is_string_literal(&expr.right) {
            self.reader_spellings.push(expr.span().start().line);
        }
        syn::visit::visit_expr_assign(self, expr);
    }

    fn visit_expr_match(&mut self, expr: &'ast ExprMatch) {
        if is_wire_member(&expr.expr) {
            for arm in &expr.arms {
                if pattern_has_string(&arm.pat) {
                    self.reader_spellings.push(arm.pat.span().start().line);
                }
            }
        }
        syn::visit::visit_expr_match(self, expr);
    }

    fn visit_macro(&mut self, mac: &'ast Macro) {
        if macro_compares_wire_spelling(mac) {
            self.reader_spellings.push(mac.span().start().line);
        }
        syn::visit::visit_macro(self, mac);
    }

    fn visit_item_mod(&mut self, module: &'ast syn::ItemMod) {
        if is_test_cfg(&module.attrs) {
            return;
        }
        syn::visit::visit_item_mod(self, module);
    }
}

fn is_test_cfg(attributes: &[Attribute]) -> bool {
    attributes.iter().any(|attribute| {
        attribute.path().is_ident("cfg")
            && matches!(
                &attribute.meta,
                syn::Meta::List(list) if list.tokens.to_string() == "test"
            )
    })
}

fn macro_compares_wire_spelling(mac: &Macro) -> bool {
    let name = mac
        .path
        .segments
        .last()
        .map(|segment| segment.ident.to_string());
    if !matches!(
        name.as_deref(),
        Some("matches" | "assert_eq" | "assert_ne" | "debug_assert_eq" | "debug_assert_ne")
    ) {
        return false;
    }

    let mut arguments = Vec::new();
    let mut current = proc_macro2::TokenStream::new();
    for token in mac.tokens.clone() {
        if matches!(&token, proc_macro2::TokenTree::Punct(punct) if punct.as_char() == ',') {
            arguments.push(std::mem::take(&mut current));
        } else {
            current.extend(std::iter::once(token));
        }
    }
    arguments.push(current);

    let has_wire_member = arguments.iter().any(|tokens| {
        syn::parse2::<Expr>(tokens.clone()).is_ok_and(|expression| is_wire_member(&expression))
    });
    let has_string = arguments
        .iter()
        .any(|tokens| tokens.clone().into_iter().any(token_contains_string));
    has_wire_member && has_string
}

fn token_contains_string(token: proc_macro2::TokenTree) -> bool {
    match token {
        proc_macro2::TokenTree::Literal(literal) => {
            syn::parse_str::<syn::LitStr>(&literal.to_string()).is_ok()
        }
        proc_macro2::TokenTree::Group(group) => {
            group.stream().into_iter().any(token_contains_string)
        }
        _ => false,
    }
}

fn is_occurrence_role_decoder(expr: &Expr) -> bool {
    let Expr::Path(path) = expr else { return false };
    let segments = &path.path.segments;
    segments.len() >= 2
        && segments[segments.len() - 2].ident == "CheckedOccurrenceRole"
        && segments[segments.len() - 1].ident == "from_wire"
}

fn is_wire_member(mut expr: &Expr) -> bool {
    loop {
        expr = match expr {
            Expr::Field(field) => {
                return matches!(
                    &field.member,
                    Member::Named(name)
                        if matches!(
                            name.to_string().as_str(),
                            "node_tag" | "semantic_form" | "operation_identity" | "role"
                        )
                )
            }
            Expr::MethodCall(call)
                if matches!(call.method.to_string().as_str(), "as_str" | "to_string") =>
            {
                &call.receiver
            }
            Expr::Paren(paren) => &paren.expr,
            Expr::Reference(reference) => &reference.expr,
            _ => return false,
        };
    }
}

fn is_string_literal(expr: &Expr) -> bool {
    matches!(expr, Expr::Lit(lit) if matches!(lit.lit, Lit::Str(_)))
}

fn pattern_has_string(pattern: &syn::Pat) -> bool {
    let mut pending = vec![pattern];
    while let Some(pattern) = pending.pop() {
        match pattern {
            syn::Pat::Lit(lit) if matches!(lit.lit, Lit::Str(_)) => return true,
            syn::Pat::Or(or) => pending.extend(&or.cases),
            syn::Pat::Paren(paren) => pending.push(&paren.pat),
            syn::Pat::Reference(reference) => pending.push(&reference.pat),
            _ => {}
        }
    }
    false
}

fn collect_rust_files(root: &Path, files: &mut Vec<PathBuf>) -> Result<()> {
    let mut pending = vec![root.to_path_buf()];
    while let Some(directory) = pending.pop() {
        let entries = fs::read_dir(&directory).map_err(|error| Error::io(&directory, error))?;
        for entry in entries {
            let entry = entry.map_err(|error| Error::io(&directory, error))?;
            let path = entry.path();
            let kind = entry.file_type().map_err(|error| Error::io(&path, error))?;
            if kind.is_dir() {
                if path.file_name().is_none_or(|name| name != "tests") {
                    pending.push(path);
                }
            } else if kind.is_file()
                && path.extension().is_some_and(|extension| extension == "rs")
                && path.file_name().is_none_or(|name| name != "tests.rs")
            {
                files.push(path);
            }
        }
    }
    Ok(())
}

fn scan_file(root: &Path, path: &Path) -> Result<SourceScan> {
    let relative = path
        .strip_prefix(root)
        .expect("walked below root")
        .to_string_lossy()
        .replace('\\', "/");
    let source = fs::read_to_string(path).map_err(|error| Error::io(path, error))?;
    let file: File = syn::parse_file(&source).map_err(|error| Error::source_parse(path, error))?;
    let mut scan = SourceScan {
        relative,
        ..SourceScan::default()
    };
    scan.visit_file(&file);
    Ok(scan)
}

fn inspect(root: &Path) -> Result<Findings> {
    let mut files = Vec::new();
    for crate_name in [
        "fsl-package",
        "fsl-package-read",
        "fsl-replay",
        "fsl-replay-base",
        "fsl-replay-spine",
        "fsl-replay-certificate-check",
        "fsl-replay-engine",
        "fsl-replay-clause",
        "fsl-replay-settle",
        "fsl-replay-outcome",
        "fsl-replay-planner",
        "fsl-eval",
        "fsl-command",
        "fsl-analyze",
    ] {
        let source = root.join(crate_name).join("src");
        if !source.is_dir() {
            return Err(Error::new(
                crate::error::Code::Io,
                format!("missing FSL source directory {}", source.display()),
            ));
        }
        collect_rust_files(&source, &mut files)?;
    }
    files.sort();

    let mut scans = Vec::with_capacity(files.len());
    for file in files {
        scans.push(scan_file(root, &file)?);
    }

    let mut actual_role_calls = BTreeMap::new();
    let mut findings = Findings::default();
    for scan in scans {
        for (function, count) in scan.role_calls {
            let site = format!("{}::{function}", scan.relative);
            findings.role_calls.push((site.clone(), count));
            actual_role_calls.insert(site, count);
        }
        if !scan.reader_spellings.is_empty()
            && !is_emitter(&scan.relative)
            && !is_source_semantic_form_reader(&scan.relative)
        {
            findings.reader_spellings.extend(
                scan.reader_spellings
                    .into_iter()
                    .map(|line| (scan.relative.clone(), line)),
            );
        }
    }
    findings.checked_occurrence_role_reader_allowlist_matches =
        checked_occurrence_role_reader_calls_match(&actual_role_calls);
    Ok(findings)
}

fn role_call_map(calls: &[(&str, &str, usize)]) -> BTreeMap<String, usize> {
    calls
        .iter()
        .map(|(path, function, count)| (format!("{path}::{function}"), *count))
        .collect()
}

fn is_emitter(path: &str) -> bool {
    path.starts_with("fsl-package/src/emit/") || path == "fsl-package/src/emit.rs"
}

fn checked_occurrence_role_reader_calls_match(actual: &BTreeMap<String, usize>) -> bool {
    actual == &role_call_map(CHECKED_OCCURRENCE_ROLE_READER_CALLS)
}

fn is_source_semantic_form_reader(path: &str) -> bool {
    matches!(
        path,
        "fsl-command/src/command/model_based_test.rs"
            | "fsl-package/src/protocol_activation.rs"
            | "fsl-package/src/source_operation.rs"
            | "fsl-package-read/src/source_operation.rs"
    )
}

/// Check ADR-044's reader vocabulary boundary and fixed role-decoder sites.
pub fn run(root: &Path) -> Result<(String, bool)> {
    let findings = inspect(root)?;
    let passed = findings.checked_occurrence_role_reader_allowlist_matches
        && findings.reader_spellings.is_empty();
    let mut report = String::from("ADR-044 package wire reader rules\n");
    report.push_str(if findings.reader_spellings.is_empty() {
        "  reader spelling comparisons: PASS (0)\n"
    } else {
        "  reader spelling comparisons: FAIL\n"
    });
    for (path, line) in &findings.reader_spellings {
        report.push_str(&format!("    {path}:{line}\n"));
    }
    if !findings.checked_occurrence_role_reader_allowlist_matches {
        let actual = findings
            .role_calls
            .iter()
            .map(|(path, count)| format!("{path}={count}"))
            .collect::<Vec<_>>()
            .join(", ");
        report.push_str(&format!(
            "  CheckedOccurrenceRole::from_wire reader allowlist: FAIL (found [{actual}])\n"
        ));
    } else {
        let readers: usize = CHECKED_OCCURRENCE_ROLE_READER_CALLS
            .iter()
            .map(|(_, _, count)| count)
            .sum();
        report.push_str(&format!(
            "  CheckedOccurrenceRole::from_wire: PASS ({readers} fixed reader calls)\n"
        ));
    }
    Ok((report, passed))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn guards_reader_vocabulary_edges() {
        let role: Expr = syn::parse_quote!(CheckedOccurrenceRole::from_wire(text));
        let unrelated: Expr = syn::parse_quote!(OtherRole::from_wire(text));
        let Expr::Call(role) = role else {
            unreachable!()
        };
        let Expr::Call(unrelated) = unrelated else {
            unreachable!()
        };
        assert!(is_occurrence_role_decoder(role.func.as_ref()));
        assert!(!is_occurrence_role_decoder(unrelated.func.as_ref()));
        let compared: Expr = syn::parse_quote!(node.semantic_form == "map_value");
        let chained: Expr = syn::parse_quote!(node.semantic_form.as_str() == "map_value");
        let matched: Expr = syn::parse_quote!(match node.node_tag {
            "expression" => 1,
            _ => 0,
        });
        let macro_comparison: Expr =
            syn::parse_quote!(matches!(node.node_tag.as_str(), "expression" | "value"));
        let diagnostic_macro: Expr = syn::parse_quote!(format!("{:?}", node.node_tag));
        let source_role: Expr = syn::parse_quote!(origin.role().as_str() == "claim");
        let mut binary = SourceScan::default();
        binary.visit_expr(&compared);
        let mut method_chain = SourceScan::default();
        method_chain.visit_expr(&chained);
        let mut matching = SourceScan::default();
        matching.visit_expr(&matched);
        let mut macro_matching = SourceScan::default();
        macro_matching.visit_expr(&macro_comparison);
        let mut diagnostic = SourceScan::default();
        diagnostic.visit_expr(&diagnostic_macro);
        let mut source_semantic = SourceScan::default();
        source_semantic.visit_expr(&source_role);
        assert_eq!(binary.reader_spellings.len(), 1);
        assert_eq!(matching.reader_spellings.len(), 1);
        assert_eq!(method_chain.reader_spellings.len(), 1);
        assert_eq!(macro_matching.reader_spellings.len(), 1);
        assert!(diagnostic.reader_spellings.is_empty());
        assert!(source_semantic.reader_spellings.is_empty());
    }

    #[test]
    fn allows_only_the_named_checked_occurrence_role_reader_calls() {
        let expected = role_call_map(CHECKED_OCCURRENCE_ROLE_READER_CALLS);
        assert_eq!(expected.values().sum::<usize>(), 10);
        assert!(checked_occurrence_role_reader_calls_match(&expected));

        let mut producer_call = expected.clone();
        producer_call.insert("fsl-package/src/emit.rs::checked_occurrence".to_owned(), 1);
        assert!(!checked_occurrence_role_reader_calls_match(&producer_call));

        let mut moved_call = expected;
        moved_call.remove("fsl-package-read/src/read/hyper_root.rs::resolve_hyper_root");
        moved_call.insert(
            "fsl-package/src/read/hyper_root.rs::resolve_hyper_root".to_owned(),
            1,
        );
        assert!(!checked_occurrence_role_reader_calls_match(&moved_call));
    }
}
