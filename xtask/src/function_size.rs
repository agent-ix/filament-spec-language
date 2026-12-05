// SPDX-License-Identifier: AGPL-3.0-or-later
//! `cargo xtask function-size [<crate-dir>...]` (QSL-4184): fails when a
//! non-test function in `<crate-dir>/src` is longer than [`MAX_LINES`] lines,
//! from its signature to its closing brace. There is no allow-list.
//!
//! The scan parses with `syn`, so a line count is the span of the function
//! item, not a text heuristic. It reads free functions, methods, trait default
//! methods and nested functions, and skips `#[cfg(test)]` items, `#[test]`
//! functions and `tests` and `*_tests` files.
//!
//! With no operand the scan covers [`DEFAULT_CRATES`]. Each crate's split
//! lands in its own pull request, so a crate joins that list in the pull
//! request that brings its last function under the limit; the last of them
//! makes the default the whole workspace.

use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::definition_scan::has_cfg_test;
use crate::error::{Error, Result};
use crate::limit_literals::production_files;

/// The most lines a non-test function may span.
pub const MAX_LINES: usize = 1_000;

/// The crates scanned when the command names none.
pub const DEFAULT_CRATES: &[&str] = &["fsl-semantics", "fsl-conformance", "fsl-replay"];

/// One function and the lines it spans.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Function {
    /// The function's name.
    pub name: String,
    /// 1-based line of its signature.
    pub line: usize,
    /// Lines from the signature to the closing brace, both included.
    pub lines: usize,
}

#[derive(Default)]
struct Scan {
    functions: Vec<Function>,
}

impl Scan {
    fn record(&mut self, sig: &syn::Signature, block: &syn::Block) {
        let start = sig.span().start().line;
        let end = block.brace_token.span.close().end().line;
        self.functions.push(Function {
            name: sig.ident.to_string(),
            line: start,
            lines: end - start + 1,
        });
    }
}

fn is_test(attrs: &[syn::Attribute]) -> bool {
    has_cfg_test(attrs) || attrs.iter().any(|attr| attr.path().is_ident("test"))
}

impl<'ast> Visit<'ast> for Scan {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if !is_test(&node.attrs) {
            syn::visit::visit_item_mod(self, node);
        }
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        if !is_test(&node.attrs) {
            syn::visit::visit_item_impl(self, node);
        }
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        if !is_test(&node.attrs) {
            self.record(&node.sig, &node.block);
            syn::visit::visit_item_fn(self, node);
        }
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        if !is_test(&node.attrs) {
            self.record(&node.sig, &node.block);
            syn::visit::visit_impl_item_fn(self, node);
        }
    }

    fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
        if is_test(&node.attrs) {
            return;
        }
        if let Some(block) = &node.default {
            self.record(&node.sig, block);
        }
        syn::visit::visit_trait_item_fn(self, node);
    }
}

/// Every non-test function of one source text, in line order.
///
/// # Errors
///
/// The `syn` error of a text that does not parse.
pub fn scan_source(source: &str) -> std::result::Result<Vec<Function>, syn::Error> {
    let file = syn::parse_file(source)?;
    let mut scan = Scan::default();
    scan.visit_file(&file);
    scan.functions.sort_by_key(|function| function.line);
    Ok(scan.functions)
}

/// Scan `<crate>/src` of each named crate (the default crates when none) and
/// fail when a non-test function is over [`MAX_LINES`].
///
/// # Errors
///
/// A source root that cannot be read or a file that does not parse, or
/// [`Error::FunctionSizeFound`] listing each function over the limit.
pub fn run(workspace_root: &Path, crates: &[String]) -> Result<String> {
    let crates: Vec<String> = if crates.is_empty() {
        DEFAULT_CRATES
            .iter()
            .map(|name| (*name).to_owned())
            .collect()
    } else {
        crates.to_vec()
    };
    let mut report = String::new();
    let mut problems = Vec::new();
    let mut checked = 0_usize;
    for name in &crates {
        let mut files = Vec::new();
        production_files(&workspace_root.join(name).join("src"), &mut files)?;
        for path in files {
            let source = fs::read_to_string(&path).map_err(|source| Error::io(&path, source))?;
            let functions = scan_source(&source).map_err(|source| Error::ImportGraphParse {
                path: path.clone(),
                source,
            })?;
            let shown = path.strip_prefix(workspace_root).unwrap_or(&path);
            for function in functions {
                checked += 1;
                if function.lines > MAX_LINES {
                    problems.push(format!(
                        "{}:{}: fn {} is {} lines; the limit is {MAX_LINES}",
                        shown.display(),
                        function.line,
                        function.name,
                        function.lines
                    ));
                }
            }
        }
    }
    let _ = writeln!(
        report,
        "function-size: {checked} functions in {} crates, {} over {MAX_LINES} lines",
        crates.len(),
        problems.len()
    );
    if problems.is_empty() {
        return Ok(report);
    }
    problems.push(report);
    Err(Error::FunctionSizeFound {
        summary: problems.join("\n"),
    })
}

#[cfg(test)]
mod tests {
    use super::scan_source;

    #[test]
    fn spans_run_from_signature_to_closing_brace_and_tests_are_skipped() {
        let source = "fn a() {\n    let x = 1;\n}\nstruct S;\nimpl S {\n    fn b(&self) {\n        ()\n    }\n}\n#[cfg(test)]\nmod tests {\n    fn c() {}\n}\n#[test]\nfn d() {}\n";
        let found = scan_source(source).expect("parses");
        let shown: Vec<_> = found.iter().map(|f| (f.name.as_str(), f.lines)).collect();
        assert_eq!(shown, [("a", 3), ("b", 3)]);
    }
}
