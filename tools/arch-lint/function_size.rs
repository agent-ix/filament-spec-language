// SPDX-License-Identifier: AGPL-3.0-or-later
//! Syntax-based counting for the workspace function-size ratchet (QSL-4399).
//!
//! The scan parses with `syn`, so a line count is the span of the function
//! item, not a text heuristic. It reads free functions, methods, trait default
//! methods and nested functions, and skips `#[cfg(test)]` items, `#[test]`
//! functions and `tests` and `*_tests` files.
//!
//! The workspace scanner supplies every member's `src` tree. A function's
//! span runs from its signature to its closing brace.

use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::walk::has_cfg_test;

/// The most lines a non-test function may span.
pub const MAX_LINES: usize = 300;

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
    Ok(scan_parsed(&file))
}

/// Every non-test function of an already parsed source file, in line order.
pub fn scan_parsed(file: &syn::File) -> Vec<Function> {
    let mut scan = Scan::default();
    scan.visit_file(file);
    scan.functions.sort_by_key(|function| function.line);
    scan.functions
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::scan_source;

    #[trace("NFR-146-AC-2")]
    #[test]
    fn spans_run_from_signature_to_closing_brace_and_tests_are_skipped() {
        let source = "fn a() {\n    let x = 1;\n}\nstruct S;\nimpl S {\n    fn b(&self) {\n        ()\n    }\n}\n#[cfg(test)]\nmod tests {\n    fn c() {}\n}\n#[test]\nfn d() {}\n";
        let found = scan_source(source).expect("parses");
        let shown: Vec<_> = found.iter().map(|f| (f.name.as_str(), f.lines)).collect();
        assert_eq!(shown, [("a", 3), ("b", 3)]);
    }
}
