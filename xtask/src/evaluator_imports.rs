// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-2's source guard for the evaluator's checker dependency.

use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

use ix_trace_rs::implements;
use proc_macro2::Span;
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::UseTree;

use crate::definition_scan::has_cfg_test;
use crate::error::{Error, Result};

const ALLOWED_CHECK_ITEMS: [&str; 2] = ["ValueFunctionFamily", "ProtocolClauseFamily"];

/// A shipped `fsl-eval` source path into the check module outside the allowlist.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Finding {
    /// The file, relative to the workspace root.
    pub file: String,
    /// The 1-based line containing the forbidden path.
    pub line: usize,
    /// The path or imported item that crosses the boundary.
    pub item: String,
}

impl fmt::Display for Finding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}:{}: forbidden fsl_semantics::check path `{}`",
            self.file, self.line, self.item
        )
    }
}

/// Scan shipped `fsl-eval/src` Rust files for checker paths outside the two-family surface.
#[implements("FR-400-AC-2")]
pub fn scan(root: &Path) -> Result<Vec<Finding>> {
    let source_root = root.join("fsl-eval/src");
    let mut files = Vec::new();
    collect_rust_files(&source_root, &mut files)?;
    files.sort();

    let mut findings = Vec::new();
    for path in files {
        let source = fs::read_to_string(&path).map_err(|source| Error::io(&path, source))?;
        let parsed = syn::parse_file(&source).map_err(|source| Error::ImportGraphParse {
            path: path.clone(),
            source,
        })?;
        let file = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .into_owned();
        let mut visitor = ImportVisitor {
            file,
            findings: Vec::new(),
        };
        visitor.visit_file(&parsed);
        findings.extend(visitor.findings);
    }
    findings.sort_by(|left, right| {
        (&left.file, left.line, &left.item).cmp(&(&right.file, right.line, &right.item))
    });
    findings.dedup();
    Ok(findings)
}

fn collect_rust_files(directory: &Path, files: &mut Vec<PathBuf>) -> Result<()> {
    for entry in fs::read_dir(directory).map_err(|source| Error::Io {
        path: directory.to_path_buf(),
        source,
    })? {
        let entry = entry.map_err(|source| Error::Io {
            path: directory.to_path_buf(),
            source,
        })?;
        let path = entry.path();
        if path.is_dir() {
            collect_rust_files(&path, files)?;
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            files.push(path);
        }
    }
    Ok(())
}

struct ImportVisitor {
    file: String,
    findings: Vec<Finding>,
}

impl ImportVisitor {
    fn record(&mut self, span: Span, path: &[String]) {
        if path
            .first()
            .is_some_and(|segment| segment == "fsl_semantics")
            && path.get(1).is_some_and(|segment| segment == "check")
            && !(path.len() == 3 && ALLOWED_CHECK_ITEMS.contains(&path[2].as_str()))
        {
            self.findings.push(Finding {
                file: self.file.clone(),
                line: span.start().line,
                item: path.join("::"),
            });
        }
    }

    fn record_use_tree(&mut self, tree: &UseTree, prefix: &mut Vec<String>) {
        match tree {
            UseTree::Path(path) => {
                prefix.push(path.ident.to_string());
                self.record_use_tree(&path.tree, prefix);
                prefix.pop();
            }
            UseTree::Name(name) => {
                prefix.push(name.ident.to_string());
                self.record(tree.span(), prefix);
                prefix.pop();
            }
            UseTree::Rename(rename) => {
                prefix.push(rename.ident.to_string());
                self.record(tree.span(), prefix);
                prefix.pop();
            }
            UseTree::Glob(_) => {
                prefix.push("*".to_owned());
                self.record(tree.span(), prefix);
                prefix.pop();
            }
            UseTree::Group(group) => {
                for tree in &group.items {
                    self.record_use_tree(tree, prefix);
                }
            }
        }
    }
}

impl<'ast> Visit<'ast> for ImportVisitor {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_item_mod(self, node);
        }
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_item_fn(self, node);
        }
    }

    fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
        if !has_cfg_test(&node.attrs) {
            self.record_use_tree(&node.tree, &mut Vec::new());
        }
    }

    fn visit_path(&mut self, node: &'ast syn::Path) {
        let segments = node
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect::<Vec<_>>();
        self.record(node.span(), &segments);
        syn::visit::visit_path(self, node);
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;

    use ix_trace_rs::trace;

    use super::*;

    fn workspace_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("xtask has a parent directory")
            .to_path_buf()
    }

    fn scan_text(source: &str) -> Vec<Finding> {
        let file = syn::parse_file(source).expect("fixture parses");
        let mut visitor = ImportVisitor {
            file: "fsl-eval/src/planted.rs".to_owned(),
            findings: Vec::new(),
        };
        visitor.visit_file(&file);
        visitor.findings
    }

    #[trace("FR-400-AC-2")]
    #[test]
    fn planted_checker_import_is_reported_with_file_and_line() {
        let findings = scan_text(
            "use fsl_semantics::check::{ValueFunctionFamily, PackageDeclarations};\n\
             #[cfg(test)]\n\
             mod tests {\n\
                 use fsl_semantics::check::PackageDeclarations;\n\
             }\n",
        );

        assert_eq!(
            findings,
            vec![Finding {
                file: "fsl-eval/src/planted.rs".to_owned(),
                line: 1,
                item: "fsl_semantics::check::PackageDeclarations".to_owned(),
            }]
        );
    }

    #[trace("FR-400-AC-2")]
    #[test]
    fn shipped_fsl_eval_sources_use_only_the_allowed_check_items() {
        let findings = scan(&workspace_root()).expect("source scan succeeds");
        assert!(
            findings.is_empty(),
            "{}",
            findings
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n")
        );
    }

    #[trace("FR-400-AC-2")]
    #[test]
    fn scan_accepts_a_temporary_source_tree() {
        let root = tempfile::tempdir().expect("temporary root");
        let source = root.path().join("fsl-eval/src/planted.rs");
        fs::create_dir_all(source.parent().expect("source parent"))
            .expect("create source directory");
        fs::write(&source, "use fsl_semantics::check::PackageDeclarations;\n")
            .expect("write planted source");

        assert_eq!(
            scan(root.path()).expect("scan temporary source"),
            vec![Finding {
                file: "fsl-eval/src/planted.rs".to_owned(),
                line: 1,
                item: "fsl_semantics::check::PackageDeclarations".to_owned(),
            }]
        );
    }
}
