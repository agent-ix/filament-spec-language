// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-2's source guard for the evaluator's checker dependency.

use std::fmt;
use std::path::Path;

use crate::walk::UseLeafKind;
use ix_trace_rs::implements;
use proc_macro2::Span;
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::UseTree;

use crate::error::Result;
use crate::typestate_scan::shipped_files;
use crate::walk::has_cfg_test;

const ALLOWED_CHECK_ITEMS: [&str; 2] = ["ValueFunctionFamily", "ProtocolClauseFamily"];
const WRONG_SNAPSHOT_CAUSE_PATH: [&str; 3] =
    ["filament_semantic_value", "call", "WrongSnapshotCause"];

/// One shipped `fsl-eval` source violation of the FR-400-AC-2 import boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Finding {
    /// The file, relative to the workspace root.
    pub file: String,
    /// The 1-based line containing the violation, when it has a source location.
    pub line: Option<usize>,
    /// The path or missing import that violates the boundary.
    pub item: String,
}

impl fmt::Display for Finding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(line) = self.line {
            write!(f, "{}:{}: {}", self.file, line, self.item)
        } else {
            write!(f, "{}: {}", self.file, self.item)
        }
    }
}

/// Scan shipped `fsl-eval/src` for disallowed imports and the required cause owner.
#[implements("FR-400-AC-2")]
pub fn scan(root: &Path) -> Result<Vec<Finding>> {
    let mut findings = Vec::new();
    let mut wrong_snapshot_cause_is_well_owned = false;
    for (file, parsed) in shipped_files(root, &["fsl-eval/src"])? {
        let mut visitor = ImportVisitor {
            file,
            findings: Vec::new(),
            wrong_snapshot_cause_is_well_owned: false,
        };
        visitor.visit_file(&parsed);
        wrong_snapshot_cause_is_well_owned |= visitor.wrong_snapshot_cause_is_well_owned;
        findings.extend(visitor.findings);
    }
    if !wrong_snapshot_cause_is_well_owned {
        findings.push(Finding {
            file: "fsl-eval/src".to_owned(),
            line: None,
            item: "missing required path `filament_semantic_value::call::WrongSnapshotCause`"
                .to_owned(),
        });
    }
    findings.sort_by(|left, right| {
        (&left.file, left.line, &left.item).cmp(&(&right.file, right.line, &right.item))
    });
    findings.dedup();
    Ok(findings)
}

/// Run FR-400-AC-2 and report any forbidden evaluator imports.
#[implements("FR-400-AC-2")]
pub fn run(root: &Path) -> Result<(String, bool)> {
    let findings = scan(root)?;
    let mut report = String::from("FR-400 evaluator import check\n");
    if findings.is_empty() {
        report.push_str("  PASS\n");
    } else {
        report.push_str("  FAIL\n");
        for finding in &findings {
            report.push_str(&format!("  {finding}\n"));
        }
    }
    Ok((report, findings.is_empty()))
}

struct ImportVisitor {
    file: String,
    findings: Vec<Finding>,
    wrong_snapshot_cause_is_well_owned: bool,
}

impl ImportVisitor {
    #[implements("FR-400-AC-2")]
    #[ix_trace_rs::string_edge]
    fn record(&mut self, span: Span, path: &[String]) {
        let is_checker_path = path
            .first()
            .is_some_and(|segment| segment == "fsl_semantics")
            && path.get(1).is_some_and(|segment| segment == "check");
        let is_allowed_check_item = path
            .get(2)
            .is_some_and(|item| ALLOWED_CHECK_ITEMS.contains(&item.as_str()));
        if is_checker_path && !is_allowed_check_item {
            self.push(span, path, "forbidden fsl_semantics::check path");
        }

        if path.first().is_some_and(|segment| segment == "fsl_forms") {
            self.push(span, path, "forbidden fsl_forms path");
        }

        if path
            .last()
            .is_some_and(|segment| segment == "WrongSnapshotCause")
        {
            if path
                .iter()
                .map(String::as_str)
                .eq(WRONG_SNAPSHOT_CAUSE_PATH)
            {
                self.wrong_snapshot_cause_is_well_owned = true;
            } else {
                self.push(
                    span,
                    path,
                    "WrongSnapshotCause must come from filament_semantic_value::call",
                );
            }
        }
    }

    #[implements("FR-400-AC-2")]
    fn push(&mut self, span: Span, path: &[String], reason: &str) {
        self.findings.push(Finding {
            file: self.file.clone(),
            line: Some(span.start().line),
            item: format!("{reason}: `{}`", path.join("::")),
        });
    }

    #[implements("FR-400-AC-2")]
    #[implements("FR-356-AC-10")]
    fn record_use_tree(&mut self, tree: &UseTree) {
        for leaf in crate::walk::use_leaves(tree) {
            let mut path: Vec<String> = leaf.prefix.iter().map(ToString::to_string).collect();
            let span = match leaf.kind {
                UseLeafKind::Name(name) => {
                    path.push(name.ident.to_string());
                    name.span()
                }
                UseLeafKind::Rename(rename) => {
                    path.push(rename.ident.to_string());
                    rename.span()
                }
                UseLeafKind::Glob(glob) => {
                    path.push("*".to_owned());
                    glob.span()
                }
            };
            self.record(span, &path);
        }
    }
}

impl<'ast> Visit<'ast> for ImportVisitor {
    #[implements("FR-400-AC-2")]
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_item_mod(self, node);
        }
    }

    #[implements("FR-400-AC-2")]
    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_item_fn(self, node);
        }
    }

    #[implements("FR-400-AC-2")]
    fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
        if !has_cfg_test(&node.attrs) {
            self.record_use_tree(&node.tree);
        }
    }

    #[implements("FR-400-AC-2")]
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
            .and_then(Path::parent)
            .expect("arch-lint has a workspace root parent")
            .to_path_buf()
    }

    fn scan_text(source: &str) -> Vec<Finding> {
        let file = syn::parse_file(source).expect("fixture parses");
        let mut visitor = ImportVisitor {
            file: "fsl-eval/src/planted.rs".to_owned(),
            findings: Vec::new(),
            wrong_snapshot_cause_is_well_owned: false,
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
                line: Some(1),
                item: "forbidden fsl_semantics::check path: `fsl_semantics::check::PackageDeclarations`".to_owned(),
            }]
        );
    }

    #[trace("FR-400-AC-2")]
    #[test]
    fn root_checked_graph_import_is_allowed() {
        assert!(scan_text("use fsl_semantics::CheckedGraph;\n").is_empty());
    }

    #[trace("FR-400-AC-2")]
    #[test]
    fn planted_forms_import_is_reported_with_file_and_line() {
        let findings = scan_text("use fsl_forms::Expression;\n");

        assert_eq!(
            findings,
            vec![Finding {
                file: "fsl-eval/src/planted.rs".to_owned(),
                line: Some(1),
                item: "forbidden fsl_forms path: `fsl_forms::Expression`".to_owned(),
            }]
        );
    }

    #[trace("FR-400-AC-2")]
    #[test]
    fn wrong_snapshot_cause_owner_is_reported_with_file_and_line() {
        let findings = scan_text("use another_crate::WrongSnapshotCause;\n");

        assert_eq!(
            findings,
            vec![Finding {
                file: "fsl-eval/src/planted.rs".to_owned(),
                line: Some(1),
                item: "WrongSnapshotCause must come from filament_semantic_value::call: `another_crate::WrongSnapshotCause`".to_owned(),
            }]
        );

        assert!(scan_text("use filament_semantic_value::call::WrongSnapshotCause;\n").is_empty());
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
            vec![
                Finding {
                    file: "fsl-eval/src".to_owned(),
                    line: None,
                    item: "missing required path `filament_semantic_value::call::WrongSnapshotCause`"
                        .to_owned(),
                },
                Finding {
                    file: "fsl-eval/src/planted.rs".to_owned(),
                    line: Some(1),
                    item: "forbidden fsl_semantics::check path: `fsl_semantics::check::PackageDeclarations`"
                        .to_owned(),
                },
            ]
        );
    }
}
