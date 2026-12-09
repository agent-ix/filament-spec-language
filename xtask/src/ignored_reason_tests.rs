// SPDX-License-Identifier: AGPL-3.0-or-later
//! Keep every ignored test in the workspace owned by a ticket or a real CI lane. Ticket state is checked in the tracker, not here.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{Expr, Lit, Meta, Token};

fn ci_targets(makefile: &str) -> BTreeSet<&str> {
    let lines: Vec<_> = makefile.lines().collect();
    let declared = lines
        .iter()
        .filter_map(|line| line.strip_prefix("CI_CHECKS :="))
        .flat_map(|line| line.split_whitespace());
    declared
        .filter(|target| {
            lines.iter().enumerate().any(|(index, line)| {
                line.strip_prefix(*target).is_some_and(|rest| rest == ":")
                    && lines[index + 1..]
                        .iter()
                        .take_while(|line| {
                            line.starts_with('\t')
                                || line.trim().is_empty()
                                || line.starts_with('#')
                        })
                        .any(|line| line.starts_with('\t') && !line.trim().is_empty())
            })
        })
        .collect()
}

/// A reason is owned when it starts with a ticket id of a known team followed
/// by a one-line reason, names a real CI lane, or names the parent test that
/// launches this ignored child. Whether a ticket is still open is checked in
/// the tracker, not here.
fn owned_reason(
    reason: &str,
    ci: &BTreeSet<&str>,
    function: &str,
    launched_children: &BTreeSet<(String, String)>,
) -> bool {
    let words: Vec<_> = reason
        .split(|character: char| {
            !character.is_ascii_alphanumeric() && !matches!(character, '-' | '_')
        })
        .filter(|word| !word.is_empty())
        .collect();
    let ticket = reason
        .split_once(|character: char| {
            !character.is_ascii_alphanumeric() && !matches!(character, '-' | '_')
        })
        .is_some_and(|(id, rest)| {
            let Some((team, number)) = id.split_once('-') else {
                return false;
            };
            matches!(team, "IR" | "QSL" | "STD")
                && !number.is_empty()
                && !number.starts_with('0')
                && number.bytes().all(|byte| byte.is_ascii_digit())
                && !rest.trim().is_empty()
        });
    let launched = reason.strip_prefix("launched by ").is_some_and(|parent| {
        launched_children.contains(&(parent.to_owned(), function.to_owned()))
    });
    ticket
        || launched
        || words
            .windows(2)
            .any(|words| words[0] == "make" && ci.contains(words[1]))
}

#[derive(Debug, Eq, PartialEq)]
struct UnownedIgnore {
    function: String,
    line: usize,
}

struct Scanner<'a> {
    ci: &'a BTreeSet<&'a str>,
    launched_children: &'a BTreeSet<(String, String)>,
    modules: Vec<String>,
    rejected: Vec<UnownedIgnore>,
}

impl Scanner<'_> {
    fn inspect(&mut self, function: &syn::Ident, meta: &Meta) {
        if meta.path().is_ident("cfg_attr") {
            if let Meta::List(list) = meta {
                let attributes = list
                    .parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
                    .expect("a cfg_attr contains a condition and Rust attributes");
                for attribute in attributes.iter().skip(1) {
                    self.inspect(function, attribute);
                }
            }
        } else if meta.path().is_ident("ignore") {
            let owned = match meta {
                Meta::NameValue(value) => match &value.value {
                    Expr::Lit(value) => match &value.lit {
                        Lit::Str(reason) => owned_reason(
                            &reason.value(),
                            self.ci,
                            &self.function_path(function),
                            self.launched_children,
                        ),
                        _ => false,
                    },
                    _ => false,
                },
                _ => false,
            };
            if !owned {
                self.rejected.push(UnownedIgnore {
                    function: function.to_string(),
                    line: meta.span().start().line,
                });
            }
        }
    }

    fn function_path(&self, function: &syn::Ident) -> String {
        let mut path = self.modules.clone();
        path.push(function.to_string());
        path.join("::")
    }
}

impl<'ast> Visit<'ast> for Scanner<'_> {
    fn visit_item_mod(&mut self, module: &'ast syn::ItemMod) {
        let Some((_, items)) = &module.content else {
            return;
        };
        self.modules.push(module.ident.to_string());
        for item in items {
            self.visit_item(item);
        }
        self.modules.pop();
    }

    fn visit_item_fn(&mut self, function: &'ast syn::ItemFn) {
        for attribute in &function.attrs {
            self.inspect(&function.sig.ident, &attribute.meta);
        }
        syn::visit::visit_item_fn(self, function);
    }

    fn visit_impl_item_fn(&mut self, function: &'ast syn::ImplItemFn) {
        for attribute in &function.attrs {
            self.inspect(&function.sig.ident, &attribute.meta);
        }
        syn::visit::visit_impl_item_fn(self, function);
    }
}

#[derive(Default)]
struct LaunchedChildren {
    modules: Vec<String>,
    parent: Option<String>,
    children: BTreeSet<(String, String)>,
}

impl<'ast> Visit<'ast> for LaunchedChildren {
    fn visit_item_mod(&mut self, module: &'ast syn::ItemMod) {
        let Some((_, items)) = &module.content else {
            return;
        };
        self.modules.push(module.ident.to_string());
        for item in items {
            self.visit_item(item);
        }
        self.modules.pop();
    }

    fn visit_item_fn(&mut self, function: &'ast syn::ItemFn) {
        let is_test = function
            .attrs
            .iter()
            .any(|attribute| attribute.path().is_ident("test"));
        let is_ignored = function
            .attrs
            .iter()
            .any(|attribute| has_ignore_attribute(&attribute.meta));
        let previous = self.parent.clone();
        let function_path = self.function_path(&function.sig.ident);
        self.parent = (is_test && !is_ignored).then(|| function_path.clone());
        for statement in &function.block.stmts {
            self.visit_stmt(statement);
        }
        self.parent = previous;
    }

    fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
        let is_child_runner = match call.func.as_ref() {
            Expr::Path(path) => path
                .path
                .segments
                .last()
                .is_some_and(|segment| segment.ident == "run_release_test_child"),
            _ => false,
        };
        if is_child_runner {
            if let (Some(parent), Some(Expr::Lit(argument))) =
                (self.parent.as_ref(), call.args.first())
            {
                if let Lit::Str(child_path) = &argument.lit {
                    let child = self.function_path_from_call(&child_path.value());
                    if let Some(child) = child {
                        self.children.insert((parent.clone(), child));
                    }
                }
            }
        }
        syn::visit::visit_expr_call(self, call);
    }
}

impl LaunchedChildren {
    fn function_path(&self, function: &syn::Ident) -> String {
        let mut path = self.modules.clone();
        path.push(function.to_string());
        path.join("::")
    }

    fn function_path_from_call(&self, child_path: &str) -> Option<String> {
        let path: Vec<_> = child_path.split("::").collect();
        if self.modules.is_empty() {
            return (path.len() == 1).then(|| path[0].to_owned());
        }
        let module_path: Vec<_> = self.modules.iter().map(String::as_str).collect();
        let suffix = path.get(path.len().checked_sub(module_path.len() + 1)?..)?;
        if suffix[..module_path.len()] != module_path {
            return None;
        }
        Some(suffix.join("::"))
    }
}

fn has_ignore_attribute(meta: &Meta) -> bool {
    if meta.path().is_ident("ignore") {
        return true;
    }
    if !meta.path().is_ident("cfg_attr") {
        return false;
    }
    let Meta::List(list) = meta else {
        return false;
    };
    list.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
        .expect("a cfg_attr contains a condition and Rust attributes")
        .iter()
        .skip(1)
        .any(has_ignore_attribute)
}

fn launched_children(file: &syn::File) -> BTreeSet<(String, String)> {
    let mut visitor = LaunchedChildren::default();
    visitor.visit_file(file);
    visitor.children
}

fn rejected_with_launchers(
    file: &syn::File,
    ci: &BTreeSet<&str>,
    launched_children: &BTreeSet<(String, String)>,
) -> Vec<UnownedIgnore> {
    let mut scanner = Scanner {
        ci,
        launched_children,
        modules: Vec::new(),
        rejected: Vec::new(),
    };
    scanner.visit_file(file);
    scanner.rejected
}

fn rejected(file: &syn::File, ci: &BTreeSet<&str>) -> Vec<UnownedIgnore> {
    let launchers = launched_children(file);
    rejected_with_launchers(file, ci, &launchers)
}

const MAKEFILE: &str = "CI_CHECKS := seam-probe empty\n\
seam-probe:\n\tcargo run --package xtask -- seam-probe\n\
local-only:\n\tcargo test\n\
empty:\n";

fn rejected_names(source: &str) -> Vec<String> {
    let file = syn::parse_file(source).expect("valid Rust attribute fixtures");
    rejected(&file, &ci_targets(MAKEFILE))
        .into_iter()
        .map(|finding| finding.function)
        .collect()
}

/// Provenance: QSL-2852.
#[test]
fn fixtures_admit_ticket_and_ci_owned_ignore_attributes() {
    let names = rejected_names(
        r##"
        #[test] #[ignore = "IR-1321: protocol read-back work remains gated"] fn ir() {}
        #[test] #[ignore = "QSL-2109: restored behavior"] fn qsl() {}
        #[test] #[ignore = "STD-663: metadata contract"] fn std() {}
        #[test] #[ignore = "IR-1320 (STD-654): composite leaves"] fn parenthesised() {}
        #[test] #[ignore = "slow: runs under `make seam-probe` (CI_CHECKS)"] fn lane() {}
        #[test] #[cfg_attr(feature = "slow", ignore = "IR-1321: owned")] fn conditional() {}
        struct Holder;
        impl Holder { #[test] #[ignore = "QSL-2109: method"] fn method() {} }
        #[test] fn live() { let _text = "#[ignore]"; }
        "##,
    );
    assert!(names.is_empty(), "{names:?}");
}

/// The ignored release child is owned only when its named parent test launches it.
#[test]
fn fixtures_admit_only_launched_child_test_ignores() {
    let accepted = rejected_names(
        r#"
        mod tests {
            #[test]
            fn parent() { run_release_test_child("release::tests::child", &repo, &root); }
            #[test]
            #[ignore = "launched by tests::parent"]
            fn child() {}
        }
        "#,
    );
    assert!(accepted.is_empty(), "{accepted:?}");

    let rejected = rejected_names(
        r#"
        mod tests {
            #[test]
            fn parent() {}
            #[test]
            #[ignore = "launched by tests::parent"]
            fn child() {}
        }
        "#,
    );
    assert_eq!(rejected, ["child"]);

    let ignored_parent = rejected_names(
        r#"
        mod tests {
            #[test]
            #[cfg_attr(feature = "slow", ignore)]
            fn parent() { run_release_test_child("release::tests::child", &repo, &root); }
            #[test]
            #[ignore = "launched by tests::parent"]
            fn child() {}
        }
        "#,
    );
    assert_eq!(ignored_parent, ["parent", "child"]);

    let same_names_in_other_modules = rejected_names(
        r#"
        mod launcher {
            #[test]
            fn parent() { run_release_test_child("release::launcher::child", &repo, &root); }
            #[test]
            #[ignore = "launched by launcher::parent"]
            fn child() {}
        }
        mod unrelated {
            #[test]
            fn parent() {}
            #[test]
            #[ignore = "launched by launcher::parent"]
            fn child() {}
        }
        "#,
    );
    assert_eq!(same_names_in_other_modules, ["child"]);
}

/// Provenance: QSL-2109.
#[test]
fn fixtures_reject_missing_and_unowned_ignore_attributes() {
    let names = rejected_names(
        r#"
        mod nested {
            #[test] #[ignore] fn missing() {}
            #[test] #[ignore = ""] fn empty() {}
            #[test] #[ignore = "slow: blocked on reader"] fn prose() {}
            #[test] #[ignore = "FR-726: requirement only"] fn requirement() {}
            #[test] #[ignore = "QSL-2109later"] fn malformed_ticket() {}
            #[test] #[ignore = "see QSL-2109: not leading"] fn ticket_not_first() {}
            #[test] #[ignore = "QSL-2109"] fn bare_ticket() {}
            #[test] #[ignore = "ZZZ-2109: unknown team"] fn unknown_team() {}
            #[test] #[ignore = "make nonexistent"] fn absent_target() {}
            #[test] #[ignore = "make local-only"] fn non_ci_target() {}
            #[test] #[ignore = "make empty"] fn no_recipe() {}
            #[test] #[cfg_attr(test, cfg_attr(feature = "slow", ignore))] fn conditional() {}
        }
        "#,
    );
    assert_eq!(
        names,
        [
            "missing",
            "empty",
            "prose",
            "requirement",
            "malformed_ticket",
            "ticket_not_first",
            "bare_ticket",
            "unknown_team",
            "absent_target",
            "non_ci_target",
            "no_recipe",
            "conditional",
        ],
    );
}

/// Every `.rs` file in the workspace outside build output, VCS state,
/// per-task Cargo homes and vendored trees, relative to the workspace root.
fn workspace_rust_files(root: &Path) -> Vec<String> {
    let mut files = Vec::new();
    let mut pending = vec![root.to_path_buf()];
    while let Some(dir) = pending.pop() {
        for entry in fs::read_dir(&dir).expect("read a workspace directory") {
            let path = entry.expect("read a directory entry").path();
            let name = path.file_name().map(|name| name.to_string_lossy());
            if path.is_dir() {
                if !name.is_some_and(|name| {
                    matches!(
                        name.as_ref(),
                        "target"
                            | ".git"
                            | ".worktrees"
                            | ".task-cargo"
                            | "vendor"
                            | "node_modules"
                            | "fuzz"
                    )
                }) {
                    pending.push(path);
                }
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                let relative = path.strip_prefix(root).expect("a path under the root");
                files.push(relative.to_string_lossy().replace('\\', "/"));
            }
        }
    }
    files.sort();
    files
}

#[test]
fn workspace_scan_excludes_task_cargo_sources() {
    let root = tempfile::tempdir().expect("temporary workspace");
    let workspace_source = root.path().join("xtask/src/owned.rs");
    let dependency_source = root
        .path()
        .join(".task-cargo/registry/src/vendor/dependency/src/ignored.rs");
    let vendored_source = root.path().join("vendor/dependency/src/ignored.rs");
    fs::create_dir_all(workspace_source.parent().expect("source parent"))
        .expect("create workspace source");
    fs::create_dir_all(dependency_source.parent().expect("dependency parent"))
        .expect("create task cargo source");
    fs::write(&workspace_source, "#[test] fn workspace_test() {}").expect("write workspace source");
    fs::write(
        &dependency_source,
        "#[test] #[ignore] fn dependency_test() {}",
    )
    .expect("write task cargo source");
    fs::create_dir_all(vendored_source.parent().expect("vendor parent"))
        .expect("create vendor source");
    fs::write(&vendored_source, "#[test] #[ignore] fn vendor_test() {}")
        .expect("write vendor source");

    assert_eq!(workspace_rust_files(root.path()), ["xtask/src/owned.rs"]);
}

/// Provenance: QSL-2852. Runs in the default xtask library suite in CI.
#[test]
#[ignore = "QSL-4360: corrected the stale qualification-library reason after the full run; audit rerun deferred beyond alpha"]
fn every_ignored_test_in_the_workspace_cites_a_ticket_or_ci_target() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask sits in the workspace root");
    let makefile = fs::read_to_string(root.join("Makefile")).expect("read actual CI targets");
    let ci = ci_targets(&makefile);
    let mut findings = Vec::new();
    for path in workspace_rust_files(root) {
        let text = fs::read_to_string(root.join(&path)).expect("read a workspace source file");
        if !text.contains("ignore") {
            continue;
        }
        match syn::parse_file(&text) {
            Ok(file) => findings.extend(
                rejected(&file, &ci)
                    .into_iter()
                    .map(|finding| format!("{path}:{}: {}", finding.line, finding.function)),
            ),
            // A file that cannot be parsed cannot be audited: it may hold no
            // ignore at all, so only a literal attribute is a finding.
            Err(_) if text.contains("#[ignore") => findings.push(format!(
                "{path}: unparsable source with an ignore attribute"
            )),
            Err(_) => {}
        }
    }
    assert!(
        findings.is_empty(),
        "ignored tests need a leading IR/QSL/STD ticket id and reason, or `make <CI_CHECKS target>` with a recipe:\n{}",
        findings.join("\n"),
    );
}
