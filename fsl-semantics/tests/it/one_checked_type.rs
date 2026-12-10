// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-5: no checked body or record has an `evaluator_view`. The rule
//! that FSL holds no second `filament-checked` type is `arch-lint
//! canonical-types` (FR-272-AC-10).
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use ix_trace_rs::trace;
use syn::visit::Visit;

/// Method definitions named `evaluator_view` in `source`, as the type or
/// trait that holds each one.
fn evaluator_view_owners(source: &str) -> Vec<String> {
    struct Finder {
        owners: Vec<String>,
        current: Vec<String>,
    }
    impl<'ast> Visit<'ast> for Finder {
        fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
            let owner = match &*item.self_ty {
                syn::Type::Path(path) => path
                    .path
                    .segments
                    .last()
                    .map(|segment| segment.ident.to_string())
                    .unwrap_or_default(),
                _ => String::new(),
            };
            self.current.push(owner);
            syn::visit::visit_item_impl(self, item);
            self.current.pop();
        }
        fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
            self.current.push(item.ident.to_string());
            syn::visit::visit_item_trait(self, item);
            self.current.pop();
        }
        fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
            if item.sig.ident == "evaluator_view" {
                self.owners
                    .push(self.current.last().cloned().unwrap_or_default());
            }
        }
        fn visit_trait_item_fn(&mut self, item: &'ast syn::TraitItemFn) {
            if item.sig.ident == "evaluator_view" {
                self.owners
                    .push(self.current.last().cloned().unwrap_or_default());
            }
        }
        fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
            if item.sig.ident == "evaluator_view" {
                self.owners.push(String::new());
            }
        }
        fn visit_item_macro(&mut self, item: &'ast syn::ItemMacro) {
            let text = item.mac.tokens.to_string();
            let mut words = text.split_whitespace();
            while let Some(word) = words.next() {
                if word == "fn" && words.next() == Some("evaluator_view") {
                    self.owners.push("macro".to_owned());
                }
            }
        }
    }
    let file = syn::parse_file(source).expect("source parses");
    let mut finder = Finder {
        owners: Vec::new(),
        current: Vec::new(),
    };
    finder.visit_file(&file);
    finder.owners
}

fn rust_files(root: &Path, files: &mut Vec<PathBuf>) {
    let mut entries: Vec<_> = std::fs::read_dir(root)
        .unwrap_or_else(|error| panic!("{}: {error}", root.display()))
        .map(|entry| entry.expect("directory entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            rust_files(&path, files);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            files.push(path);
        }
    }
}

struct Layout {
    workspace_root: PathBuf,
    /// `src` directories of the FSL crates (the root crate and every
    /// `fsl-*` member).
    fsl_sources: Vec<PathBuf>,
}

fn layout() -> Layout {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../Cargo.toml");
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let output = Command::new(cargo)
        .args([
            "metadata",
            "--locked",
            "--format-version",
            "1",
            "--manifest-path",
        ])
        .arg(&manifest)
        .output()
        .expect("cargo metadata starts");
    assert!(
        output.status.success(),
        "cargo metadata failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let metadata: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("cargo metadata is JSON");
    let workspace_root =
        PathBuf::from(metadata["workspace_root"].as_str().expect("workspace root"));
    let members: BTreeSet<&str> = metadata["workspace_members"]
        .as_array()
        .expect("workspace members")
        .iter()
        .filter_map(|member| member.as_str())
        .collect();
    let mut fsl_sources = Vec::new();
    for package in metadata["packages"].as_array().expect("packages") {
        let name = package["name"].as_str().expect("package name");
        let directory = Path::new(package["manifest_path"].as_str().expect("manifest path"))
            .parent()
            .expect("manifest directory")
            .to_owned();
        let member = members.contains(package["id"].as_str().expect("package id"));
        let fsl = directory == workspace_root || (name.starts_with("fsl-") && member);
        if member && fsl {
            fsl_sources.push(directory.join("src"));
        }
    }
    Layout {
        workspace_root,
        fsl_sources,
    }
}

fn read(path: &Path) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

/// The scope projection kept until QSL-4446: the only `evaluator_view` that
/// may remain, held by the checker's scope, not by a body or a record. Its
/// file and its owner.
const SCOPE_VIEW: (&str, &str) = ("fsl-semantics/src/check/check.rs", "Scope");

/// 2027-04-01T00:00:00Z, in seconds since 1970: the allowance for
/// [`SCOPE_VIEW`] ends with 2027-03-31.
const SCOPE_VIEW_ENDS: u64 = 1_806_537_600;

#[test]
#[trace("TC-400", "FR-400-AC-5")]
fn no_body_or_record_has_an_evaluator_view() {
    let layout = layout();
    let mut findings = Vec::new();
    for source in &layout.fsl_sources {
        let mut files = Vec::new();
        rust_files(source, &mut files);
        for file in files {
            let relative = file
                .strip_prefix(&layout.workspace_root)
                .unwrap_or(&file)
                .to_string_lossy()
                .into_owned();
            for owner in evaluator_view_owners(&read(&file)) {
                findings.push((relative.clone(), owner));
            }
        }
    }
    assert_eq!(
        findings,
        [(SCOPE_VIEW.0.to_owned(), SCOPE_VIEW.1.to_owned())],
        "bodies and records are provider types and have no evaluator view; \
         remove the allowance when the scope projection is gone"
    );
    assert!(
        SystemTime::now() < UNIX_EPOCH + Duration::from_secs(SCOPE_VIEW_ENDS),
        "the allowance for the scope projection has expired"
    );
}

#[test]
#[trace("TC-400", "FR-400-AC-5")]
fn evaluator_view_scan_sees_each_form() {
    for (source, owner) in [
        (
            "impl CheckedBody { pub fn evaluator_view(&self) {} }",
            "CheckedBody",
        ),
        (
            "impl Row for Record { fn evaluator_view(&self) {} }",
            "Record",
        ),
        ("trait View { fn evaluator_view(&self); }", "View"),
        ("fn evaluator_view() {}", ""),
        ("make! { fn evaluator_view(&self) {} }", "macro"),
    ] {
        assert_eq!(
            evaluator_view_owners(source),
            vec![owner.to_owned()],
            "{source}"
        );
    }
    assert_eq!(
        evaluator_view_owners("impl Body { fn view(&self) {} }"),
        Vec::<String>::new()
    );
}
