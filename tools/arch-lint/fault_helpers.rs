// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-059: keep shared fault and malformed helpers in the designated module.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use arch_lint::error::{Code, Error, Result};
use syn::{Attribute, Item, ItemFn, ItemMod};

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Helper {
    module: Vec<String>,
    name: String,
    signature: String,
    line: usize,
}

fn is_test_only(attributes: &[Attribute]) -> bool {
    attributes.iter().any(|attribute| {
        attribute.path().is_ident("test")
            || (attribute.path().is_ident("cfg")
                && attribute
                    .meta
                    .to_token_stream()
                    .to_string()
                    .contains("test"))
    })
}

use quote::ToTokens;

fn collect_items(items: &[Item], module: &mut Vec<String>, out: &mut Vec<Helper>) {
    for item in items {
        match item {
            Item::Fn(function) if !is_test_only(&function.attrs) => {
                collect_function(function, module, out);
            }
            Item::Mod(child) if !is_test_only(&child.attrs) => {
                collect_module(child, module, out);
            }
            _ => {}
        }
    }
}

fn collect_module(item: &ItemMod, module: &mut Vec<String>, out: &mut Vec<Helper>) {
    module.push(item.ident.to_string());
    if let Some((_, items)) = &item.content {
        collect_items(items, module, out);
    }
    module.pop();
}

fn collect_function(function: &ItemFn, module: &[String], out: &mut Vec<Helper>) {
    let name = function.sig.ident.to_string();
    if matches!(name.as_str(), "fault" | "malformed") && !module.iter().any(|part| part == "fault")
    {
        let start = function.sig.fn_token.span.start().line;
        out.push(Helper {
            module: module.to_vec(),
            name,
            signature: function.sig.to_token_stream().to_string(),
            line: start,
        });
    }
}

fn parse_helpers(source: &str, path: &Path) -> Result<Vec<Helper>> {
    let parsed = syn::parse_file(source).map_err(|error| Error::source_parse(path, error))?;
    let mut result = Vec::new();
    collect_items(&parsed.items, &mut Vec::new(), &mut result);
    Ok(result)
}

fn git(root: &Path, args: &[&str]) -> Result<String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(args)
        .output()
        .map_err(|error| Error::io(root, error))?;
    if !output.status.success() {
        return Err(Error::new(
            Code::Io,
            format!(
                "git {} failed: {}",
                args.join(" "),
                String::from_utf8_lossy(&output.stderr).trim()
            ),
        ));
    }
    String::from_utf8(output.stdout)
        .map_err(|error| Error::new(Code::Io, format!("git output was not UTF-8: {error}")))
}

fn base_source(root: &Path, base: &str, path: &str) -> Result<Option<String>> {
    let spec = format!("{base}:{path}");
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["show", &spec])
        .output()
        .map_err(|error| Error::io(root, error))?;
    if !output.status.success() {
        return Ok(None);
    }
    String::from_utf8(output.stdout)
        .map(Some)
        .map_err(|error| Error::new(Code::Io, format!("git output was not UTF-8: {error}")))
}

fn is_rust_source(path: &str) -> bool {
    path.ends_with(".rs")
}

fn is_new(helper: &Helper, baseline: &[Helper]) -> bool {
    !baseline.iter().any(|old| {
        old.module == helper.module && old.name == helper.name && old.signature == helper.signature
    })
}

/// Checks only Rust files changed from `base`, comparing new helper definitions
/// with their prior module/name/signature identities.
pub(crate) fn run(root: &Path, base: &str) -> Result<(String, bool)> {
    let changed = git(root, &["diff", "--name-only", base, "--"])?;
    let mut findings = Vec::new();
    for relative in changed.lines().filter(|path| is_rust_source(path)) {
        let path = PathBuf::from(relative);
        let current_path = root.join(&path);
        if !current_path.is_file() {
            continue;
        }
        let current =
            fs::read_to_string(&current_path).map_err(|error| Error::io(&current_path, error))?;
        let baseline = base_source(root, base, relative)?;
        let old = baseline
            .as_deref()
            .map(|source| parse_helpers(source, &path))
            .transpose()?
            .unwrap_or_default();
        for helper in parse_helpers(&current, &path)? {
            if is_new(&helper, &old) {
                findings.push((relative.to_owned(), helper));
            }
        }
    }

    let mut report = String::from("FR-059 fault-helper centralization check\n");
    if findings.is_empty() {
        report.push_str("  PASS (no new local free fault/malformed helpers)\n");
        return Ok((report, true));
    }
    report.push_str("  FAIL (new free helpers must live in the designated fault module)\n");
    for (path, helper) in findings {
        report.push_str(&format!(
            "    {path}:{}: {} in module {}\n",
            helper.line,
            helper.name,
            if helper.module.is_empty() {
                "<root>".to_owned()
            } else {
                helper.module.join("::")
            }
        ));
    }
    Ok((report, false))
}

#[cfg(test)]
mod tests {
    use super::{is_new, parse_helpers};
    use ix_trace_rs::trace;
    use std::path::Path;

    #[test]
    #[trace("FR-059-AC-16")]
    fn designated_fault_module_and_test_only_helpers_are_excluded() {
        let source = r#"
            mod fault { fn fault() {} }
            #[cfg(test)] mod tests { fn malformed() {} }
            struct X;
            impl X { fn fault(&self) {} }
        "#;
        assert!(parse_helpers(source, Path::new("fixture.rs"))
            .unwrap()
            .is_empty());
    }

    #[test]
    #[trace("FR-059-AC-16")]
    fn newly_added_local_free_helpers_are_reported() {
        let helpers = parse_helpers(
            "fn fault() {}\nmod nested { fn malformed() {} }",
            Path::new("fixture.rs"),
        )
        .unwrap();
        assert_eq!(helpers.len(), 2);
        assert_eq!(helpers[0].name, "fault");
        assert_eq!(helpers[1].name, "malformed");
    }

    #[test]
    #[trace("FR-059-AC-16")]
    fn unchanged_baseline_helper_does_not_count_as_new() {
        let baseline = parse_helpers("fn fault() {}", Path::new("fixture.rs")).unwrap();
        let current = parse_helpers("fn fault() { let _ = 1; }", Path::new("fixture.rs")).unwrap();
        assert!(!is_new(&current[0], &baseline));
    }
}
