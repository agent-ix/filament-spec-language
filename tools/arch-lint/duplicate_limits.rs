// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rejects duplicate production type names ending in `Limits`.

use std::{collections::BTreeMap, path::Path};

use syn::{parse::Parser, visit::Visit, Attribute, Meta};

use crate::{error::Result, workspace};

struct Names<'a> {
    crate_name: &'a str,
    found: &'a mut BTreeMap<String, Vec<String>>,
}

impl<'ast> Visit<'ast> for Names<'_> {
    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        if !test_only(&item.attrs) {
            syn::visit::visit_item_mod(self, item);
        }
    }

    fn visit_item_struct(&mut self, item: &'ast syn::ItemStruct) {
        self.record(&item.attrs, &item.ident.to_string());
        if !test_only(&item.attrs) {
            syn::visit::visit_item_struct(self, item);
        }
    }

    fn visit_item_enum(&mut self, item: &'ast syn::ItemEnum) {
        self.record(&item.attrs, &item.ident.to_string());
        if !test_only(&item.attrs) {
            syn::visit::visit_item_enum(self, item);
        }
    }

    fn visit_item_union(&mut self, item: &'ast syn::ItemUnion) {
        self.record(&item.attrs, &item.ident.to_string());
        if !test_only(&item.attrs) {
            syn::visit::visit_item_union(self, item);
        }
    }

    fn visit_item_type(&mut self, item: &'ast syn::ItemType) {
        self.record(&item.attrs, &item.ident.to_string());
        if !test_only(&item.attrs) {
            syn::visit::visit_item_type(self, item);
        }
    }
}

impl Names<'_> {
    fn record(&mut self, attrs: &[Attribute], name: &str) {
        if name.ends_with("Limits") && !test_only(attrs) {
            self.found
                .entry(name.to_owned())
                .or_default()
                .push(format!("{}:{name}", self.crate_name));
        }
    }
}

fn test_only(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| {
        attr.path().is_ident("cfg")
            && attr.meta.require_list().is_ok_and(|cfg| {
                syn::parse2::<Meta>(cfg.tokens.clone()).is_ok_and(|meta| test_only_cfg(&meta))
            })
    })
}

fn test_only_cfg(meta: &Meta) -> bool {
    match meta {
        Meta::Path(path) => path.is_ident("test"),
        Meta::NameValue(value) => {
            value.path.is_ident("feature")
                && matches!(&value.value, syn::Expr::Lit(literal)
                    if matches!(&literal.lit, syn::Lit::Str(feature) if feature.value() == "test-support"))
        }
        Meta::List(list) if list.path.is_ident("all") => {
            cfg_items(&list.tokens).is_some_and(|items| items.iter().any(test_only_cfg))
        }
        Meta::List(list) if list.path.is_ident("any") => {
            cfg_items(&list.tokens).is_some_and(|items| items.iter().all(test_only_cfg))
        }
        _ => false,
    }
}

fn cfg_items(tokens: &proc_macro2::TokenStream) -> Option<Vec<Meta>> {
    let items = syn::punctuated::Punctuated::<Meta, syn::Token![,]>::parse_terminated
        .parse2(tokens.clone())
        .ok()?;
    Some(items.into_iter().collect())
}

/// Scans all production Rust definitions and rejects repeated `*Limits` names.
pub fn run(root: &Path) -> Result<(String, bool)> {
    let mut found = BTreeMap::<String, Vec<String>>::new();
    let roots = workspace::crate_roots();
    for source_root in roots {
        let crate_name = source_root
            .parent()
            .and_then(Path::file_name)
            .unwrap_or_else(|| source_root.file_name().unwrap_or_default())
            .to_string_lossy()
            .into_owned();
        let source_root_text = source_root.to_string_lossy();
        for path in workspace::source_files(root, &source_root_text)? {
            let syntax = workspace::parse_file(root, &path)?;
            let mut visitor = Names {
                crate_name: &crate_name,
                found: &mut found,
            };
            visitor.visit_file(&syntax);
        }
    }
    let duplicates = found
        .into_iter()
        .filter(|(_, locations)| locations.len() > 1)
        .collect::<Vec<_>>();
    if duplicates.is_empty() {
        return Ok(("duplicate Limits names: none\n".to_owned(), true));
    }
    let mut report = String::from("duplicate production *Limits type names:\n");
    for (name, locations) in duplicates {
        report.push_str(&format!("  {name}: {}\n", locations.join(", ")));
    }
    Ok((report, false))
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;
    use super::run;
    use std::{fs, path::Path};

    fn fixture(files: &[(&str, &str)]) -> tempfile::TempDir {
        let root = tempfile::tempdir().unwrap();
        for source_root in crate::workspace::crate_roots() {
            fs::create_dir_all(root.path().join(source_root)).unwrap();
        }
        for (path, contents) in files {
            let path = root.path().join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, contents).unwrap();
        }
        root
    }

    #[test]
    #[trace("FR-255-AC-3")]
    fn rejects_duplicate_limits_type_names() {
        let root = fixture(&[
            ("fsl-foundation/src/lib.rs", "pub struct RunLimits;\n"),
            ("fsl-cst/src/lib.rs", "pub enum RunLimits {}\n"),
        ]);
        let result = run(Path::new(root.path())).unwrap();
        assert!(!result.1);
        assert!(result.0.contains("RunLimits"));
    }

    #[test]
    #[trace("FR-255-AC-3")]
    fn accepts_distinct_limits_type_names() {
        let root = fixture(&[
            ("fsl-foundation/src/lib.rs", "pub struct RunLimits;\n"),
            (
                "fsl-cst/src/lib.rs",
                "pub struct ReadLimits;\n#[cfg(any(test, feature = \"test-support\"))] mod test_support { pub struct RunLimits; }\n",
            ),
        ]);
        let result = run(Path::new(root.path())).unwrap();
        assert!(result.1);
    }
}
