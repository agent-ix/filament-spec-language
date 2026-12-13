// SPDX-License-Identifier: AGPL-3.0-or-later
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use syn::visit::{self, Visit};
use syn::{Expr, Item, Meta};

pub(super) fn find_forbidden_calls(
    source_root: &Path,
    forbidden: &[&str],
) -> Result<Vec<String>, String> {
    let source_root = source_root
        .canonicalize()
        .map_err(|error| format!("cannot resolve {}: {error}", source_root.display()))?;
    find_forbidden_calls_from_file(
        &source_root,
        &source_root.join("lib.rs"),
        &source_root,
        forbidden,
    )
}

pub(super) fn find_forbidden_calls_from_file(
    source_root: &Path,
    root_file: &Path,
    module_dir: &Path,
    forbidden: &[&str],
) -> Result<Vec<String>, String> {
    let source_root = source_root
        .canonicalize()
        .map_err(|error| format!("cannot resolve {}: {error}", source_root.display()))?;
    let root_file = root_file.to_path_buf();
    let module_dir = module_dir.to_path_buf();
    let mut pending = vec![(root_file, module_dir)];
    let mut visited = BTreeSet::new();
    let mut calls = Vec::new();

    while let Some((file, module_dir)) = pending.pop() {
        let file = file.canonicalize().map_err(|error| {
            format!("cannot resolve shipped source {}: {error}", file.display())
        })?;
        if !visited.insert(file.clone()) {
            continue;
        }
        let source = fs::read_to_string(&file)
            .map_err(|error| format!("cannot read shipped source {}: {error}", file.display()))?;
        let syntax = syn::parse_file(&source)
            .map_err(|error| format!("cannot parse shipped source {}: {error}", file.display()))?;
        let mut visitor = ShippedSourceVisitor {
            file: file.clone(),
            module_dir,
            pending: Vec::new(),
            calls: Vec::new(),
        };
        visitor.visit_file(&syntax);
        pending.extend(visitor.pending);
        for (path, call) in visitor.calls {
            if forbidden
                .iter()
                .any(|token| matches_forbidden(&call, token))
            {
                calls.push(format!(
                    "{} calls {call}(",
                    relative_path(&source_root, &path)
                ));
            }
        }
    }

    calls.sort();
    calls.dedup();
    Ok(calls)
}

struct ShippedSourceVisitor {
    file: PathBuf,
    module_dir: PathBuf,
    pending: Vec<(PathBuf, PathBuf)>,
    calls: Vec<(PathBuf, String)>,
}

impl<'ast> Visit<'ast> for ShippedSourceVisitor {
    fn visit_item(&mut self, item: &'ast Item) {
        if item_is_test_only(item) {
            return;
        }

        if let Item::Mod(module) = item {
            if let Some((_, items)) = &module.content {
                let previous = self.module_dir.clone();
                self.module_dir = previous.join(module.ident.to_string());
                for item in items {
                    self.visit_item(item);
                }
                self.module_dir = previous;
            } else {
                self.queue_module(module);
            }
            return;
        }

        visit::visit_item(self, item);
    }

    fn visit_impl_item(&mut self, item: &'ast syn::ImplItem) {
        if impl_item_is_test_only(item) {
            return;
        }
        visit::visit_impl_item(self, item);
    }

    fn visit_trait_item(&mut self, item: &'ast syn::TraitItem) {
        if trait_item_is_test_only(item) {
            return;
        }
        visit::visit_trait_item(self, item);
    }

    fn visit_foreign_item(&mut self, item: &'ast syn::ForeignItem) {
        if foreign_item_is_test_only(item) {
            return;
        }
        visit::visit_foreign_item(self, item);
    }

    fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
        if let Expr::Path(path) = call.func.as_ref() {
            self.calls
                .push((self.file.clone(), path_string(&path.path)));
        }
        visit::visit_expr_call(self, call);
    }

    fn visit_expr_method_call(&mut self, call: &'ast syn::ExprMethodCall) {
        self.calls
            .push((self.file.clone(), call.method.to_string()));
        visit::visit_expr_method_call(self, call);
    }

    fn visit_macro(&mut self, invocation: &'ast syn::Macro) {
        if invocation.path.is_ident("include") {
            if let Ok(path) = syn::parse2::<syn::LitStr>(invocation.tokens.clone()) {
                self.pending.push((
                    self.file
                        .parent()
                        .unwrap_or(Path::new("."))
                        .join(path.value()),
                    self.module_dir.clone(),
                ));
            }
        }
        visit::visit_macro(self, invocation);
    }
}

impl ShippedSourceVisitor {
    fn queue_module(&mut self, module: &syn::ItemMod) {
        let name = module.ident.to_string();
        let explicit_path = module.attrs.iter().find_map(|attribute| {
            if !attribute.path().is_ident("path") {
                return None;
            }
            match &attribute.meta {
                Meta::NameValue(value) => match &value.value {
                    Expr::Lit(expression) => match &expression.lit {
                        syn::Lit::Str(path) => Some(path.value()),
                        _ => None,
                    },
                    _ => None,
                },
                _ => None,
            }
        });

        let child_module_dir = self.module_dir.join(&name);
        let module_file = if let Some(path) = explicit_path {
            self.file.parent().unwrap_or(Path::new(".")).join(path)
        } else {
            let flat = self.module_dir.join(format!("{name}.rs"));
            if flat.is_file() {
                flat
            } else {
                child_module_dir.join("mod.rs")
            }
        };
        self.pending.push((module_file, child_module_dir));
    }
}

fn item_is_test_only(item: &Item) -> bool {
    match item {
        Item::Const(item) => attrs_require_test(&item.attrs),
        Item::Enum(item) => attrs_require_test(&item.attrs),
        Item::ExternCrate(item) => attrs_require_test(&item.attrs),
        Item::Fn(item) => attrs_require_test(&item.attrs),
        Item::ForeignMod(item) => attrs_require_test(&item.attrs),
        Item::Impl(item) => attrs_require_test(&item.attrs),
        Item::Macro(item) => attrs_require_test(&item.attrs),
        Item::Mod(item) => attrs_require_test(&item.attrs),
        Item::Static(item) => attrs_require_test(&item.attrs),
        Item::Struct(item) => attrs_require_test(&item.attrs),
        Item::Trait(item) => attrs_require_test(&item.attrs),
        Item::TraitAlias(item) => attrs_require_test(&item.attrs),
        Item::Type(item) => attrs_require_test(&item.attrs),
        Item::Union(item) => attrs_require_test(&item.attrs),
        Item::Use(item) => attrs_require_test(&item.attrs),
        Item::Verbatim(_) => false,
        _ => false,
    }
}

fn impl_item_is_test_only(item: &syn::ImplItem) -> bool {
    match item {
        syn::ImplItem::Const(item) => attrs_require_test(&item.attrs),
        syn::ImplItem::Fn(item) => attrs_require_test(&item.attrs),
        syn::ImplItem::Macro(item) => attrs_require_test(&item.attrs),
        syn::ImplItem::Type(item) => attrs_require_test(&item.attrs),
        syn::ImplItem::Verbatim(_) => false,
        _ => false,
    }
}

fn trait_item_is_test_only(item: &syn::TraitItem) -> bool {
    match item {
        syn::TraitItem::Const(item) => attrs_require_test(&item.attrs),
        syn::TraitItem::Fn(item) => attrs_require_test(&item.attrs),
        syn::TraitItem::Macro(item) => attrs_require_test(&item.attrs),
        syn::TraitItem::Type(item) => attrs_require_test(&item.attrs),
        syn::TraitItem::Verbatim(_) => false,
        _ => false,
    }
}

fn foreign_item_is_test_only(item: &syn::ForeignItem) -> bool {
    match item {
        syn::ForeignItem::Fn(item) => attrs_require_test(&item.attrs),
        syn::ForeignItem::Static(item) => attrs_require_test(&item.attrs),
        syn::ForeignItem::Type(item) => attrs_require_test(&item.attrs),
        syn::ForeignItem::Macro(item) => attrs_require_test(&item.attrs),
        syn::ForeignItem::Verbatim(_) => false,
        _ => false,
    }
}

fn attrs_require_test(attributes: &[syn::Attribute]) -> bool {
    attributes.iter().any(|attribute| {
        if !attribute.path().is_ident("cfg") {
            return false;
        }
        match &attribute.meta {
            Meta::List(cfg) => {
                nested_meta(cfg).is_some_and(|items| items.iter().any(meta_requires_test))
            }
            _ => false,
        }
    })
}

fn meta_requires_test(meta: &Meta) -> bool {
    match meta {
        Meta::Path(path) => path.is_ident("test"),
        Meta::List(list) if list.path.is_ident("all") => {
            nested_meta(list).is_some_and(|items| items.iter().any(meta_requires_test))
        }
        Meta::List(list) if list.path.is_ident("any") => nested_meta(list)
            .is_some_and(|items| !items.is_empty() && items.iter().all(meta_requires_test)),
        Meta::List(_) | Meta::NameValue(_) => false,
    }
}

fn nested_meta(list: &syn::MetaList) -> Option<syn::punctuated::Punctuated<Meta, syn::Token![,]>> {
    list.parse_args_with(syn::punctuated::Punctuated::<Meta, syn::Token![,]>::parse_terminated)
        .ok()
}

fn path_string(path: &syn::Path) -> String {
    path.segments
        .iter()
        .map(|segment| segment.ident.to_string())
        .collect::<Vec<_>>()
        .join("::")
}

fn matches_forbidden(call: &str, token: &str) -> bool {
    let token = token.trim_end_matches('(');
    call == token || call.ends_with(&format!("::{token}"))
}

fn relative_path(root: &Path, file: &Path) -> String {
    file.strip_prefix(root)
        .unwrap_or(file)
        .display()
        .to_string()
}

#[cfg(test)]
mod tests {
    use std::fs;

    use ix_trace_rs::trace;

    use super::{find_forbidden_calls, find_forbidden_calls_from_file};

    const FORBIDDEN: &[&str] = &[
        "LeafTerm::reference(",
        "LeafTerm::literal(",
        "MemberTerm::binding(",
        "MemberTerm::bound(",
        "BodyTerm::literal(",
        "BodyTerm::application(",
        "node_key(",
        "group_keys(",
        "NodeKey::from_digest(",
        "NodeKey::from(",
    ];

    fn write_source(root: &std::path::Path, path: &str, source: &str) {
        let path = root.join(path);
        fs::create_dir_all(path.parent().expect("source has a parent")).unwrap();
        fs::write(path, source).unwrap();
    }

    #[trace("FR-093-CON-2", "TC-416")]
    #[test]
    fn nested_shipped_modules_are_scanned_for_forbidden_calls() {
        let root = tempfile::tempdir().unwrap();
        let source = root.path().join("src");
        write_source(&source, "lib.rs", "mod emit;");
        write_source(&source, "emit.rs", "mod model_correspondence;");
        write_source(
            &source,
            "emit/model_correspondence.rs",
            "pub fn generated() { node_key(); }",
        );

        assert_eq!(
            find_forbidden_calls(&source, FORBIDDEN).unwrap(),
            ["emit/model_correspondence.rs calls node_key("],
        );
    }

    #[trace("FR-093-CON-2", "TC-416")]
    #[test]
    fn moved_reader_root_and_nested_modules_are_scanned() {
        let root = tempfile::tempdir().unwrap();
        let source = root.path().join("src");
        let reader = source.join("read");
        write_source(
            &reader,
            "mod.rs",
            "pub fn read_root() { LeafTerm::literal(); } mod nested;",
        );
        write_source(
            &reader,
            "nested.rs",
            "pub fn read_child() { node_key(); }",
        );

        assert_eq!(
            find_forbidden_calls_from_file(
                &source,
                &reader.join("mod.rs"),
                &reader,
                FORBIDDEN,
            )
            .unwrap(),
            [
                "read/mod.rs calls LeafTerm::literal(",
                "read/nested.rs calls node_key(",
            ],
        );
    }

    #[trace("FR-093-CON-2", "TC-416")]
    #[test]
    fn test_only_modules_are_skipped_without_truncating_later_production_items() {
        let root = tempfile::tempdir().unwrap();
        let source = root.path().join("src");
        write_source(
            &source,
            "lib.rs",
            "#[cfg(test)] mod tests { fn fixture() { LeafTerm::reference(); } } \
             pub fn shipped_after_tests() { LeafTerm::literal(); }",
        );

        assert_eq!(
            find_forbidden_calls(&source, FORBIDDEN).unwrap(),
            ["lib.rs calls LeafTerm::literal("],
        );
    }

    #[trace("FR-093-CON-2", "TC-416")]
    #[test]
    fn included_shipped_source_is_scanned_for_forbidden_calls() {
        let root = tempfile::tempdir().unwrap();
        let source = root.path().join("src");
        write_source(&source, "lib.rs", "mod emit;");
        write_source(&source, "emit.rs", "include!(\"emit_own_evidence.rs\");");
        write_source(
            &source,
            "emit_own_evidence.rs",
            "pub fn included() { node_key(); }",
        );

        assert_eq!(
            find_forbidden_calls(&source, FORBIDDEN).unwrap(),
            ["emit_own_evidence.rs calls node_key("],
        );
    }
}
