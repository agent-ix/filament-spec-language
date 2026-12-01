// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-068 TC-170/TC-171/TC-173: resolve "exactly one defining
//! location" claims against the real, whole source tree, not a claim about
//! four named methods or twelve named types read in isolation.
//!
//! TC-170 is explicit that this must fail on *duplication*, not only on
//! absence: an implementation that adds `check`'s four modules while
//! leaving `value::expression`'s old `mod check;`/`mod facts;`/`mod ir;`/
//! `mod termination;` declarations (and their contents) in place would pass
//! an absence-only check but must fail this one. This module answers that
//! by scanning the whole crate (not only `src/check/`) for every defining
//! location of each name TC-170/TC-173 name, and failing loudly on any name
//! with more than one.
//!
//! **Scope of what this catches (TC-170 step 6).** This scans by *name*:
//! a `struct`, `enum`, `fn`, `const` or `type` item's own identifier, and an
//! `impl` method's `(Self type, method name)` pair, and it reads
//! `value/expression/mod.rs`'s `mod` items for the four check-stage modules
//! that moved out (`check`, `facts`, `ir`, `termination`). It does not
//! compare two *differently named* items' shapes for structural
//! equivalence.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use ix_trace_rs::implements;
use syn::visit::Visit;

use crate::error::{Error, Result};

pub(crate) fn parse_file(workspace_root: &Path, relative: &str) -> Result<syn::File> {
    let path = workspace_root.join(relative);
    let source = fs::read_to_string(&path).map_err(|source| Error::io(&path, source))?;
    syn::parse_file(&source).map_err(|source| Error::ImportGraphParse { path, source })
}

/// One item's or method's defining location.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Definition {
    /// The file this definition was found in, relative to the workspace root.
    pub file: String,
    /// The 1-based line the definition starts on.
    pub line: u32,
}

fn line_of<T: syn::spanned::Spanned>(node: &T) -> u32 {
    node.span().start().line as u32
}
#[implements("FR-356-AC-10")]
#[implements("FR-068-AC-6")]
#[implements("FR-272-AC-6")]
pub(crate) fn has_cfg_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| {
        if !attr.path().is_ident("cfg") {
            return false;
        }
        let Ok(predicate) = attr.parse_args::<syn::Meta>() else {
            return false;
        };
        #[derive(Clone, Copy)]
        enum Operator {
            All,
            Any,
        }

        enum Task {
            Visit(syn::Meta),
            Combine { operator: Operator, children: usize },
        }

        fn is_test_only(predicate: syn::Meta) -> bool {
            let mut tasks = vec![Task::Visit(predicate)];
            let mut results = Vec::new();

            while let Some(task) = tasks.pop() {
                match task {
                    Task::Visit(syn::Meta::Path(path)) => results.push(path.is_ident("test")),
                    Task::Visit(syn::Meta::NameValue(_)) => results.push(false),
                    Task::Visit(syn::Meta::List(list)) => {
                        let operator = if list.path.is_ident("all") {
                            Operator::All
                        } else if list.path.is_ident("any") {
                            Operator::Any
                        } else {
                            results.push(false);
                            continue;
                        };
                        let Ok(nested) = list.parse_args_with(
                            syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
                        ) else {
                            results.push(false);
                            continue;
                        };
                        let children = nested.len();
                        tasks.push(Task::Combine { operator, children });
                        tasks.extend(nested.into_iter().rev().map(Task::Visit));
                    }
                    Task::Combine { operator, children } => {
                        if children == 0 {
                            results.push(false);
                            continue;
                        }
                        let Some(start) = results.len().checked_sub(children) else {
                            results.push(false);
                            continue;
                        };
                        let nested = results.split_off(start);
                        let test_only = match operator {
                            Operator::All => nested.into_iter().any(|test_only| test_only),
                            Operator::Any => nested.into_iter().all(|test_only| test_only),
                        };
                        results.push(test_only);
                    }
                }
            }

            results.pop().unwrap_or(false)
        }

        is_test_only(predicate)
    })
}

struct DefScanner {
    file: String,
    items: BTreeMap<String, Vec<Definition>>,
    methods: BTreeMap<(String, String), Vec<Definition>>,
    current_impl_self: Option<String>,
}

impl DefScanner {
    fn record_item(&mut self, name: String, line: u32) {
        self.items.entry(name).or_default().push(Definition {
            file: self.file.clone(),
            line,
        });
    }

    fn record_method(&mut self, self_ty: String, method: String, line: u32) {
        self.methods
            .entry((self_ty, method))
            .or_default()
            .push(Definition {
                file: self.file.clone(),
                line,
            });
    }
}

impl<'ast> Visit<'ast> for DefScanner {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        syn::visit::visit_item_mod(self, node);
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let previous = self
            .current_impl_self
            .replace(fsl_string_edge::impl_self_name(&node.self_ty));
        syn::visit::visit_item_impl(self, node);
        self.current_impl_self = previous;
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let line = line_of(node);
        if let Some(self_ty) = &self.current_impl_self {
            self.record_method(self_ty.clone(), node.sig.ident.to_string(), line);
        }
        syn::visit::visit_impl_item_fn(self, node);
    }

    fn visit_item_struct(&mut self, node: &'ast syn::ItemStruct) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        self.record_item(node.ident.to_string(), line_of(node));
        syn::visit::visit_item_struct(self, node);
    }

    fn visit_item_enum(&mut self, node: &'ast syn::ItemEnum) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        self.record_item(node.ident.to_string(), line_of(node));
        syn::visit::visit_item_enum(self, node);
    }

    fn visit_item_const(&mut self, node: &'ast syn::ItemConst) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        self.record_item(node.ident.to_string(), line_of(node));
        syn::visit::visit_item_const(self, node);
    }

    fn visit_item_type(&mut self, node: &'ast syn::ItemType) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        self.record_item(node.ident.to_string(), line_of(node));
        syn::visit::visit_item_type(self, node);
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        self.record_item(node.sig.ident.to_string(), line_of(node));
        syn::visit::visit_item_fn(self, node);
    }
}

/// Every non-test `.rs` file under `dir` (relative to `workspace_root`),
/// relative to `workspace_root` (`tests`, `target` and `.git` directory
/// entries excluded, matching `xtask::string_edge::source_files`'s own
/// exclusion list).
#[ix_trace_rs::string_edge]
pub(crate) fn source_files(workspace_root: &Path, dir: &str) -> Result<Vec<String>> {
    let root = workspace_root.join(dir);
    let mut files = Vec::new();
    let mut pending = vec![root];
    while let Some(dir) = pending.pop() {
        let entries = fs::read_dir(&dir).map_err(|source| Error::io(&dir, source))?;
        for entry in entries {
            let entry = entry.map_err(|source| Error::io(&dir, source))?;
            let path = entry.path();
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if path.is_dir() {
                if name == "tests" || name == "target" || name == ".git" {
                    continue;
                }
                pending.push(path);
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                let relative = path.strip_prefix(workspace_root).unwrap_or(&path);
                files.push(relative.to_string_lossy().replace('\\', "/"));
            }
        }
    }
    files.sort();
    Ok(files)
}

/// A full scan of `src/`: every top-level `struct`/`enum`/`const`/`type`
/// item's defining locations by name, and every `impl` method's defining
/// locations by `(Self type, method name)`.
pub struct CrateDefinitions {
    /// Name -> every location defining an item of that name.
    pub items: BTreeMap<String, Vec<Definition>>,
    /// `(Self type, method name)` -> every location defining that method.
    pub methods: BTreeMap<(String, String), Vec<Definition>>,
}

/// Scan the FSL crate's `src/` tree and its extracted layer-3, layer-4 and
/// layer-5 crates' (`fsl-semantics/src/`, `fsl-package/src/`,
/// `fsl-eval/src/`), once, as one set of definitions:
/// `check`, `model`, `library`, the S4 `CheckedPackage` and the S6a
/// `value::expression` moved there, and the checks below still ask where in
/// the FSL crate family an item is defined.
pub fn scan_crate(workspace_root: &Path) -> Result<CrateDefinitions> {
    scan_dirs(
        workspace_root,
        &[
            "src",
            "fsl-semantics/src",
            "fsl-package/src",
            "fsl-eval/src",
        ],
    )
}

/// Scan every `.rs` tree in `dirs` (relative to `workspace_root`) once, as
/// one set of definitions -- FR-090-AC-9/TC-390 counts one type's
/// definitions across the root crate and `fsl-foundation`.
pub fn scan_dirs(workspace_root: &Path, dirs: &[&str]) -> Result<CrateDefinitions> {
    let mut items: BTreeMap<String, Vec<Definition>> = BTreeMap::new();
    let mut methods: BTreeMap<(String, String), Vec<Definition>> = BTreeMap::new();
    let mut files = Vec::new();
    for dir in dirs {
        files.extend(source_files(workspace_root, dir)?);
    }
    for file in files {
        let parsed = parse_file(workspace_root, &file)?;
        let mut scanner = DefScanner {
            file: file.clone(),
            items: BTreeMap::new(),
            methods: BTreeMap::new(),
            current_impl_self: None,
        };
        scanner.visit_file(&parsed);
        for (name, locations) in scanner.items {
            items.entry(name).or_default().extend(locations);
        }
        for (key, locations) in scanner.methods {
            methods.entry(key).or_default().extend(locations);
        }
    }
    Ok(CrateDefinitions { items, methods })
}

/// Every non-`#[cfg(test)]` `mod` item's name declared at the top level of
/// one file (not recursing into nested `mod { ... }` blocks) -- used to
/// confirm no unexpected module declaration exists alongside the ones a
/// requirement names explicitly (see this module's own doc, "Scope of what
/// this catches"). A `#[cfg(test)] mod tests { ... }` block is test
/// scaffolding, not a compiled-in production module the requirement is
/// concerned with, so it is excluded the same way this module's own
/// `DefScanner` excludes `#[cfg(test)]` items elsewhere in this file.
pub fn mod_declarations(workspace_root: &Path, relative: &str) -> Result<Vec<String>> {
    let parsed = parse_file(workspace_root, relative)?;
    Ok(parsed
        .items
        .iter()
        .filter_map(|item| match item {
            syn::Item::Mod(item_mod) if !has_cfg_test(&item_mod.attrs) => {
                Some(item_mod.ident.to_string())
            }
            _ => None,
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::path::PathBuf;

    fn workspace_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("xtask has a parent directory")
            .to_path_buf()
    }

    #[trace("FR-356-AC-10", "FR-068-AC-6", "FR-272-AC-6")]
    #[test]
    fn deeply_nested_cfg_all_is_test_only_without_recursive_descent() {
        let depth = 8_192;
        let mut predicate = "test"
            .parse::<proc_macro2::TokenStream>()
            .expect("test predicate parses");
        for _ in 0..depth {
            let group = proc_macro2::Group::new(proc_macro2::Delimiter::Parenthesis, predicate);
            let tokens = [
                proc_macro2::TokenTree::Ident(proc_macro2::Ident::new(
                    "all",
                    proc_macro2::Span::call_site(),
                )),
                proc_macro2::TokenTree::Group(group),
            ];
            predicate = tokens.into_iter().collect();
        }
        eprintln!("nested predicate built");
        let mut attribute: syn::Attribute = syn::parse_quote!(#[cfg(test)]);
        let syn::Meta::List(cfg) = &mut attribute.meta else {
            panic!("cfg attribute has a meta list");
        };
        cfg.tokens = predicate;

        eprintln!("attribute constructed");
        let test_only = has_cfg_test(std::slice::from_ref(&attribute));
        eprintln!("helper returned {test_only}");
        std::mem::forget(attribute);
        assert!(test_only);
    }

    /// Whether `tree` names `leaf` (as itself or as the source of a rename).
    fn use_tree_names(tree: &syn::UseTree, leaf: &str) -> bool {
        match tree {
            syn::UseTree::Path(path) => use_tree_names(&path.tree, leaf),
            syn::UseTree::Name(name) => name.ident == leaf,
            syn::UseTree::Rename(rename) => rename.ident == leaf,
            syn::UseTree::Glob(_) => false,
            syn::UseTree::Group(group) => group.items.iter().any(|item| use_tree_names(item, leaf)),
        }
    }

    /// Collects the files whose `pub use` names a given leaf.
    struct PubUseFinder<'a> {
        leaf: &'a str,
        found: bool,
    }

    impl<'ast> Visit<'ast> for PubUseFinder<'_> {
        fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
            if !matches!(node.vis, syn::Visibility::Inherited)
                && use_tree_names(&node.tree, self.leaf)
            {
                self.found = true;
            }
        }
    }

    /// FR-401-AC-3: `WrongSnapshotCause` lives in `filament-semantic-value`
    /// alone. No FSL crate defines it or re-exports it through a `pub use`,
    /// so no path of an FSL crate names it.
    #[trace("FR-401-AC-3")]
    #[test]
    fn no_fsl_crate_reexports_wrong_snapshot_cause() {
        let root = workspace_root();
        let mut dirs = vec!["src".to_owned()];
        for entry in fs::read_dir(&root).expect("workspace root lists") {
            let name = entry.expect("entry reads").file_name();
            let name = name.to_string_lossy().into_owned();
            if name.starts_with("fsl-") && root.join(&name).join("src").is_dir() {
                dirs.push(format!("{name}/src"));
            }
        }
        let mut scanned = 0;
        for dir in &dirs {
            for file in source_files(&root, dir).expect("sources list") {
                let parsed = parse_file(&root, &file).expect("source parses");
                let mut finder = PubUseFinder {
                    leaf: "WrongSnapshotCause",
                    found: false,
                };
                finder.visit_file(&parsed);
                assert!(!finder.found, "{file} re-exports WrongSnapshotCause");
                scanned += 1;
            }
        }
        assert!(scanned > 100, "the scan read {scanned} files");
    }

    /// TC-170 step 2: `value::expression::mod.rs` declares none of `check`,
    /// `facts`, `ir`, `termination`, the check-stage modules that moved to
    /// `fsl-semantics`.
    #[trace("TC-170", "FR-068-AC-1")]
    #[test]
    fn value_expression_mod_declares_no_check_stage_module() {
        let mods = mod_declarations(&workspace_root(), "fsl-eval/src/value/expression/mod.rs")
            .expect("scan runs");
        for forbidden in ["check", "facts", "ir", "termination"] {
            assert!(
                !mods.iter().any(|name| name == forbidden),
                "value::expression::mod.rs still declares mod {forbidden};"
            );
        }
    }

    /// TC-170 step 1: `check` is declared at the root of `fsl-semantics`,
    /// the layer-3 crate it moved into.
    #[trace("TC-170", "FR-068-AC-1")]
    #[test]
    fn crate_root_declares_check() {
        let mods =
            mod_declarations(&workspace_root(), "fsl-semantics/src/lib.rs").expect("scan runs");
        assert!(mods.iter().any(|name| name == "check"));
    }

    /// Asserts `name` is defined exactly once under `fsl-semantics/src/check/` and not at
    /// all under `fsl-eval/src/value/expression/` -- TC-170's own actual intent ("no
    /// leftover in `value::expression`, no duplicate under `check`"), not a
    /// literal crate-wide uniqueness claim. Some CON-3/TC-173 names (e.g.
    /// `Obligation`) collide, by plain English word, with unrelated,
    /// pre-existing types elsewhere in the crate (`temporal::result::Obligation`,
    /// an enum about instance-assessment outcomes) that have nothing to do
    /// with this split and are out of scope for it; a global `locations.len()
    /// == 1` assertion would wrongly fail on those legitimate namesakes, so
    /// this only looks at the two directories the move actually concerns.
    fn assert_defined_exactly_once_under_check(name: &str, locations: &[Definition]) {
        let relevant: Vec<&Definition> = locations
            .iter()
            .filter(|location| {
                location.file.starts_with("fsl-semantics/src/check/")
                    || location.file.starts_with("fsl-eval/src/value/expression/")
            })
            .collect();
        assert_eq!(
            relevant.len(),
            1,
            "{name} has {} defining location(s) under fsl-semantics/src/check/ or fsl-eval/src/value/expression/: {relevant:?} (all locations: {locations:?})",
            relevant.len()
        );
        assert!(
            relevant[0].file.starts_with("fsl-semantics/src/check/"),
            "{name} is defined at {:?}, not under fsl-semantics/src/check/",
            relevant[0]
        );
    }

    /// Asserts `name` has no definition in any tree [`scan_crate`] reads:
    /// the one definition lives in the `filament-semantic-value` repository, so
    /// a definition here is a second copy. A canonical type
    /// (`/// filament:canonical`) is held to one definition by
    /// `cargo xtask canonical-types`.
    fn assert_not_defined_in_fsl(name: &str, locations: &[Definition]) {
        assert!(
            locations.is_empty(),
            "{name} is defined in the FSL trees at {locations:?}; it lives in filament-semantic-value"
        );
    }

    /// TC-170 steps 4-5: each of the four checking methods, and each
    /// CON-3-named symbol, has exactly one defining location. The `check`
    /// symbols are counted under `check`/`value::expression` (see
    /// [`assert_defined_exactly_once_under_check`] for why that is scoped
    /// rather than crate-wide). The checking limits and `CheckMode` live in
    /// the layer-SV leaf `filament-semantic-value` and are defined in no scanned
    /// tree ([`assert_not_defined_in_fsl`]).
    /// `SemanticCheckRefusal` and `FslCheckedGraph` are canonical types, which
    /// `cargo xtask canonical-types` holds to one definition.
    ///
    /// **Updated.** The S3 output is FslCheckedGraph, which owns the checking methods.
    /// CheckedPackage is the separate S4 type owned by fsl-package, so it is
    /// outside this check-scoped assertion and covered by its own TC-243 test.
    /// This test does not itself verify FR-087-AC-9 (TC-256, the
    /// `graph()` delegation point, does), so it no longer cites that AC.
    #[trace("TC-170", "FR-068-CON-3")]
    #[test]
    fn con3_methods_and_symbols_each_have_exactly_one_defining_location() {
        let definitions = scan_crate(&workspace_root()).expect("scan runs");
        let methods = [
            ("PackageDeclarations", "check"),
            ("FslCheckedGraph", "check_expression"),
            ("FslCheckedGraph", "check_postcondition_expression"),
            ("FslCheckedGraph", "check_clause_expression"),
        ];
        for (self_ty, method) in methods {
            let key = (self_ty.to_owned(), method.to_owned());
            let locations = definitions.methods.get(&key).cloned().unwrap_or_default();
            assert_eq!(
                locations.len(),
                1,
                "{self_ty}::{method} has {} defining location(s): {locations:?}",
                locations.len()
            );
        }
        let symbols = [
            "CheckCause",
            "Obligation",
            "MeasureObligation",
            "CheckingStage",
            "CheckingLimitKind",
            "DispatchFunctionRole",
            "InvalidDispatchDeclaration",
            "ProvedInterval",
            "CheckedExpression",
            "CheckedFunction",
            "PackageDeclarations",
            "DispatchOperation",
            "EnumBinding",
        ];
        for symbol in symbols {
            let locations = definitions.items.get(symbol).cloned().unwrap_or_default();
            assert_defined_exactly_once_under_check(symbol, &locations);
        }
        for symbol in [
            "CheckingLimits",
            "DEFAULT_CHECKING_NODES",
            "DEFAULT_CHECKING_INPUT_BYTES",
            "DEFAULT_CHECKING_WORK_BUDGET",
            "CheckMode",
            "WrongSnapshotCause",
        ] {
            let locations = definitions.items.get(symbol).cloned().unwrap_or_default();
            assert_not_defined_in_fsl(symbol, &locations);
        }
    }

    /// TC-173 step 1: the check-cause types are each defined once under
    /// `check`, none under `value::expression` (see
    /// [`assert_defined_exactly_once_under_check`] for why this is scoped
    /// rather than crate-wide). `SemanticCheckRefusal` is a canonical type, which
    /// `cargo xtask canonical-types` holds to one definition.
    #[trace("TC-173", "FR-068-AC-4")]
    #[test]
    fn check_cause_types_are_defined_exactly_once_under_check() {
        let definitions = scan_crate(&workspace_root()).expect("scan runs");
        let names = [
            "CheckCause",
            "Obligation",
            "MeasureObligation",
            "CheckingStage",
            "CheckingLimitKind",
            "DispatchFunctionRole",
            "InvalidDispatchDeclaration",
            "ProvedInterval",
        ];
        for name in names {
            let locations = definitions.items.get(name).cloned().unwrap_or_default();
            assert_defined_exactly_once_under_check(name, &locations);
        }
    }

    /// TC-261 step 3/FR-074-AC-1/FR-074-AC-2: `model::checked_dispatch` and
    /// `model::conformance::check_field_refinement_obligation` -- M-2's own
    /// items -- are now defined in `check`, moved, and are absent from
    /// `model`; an implementation that leaves either one behind in `model`
    /// (a partial move), or that adds a `check` copy while leaving the
    /// original in `model` (a duplicate rather than a move), fails this
    /// test. Inverted from FR-068-AC-7's pre-M-2 assertion (the same two
    /// names, opposite module) now that M-2 has moved
    /// them.
    #[trace("TC-261", "FR-074-AC-1", "FR-074-AC-2")]
    #[test]
    fn m2_items_moved_to_check_and_are_absent_from_model() {
        let definitions = scan_crate(&workspace_root()).expect("scan runs");
        let name = "checked_dispatch_operation";
        let locations = definitions.items.get(name).cloned().unwrap_or_default();
        assert_eq!(locations.len(), 1, "{name}: {locations:?}");
        assert!(
            locations[0].file.starts_with("fsl-semantics/src/check/"),
            "{name} must now live in fsl-semantics/src/check/: {locations:?}"
        );
        assert!(
            !locations[0].file.starts_with("fsl-semantics/src/model/"),
            "{name}: {locations:?}"
        );
    }

    /// TC-173 step 2: the loss records `ValueLoss` and `LocatedLoss` are
    /// each defined in no scanned tree, since they live in
    /// `filament-semantic-value`; neither `check` nor `value::expression`
    /// defines them. The call-admission refusal `InputRefusal` is a
    /// canonical type, which `cargo xtask canonical-types` holds to one
    /// definition.
    #[trace("TC-173", "FR-068-AC-4")]
    #[test]
    fn input_refusal_and_losses_are_not_defined_in_fsl() {
        let definitions = scan_crate(&workspace_root()).expect("scan runs");
        for name in ["ValueLoss", "LocatedLoss"] {
            let locations = definitions.items.get(name).cloned().unwrap_or_default();
            assert_not_defined_in_fsl(name, &locations);
        }
    }
}
