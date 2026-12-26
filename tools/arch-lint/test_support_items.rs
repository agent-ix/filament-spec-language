// SPDX-License-Identifier: AGPL-3.0-or-later
//! The fixed source-run test-support operation admitted by FR-059-AC-25.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::ops::ControlFlow;
use std::path::{Path, PathBuf};

use ix_trace_rs::implements;
use quote::ToTokens;
use serde::Deserialize;
use syn::visit::Visit;

use crate::walk::{self, Entry, ModuleVisitor};

const ITEM: &str = "fsl_replay_clause::test_support::undefined_finite_kernel_report";
const CALLERS: [&str; 4] = [
    "clause_temporal_outcome_tests::the_undefined_label_is_written_only_for_the_undefined_category",
    "clause_temporal_outcome_tests::violated_undefined_and_insufficient_data_items_carry_their_record_members",
    "clause_temporal_outcome_tests::valid_temporal_reports_have_no_witness_item_member",
    "clause_temporal_outcome_tests::only_a_temporal_violation_carries_decisive_information",
];

/// An explicit test-support classification, distinct from normal widening.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TestSupport {
    scenario: Scenario,
    callers: Vec<String>,
}

#[derive(Clone, Copy, Debug, Deserialize)]
enum Scenario {
    #[serde(rename = "undefined-finite-kernel-report")]
    UndefinedFiniteKernelReport,
}

struct Function {
    item: syn::ItemFn,
    test: bool,
    gated: bool,
    public: bool,
}

#[derive(Default)]
struct Tree {
    functions: BTreeMap<String, Function>,
    public_structs: BTreeSet<String>,
    active: BTreeSet<PathBuf>,
    uses: Vec<(Vec<String>, syn::ItemUse)>,
}

struct Context {
    module: String,
    children: PathBuf,
    paths: PathBuf,
    file: Option<PathBuf>,
    test: bool,
    gated: bool,
    public: bool,
}

#[implements("FR-059-AC-25")]
fn exact_gate(attrs: &[syn::Attribute], expected: &str) -> bool {
    attrs.iter().any(|attr| {
        attr.path().is_ident("cfg")
            && attr.meta.to_token_stream().to_string().replace(' ', "") == expected
    })
}

fn read(path: &Path) -> Result<syn::File, String> {
    let text = fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))?;
    syn::parse_file(&text).map_err(|error| format!("{}: {error}", path.display()))
}

impl Tree {
    #[implements("FR-059-AC-25")]
    fn read(&mut self, path: &Path) -> Result<(), String> {
        let canonical =
            fs::canonicalize(path).map_err(|error| format!("{}: {error}", path.display()))?;
        self.active.insert(canonical.clone());
        let file = read(path)?;
        let directory = path.parent().unwrap_or(Path::new(".")).to_path_buf();
        let context = Context {
            module: String::new(),
            children: directory.clone(),
            paths: directory,
            file: Some(canonical),
            test: exact_gate(&file.attrs, "cfg(test)"),
            gated: exact_gate(&file.attrs, "cfg(feature=\"test-support\")"),
            public: true,
        };
        match walk::walk_modules(context, file.items, self) {
            ControlFlow::Continue(()) => Ok(()),
            ControlFlow::Break(error) => Err(error),
        }
    }
}

impl ModuleVisitor for Tree {
    type Ctx = Context;
    type Stop = String;

    #[implements("FR-059-AC-25")]
    fn module(
        &mut self,
        child: &syn::ItemMod,
        inline: bool,
        parent: &mut Context,
    ) -> ControlFlow<String, Entry<Context>> {
        let mut context = Context {
            module: qualify(&parent.module, &child.ident.to_string()),
            children: parent.children.join(child.ident.to_string()),
            paths: parent.children.join(child.ident.to_string()),
            file: None,
            test: parent.test || exact_gate(&child.attrs, "cfg(test)"),
            gated: parent.gated || exact_gate(&child.attrs, "cfg(feature=\"test-support\")"),
            public: parent.public && matches!(child.vis, syn::Visibility::Public(_)),
        };
        if inline {
            return ControlFlow::Continue(Entry::Inline(context));
        }
        let explicit = child.attrs.iter().find_map(|attr| {
            if !attr.path().is_ident("path") {
                return None;
            }
            let syn::Meta::NameValue(value) = &attr.meta else {
                return None;
            };
            let syn::Expr::Lit(value) = &value.value else {
                return None;
            };
            let syn::Lit::Str(value) = &value.lit else {
                return None;
            };
            Some(parent.paths.join(value.value()))
        });
        let owns_directory = explicit.is_some();
        let path = explicit.unwrap_or_else(|| {
            let flat = parent.children.join(format!("{}.rs", child.ident));
            if flat.exists() {
                flat
            } else {
                parent.children.join(child.ident.to_string()).join("mod.rs")
            }
        });
        let canonical = match fs::canonicalize(&path) {
            Ok(path) => path,
            Err(error) => return ControlFlow::Break(format!("{}: {error}", path.display())),
        };
        if !self.active.insert(canonical.clone()) {
            return ControlFlow::Break(format!("recursive module {}", path.display()));
        }
        let file = match read(&path) {
            Ok(file) => file,
            Err(error) => return ControlFlow::Break(error),
        };
        context.paths = path.parent().unwrap_or(Path::new(".")).to_path_buf();
        context.children = if owns_directory || path.file_stem().is_some_and(|stem| stem == "mod") {
            context.paths.clone()
        } else {
            context.paths.join(child.ident.to_string())
        };
        context.file = Some(canonical);
        context.test |= exact_gate(&file.attrs, "cfg(test)");
        context.gated |= exact_gate(&file.attrs, "cfg(feature=\"test-support\")");
        ControlFlow::Continue(Entry::File(context, file.items))
    }

    #[implements("FR-059-AC-25")]
    fn item(&mut self, item: syn::Item, context: &mut Context) -> ControlFlow<String> {
        match item {
            syn::Item::Fn(function) => {
                self.functions.insert(
                    qualify(&context.module, &function.sig.ident.to_string()),
                    Function {
                        test: context.test
                            || exact_gate(&function.attrs, "cfg(test)")
                            || function
                                .attrs
                                .iter()
                                .any(|attr| attr.path().is_ident("test")),
                        gated: context.gated
                            || exact_gate(&function.attrs, "cfg(feature=\"test-support\")"),
                        public: context.public
                            && matches!(function.vis, syn::Visibility::Public(_)),
                        item: function,
                    },
                );
            }
            syn::Item::Struct(item)
                if context.public && matches!(item.vis, syn::Visibility::Public(_)) =>
            {
                self.public_structs
                    .insert(qualify(&context.module, &item.ident.to_string()));
            }
            syn::Item::Use(item) => {
                let module = context
                    .module
                    .split("::")
                    .filter(|part| !part.is_empty())
                    .map(str::to_owned)
                    .collect();
                self.uses.push((module, item));
            }
            _ => {}
        }
        ControlFlow::Continue(())
    }

    fn exit_module(&mut self, context: Context, _: Option<&mut Context>) -> ControlFlow<String> {
        if let Some(path) = context.file {
            self.active.remove(&path);
        }
        ControlFlow::Continue(())
    }
}

fn qualify(module: &str, name: &str) -> String {
    if module.is_empty() {
        name.to_owned()
    } else {
        format!("{module}::{name}")
    }
}

#[derive(Default)]
struct Calls {
    direct: usize,
    invalid_arguments: bool,
}

impl<'ast> Visit<'ast> for Calls {
    fn visit_item_fn(&mut self, _: &'ast syn::ItemFn) {}

    #[implements("FR-059-AC-25")]
    fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
        if let syn::Expr::Path(path) = call.func.as_ref() {
            if path
                .path
                .segments
                .iter()
                .map(|part| part.ident.to_string())
                .collect::<Vec<_>>()
                .join("::")
                == ITEM
            {
                self.direct += 1;
                self.invalid_arguments |= !call.args.is_empty()
                    || path
                        .path
                        .segments
                        .iter()
                        .any(|part| !matches!(part.arguments, syn::PathArguments::None));
            }
        }
        syn::visit::visit_expr_call(self, call);
    }
}

#[implements("FR-059-AC-25")]
fn valid_definition(definitions: &Tree) -> bool {
    definitions.public_structs.contains("spine::clause::ClauseRunReport")
        && definitions.functions.get("test_support::undefined_finite_kernel_report").is_some_and(|definition| {
            let signature = &definition.item.sig;
            let returns_report = matches!(&signature.output, syn::ReturnType::Type(_, ty)
                if matches!(ty.as_ref(), syn::Type::Path(path)
                    if path.qself.is_none() && path.path.to_token_stream().to_string().replace(' ', "")
                        == "Result<crate::spine::clause::ClauseRunReport,String>"));
            definition.public && definition.gated && !definition.test
                && !definition.item.attrs.iter().any(|attr| attr.meta.to_token_stream()
                    .to_string().replace(' ', "") == "doc(hidden)")
                && signature.inputs.is_empty() && signature.generics.params.is_empty()
                && signature.generics.where_clause.is_none() && signature.variadic.is_none()
                && signature.asyncness.is_none() && signature.unsafety.is_none() && signature.abi.is_none()
                && returns_report
        })
}

#[implements("FR-059-AC-25")]
fn default_off(definer: &Path) -> Result<bool, String> {
    let manifest: toml::Value = fs::read_to_string(definer.join("Cargo.toml"))
        .map_err(|error| error.to_string())?
        .parse::<toml::Value>()
        .map_err(|error| error.to_string())?;
    let features = manifest.get("features").and_then(toml::Value::as_table);
    let mut pending = vec!["default".to_owned()];
    let mut reached = BTreeSet::new();
    while let Some(feature) = pending.pop() {
        if reached.insert(feature.clone()) {
            if let Some(values) = features
                .and_then(|features| features.get(&feature))
                .and_then(toml::Value::as_array)
            {
                pending.extend(
                    values
                        .iter()
                        .filter_map(toml::Value::as_str)
                        .map(str::to_owned),
                );
            }
        }
    }
    Ok(!reached.contains("test-support")
        && features.is_some_and(|features| features.contains_key("test-support")))
}

/// Require the honest typed record whenever the approved operation exists.
#[implements("FR-059-AC-25")]
pub fn inventory(root: &Path, facade: &str, items: &[&str]) -> Result<Vec<String>, String> {
    if facade != "fsl-replay" {
        return Ok(Vec::new());
    }
    let declared = items.iter().filter(|item| **item == ITEM).count();
    if declared > 1 {
        return Ok(vec![format!(
            "{ITEM}: requires exactly one typed test_support record"
        )]);
    }
    if declared == 1 {
        return Ok(Vec::new());
    }
    let roots = crate::widened_items::test_support_package_roots(root)?;
    let Some(definer) = roots.get("fsl-replay-clause") else {
        return Ok(Vec::new());
    };
    let mut definitions = Tree::default();
    definitions.read(&definer.join("src/lib.rs"))?;
    if definitions
        .functions
        .contains_key("test_support::undefined_finite_kernel_report")
        && declared != 1
    {
        return Ok(vec![format!(
            "{ITEM}: requires exactly one typed test_support record"
        )]);
    }
    Ok(Vec::new())
}

/// Check the closed scenario. Normal/build dependency activation additionally
/// requires the existing `no_shipped_dependency_enables_test_support` guard.
#[implements("FR-059-AC-25")]
pub fn check(
    root: &Path,
    facade: &str,
    item: &str,
    support: &TestSupport,
) -> Result<Vec<String>, String> {
    let Scenario::UndefinedFiniteKernelReport = support.scenario;
    if item != ITEM || facade != "fsl-replay" {
        return Ok(vec![format!(
            "{item}: not the approved fixed test-support scenario"
        )]);
    }
    let (packages, mut problems) = crate::widened_items::test_support_context(root, facade, item)?;
    let definer = packages
        .get("fsl-replay-clause")
        .ok_or("missing fsl-replay-clause package")?;
    let caller = packages.get(facade).ok_or("missing facade package")?;
    let mut definitions = Tree::default();
    definitions.read(&definer.join("src/lib.rs"))?;
    if !valid_definition(&definitions) {
        problems.push(format!("{item}: requires a public test-support-gated no-input function returning Result with the existing public ClauseRunReport and String error"));
    }
    if !default_off(definer)? {
        problems.push(format!(
            "{item}: test-support must be declared and default-off"
        ));
    }
    let expected: BTreeSet<_> = CALLERS
        .iter()
        .map(|name| format!("fsl_replay::{name}"))
        .collect();
    let declared: BTreeSet<_> = support.callers.iter().cloned().collect();
    if declared != expected || declared.len() != support.callers.len() {
        problems.push(format!(
            "{item}: test-support must name the four approved real test callers exactly once"
        ));
    }
    let mut tests = Tree::default();
    tests.read(&caller.join("src/lib.rs"))?;
    let functions: Vec<_> = tests
        .functions
        .iter()
        .map(|(name, function)| {
            let module = name.rsplit_once("::").map_or("", |(module, _)| module);
            (
                module
                    .split("::")
                    .filter(|part| !part.is_empty())
                    .map(str::to_owned)
                    .collect(),
                &function.item,
            )
        })
        .collect();
    let (exported, callers) =
        crate::widened_items::test_support_facade(facade, item, &tests.uses, &functions);
    if exported {
        problems.push(format!("{item}: facade re-exports test support"));
    }
    for caller in callers {
        let name = caller.join("::");
        if !expected.contains(&format!("fsl_replay::{name}"))
            || tests
                .functions
                .get(&name)
                .is_none_or(|function| !function.test)
        {
            problems.push(format!(
                "{item}: unapproved or production caller fsl_replay::{name}"
            ));
        }
    }
    for (name, function) in &tests.functions {
        let mut calls = Calls::default();
        calls.visit_block(&function.item.block);
        let full = format!("fsl_replay::{name}");
        if expected.contains(&full)
            && (!function.test
                || calls.direct != 1
                || calls.invalid_arguments
                || !function
                    .item
                    .attrs
                    .iter()
                    .any(|attr| attr.path().is_ident("test")))
        {
            problems.push(format!(
                "{item}: {full} must be a registered test with one direct no-argument call"
            ));
        }
        if calls.direct > 0 && (!function.test || !expected.contains(&full)) {
            problems.push(format!("{item}: unapproved or production caller {full}"));
        }
    }
    for name in CALLERS {
        if !tests.functions.contains_key(name) {
            problems.push(format!(
                "{item}: missing registered test caller fsl_replay::{name}"
            ));
        }
    }
    Ok(problems)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    const DEFINITION: &str = "pub fn undefined_finite_kernel_report() -> Result<crate::spine::clause::ClauseRunReport, String> { todo!() }";
    const LIB: &str = "#[cfg(feature = \"test-support\")] pub mod test_support; pub mod spine { pub mod clause { pub struct ClauseRunReport; } }";

    fn write(root: &Path, path: &str, text: &str) {
        let path = root.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn fixture() -> tempfile::TempDir {
        // Keep focused test fixtures on the worktree filesystem.
        let dir = tempfile::tempdir_in(std::env::current_dir().unwrap()).unwrap();
        write(
            dir.path(),
            "Cargo.toml",
            "[workspace]\nmembers = [\"fsl-replay\", \"fsl-replay-clause\"]\n",
        );
        for package in ["fsl-replay", "fsl-replay-clause"] {
            write(dir.path(), &format!("{package}/Cargo.toml"), &format!("[package]\nname = {package:?}\nversion = \"0.1.0\"\n[features]\ndefault = []\ntest-support = []\n"));
        }
        write(dir.path(), "fsl-replay-clause/src/lib.rs", LIB);
        write(
            dir.path(),
            "fsl-replay-clause/src/test_support.rs",
            DEFINITION,
        );
        write(
            dir.path(),
            "fsl-replay/src/lib.rs",
            "#[cfg(test)] mod clause_temporal_outcome_tests;",
        );
        let tests = CALLERS
            .iter()
            .map(|name| {
                format!(
                    "#[test] fn {}() {{ let _ = {ITEM}(); }}\n",
                    name.rsplit("::").next().unwrap()
                )
            })
            .collect::<String>();
        write(
            dir.path(),
            "fsl-replay/src/clause_temporal_outcome_tests.rs",
            &tests,
        );
        dir
    }

    fn support() -> TestSupport {
        TestSupport {
            scenario: Scenario::UndefinedFiniteKernelReport,
            callers: CALLERS
                .iter()
                .map(|name| format!("fsl_replay::{name}"))
                .collect(),
        }
    }

    fn problems(dir: &tempfile::TempDir) -> Vec<String> {
        check(dir.path(), "fsl-replay", ITEM, &support()).unwrap()
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn fixed_test_support_accepts_real_registered_test_calls() {
        let dir = fixture();
        assert!(problems(&dir).is_empty());
        let source = fs::read_to_string(
            dir.path()
                .join("fsl-replay/src/clause_temporal_outcome_tests.rs"),
        )
        .unwrap();
        write(
            dir.path(),
            "fsl-replay/src/lib.rs",
            &format!("#[cfg(test)] mod clause_temporal_outcome_tests {{ {source} }}"),
        );
        assert!(problems(&dir).is_empty());
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn fixed_test_support_rejects_inputs_generics_wrong_return_and_private_api() {
        for definition in [
            DEFINITION.replace("report()", "report(source: &str)"),
            DEFINITION.replace("report()", "report<T>()"),
            DEFINITION.replace("crate::spine::clause::ClauseRunReport", "()"),
            DEFINITION.replace("String>", "()>"),
            DEFINITION.replace("Result<", "").replace(", String>", ""),
            DEFINITION.replace("pub fn", "pub(crate) fn"),
            format!("#[doc(hidden)] {DEFINITION}"),
            String::new(),
        ] {
            let dir = fixture();
            write(
                dir.path(),
                "fsl-replay-clause/src/test_support.rs",
                &definition,
            );
            assert!(
                problems(&dir)
                    .iter()
                    .any(|problem| problem.contains("no-input function")),
                "{definition}"
            );
        }
        let dir = fixture();
        write(
            dir.path(),
            "fsl-replay-clause/src/lib.rs",
            &LIB.replace("pub struct ClauseRunReport", "struct ClauseRunReport"),
        );
        assert!(problems(&dir)
            .iter()
            .any(|problem| problem.contains("existing public ClauseRunReport")));
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn fixed_test_support_rejects_ungated_and_default_enabled_operations() {
        let dir = fixture();
        write(
            dir.path(),
            "fsl-replay-clause/src/lib.rs",
            &LIB.replace("#[cfg(feature = \"test-support\")]", ""),
        );
        assert!(problems(&dir)
            .iter()
            .any(|problem| problem.contains("test-support-gated")));
        let dir = fixture();
        write(dir.path(), "fsl-replay-clause/Cargo.toml", "[package]\nname = \"fsl-replay-clause\"\nversion = \"0.1.0\"\n[features]\ndefault = [\"outer\"]\nouter = [\"test-support\"]\ntest-support = []\n");
        assert!(problems(&dir)
            .iter()
            .any(|problem| problem.contains("default-off")));
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn fixed_test_support_rejects_fake_missing_import_only_and_unregistered_callers() {
        let dir = fixture();
        let mut fake = support();
        fake.callers[0] = "fsl_replay::invented_test".to_owned();
        assert!(check(dir.path(), "fsl-replay", ITEM, &fake)
            .unwrap()
            .iter()
            .any(|problem| problem.contains("four approved")));
        let path = "fsl-replay/src/clause_temporal_outcome_tests.rs";
        let original = fs::read_to_string(dir.path().join(path)).unwrap();
        write(
            dir.path(),
            path,
            &original.replace(&format!("let _ = {ITEM}();"), &format!("use {ITEM};")),
        );
        assert!(problems(&dir)
            .iter()
            .any(|problem| problem.contains("direct no-argument call")));
        write(dir.path(), path, &original.replace("#[test]", ""));
        assert!(problems(&dir)
            .iter()
            .any(|problem| problem.contains("registered test with one direct")));
        write(dir.path(), "fsl-replay/src/lib.rs", "");
        assert!(problems(&dir)
            .iter()
            .any(|problem| problem.contains("missing registered test caller")));
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn fixed_test_support_rejects_production_calls_and_facade_module_alias_exports() {
        for addition in [
            format!("fn production() {{ {ITEM}(); }}"),
            "use fsl_replay_clause::test_support as helper; fn production() { helper::undefined_finite_kernel_report(); }".to_owned(),
            "use fsl_replay_clause::test_support as helper; #[cfg(feature = \"test-support\")] fn production() { helper::undefined_finite_kernel_report(); }".to_owned(),
            format!("pub use {ITEM} as exposed;"),
            "pub use fsl_replay_clause::test_support as exposed;".to_owned(),
            "pub use fsl_replay_clause::test_support::*;".to_owned(),
            "use fsl_replay_clause::test_support as helper; pub use helper as exposed;".to_owned(),
            "#[cfg(feature = \"test-support\")] pub use fsl_replay_clause::test_support as exposed;".to_owned(),
        ] {
            let dir = fixture();
            write(dir.path(), "fsl-replay/src/lib.rs", &format!("#[cfg(test)] mod clause_temporal_outcome_tests; {addition}"));
            let found = problems(&dir);
            assert!(found.iter().any(|problem| problem.contains("production caller") || problem.contains("facade re-exports")), "{addition}: {found:?}");
        }
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn fixed_test_support_rejects_gated_callers_in_definer_and_peer() {
        let dir = fixture();
        let root = dir.path();
        let local = r#"
            #[cfg(feature = "test-support")]
            fn extra() { crate::test_support::undefined_finite_kernel_report(); }
        "#;
        write(
            root,
            "fsl-replay-clause/src/lib.rs",
            &format!("{LIB}{local}"),
        );
        assert!(problems(&dir)
            .iter()
            .any(|line| line.contains("caller in fsl-replay-clause")));
        write(root, "fsl-replay-clause/src/lib.rs", LIB);
        write(
            root,
            "Cargo.toml",
            r#"[workspace]
members = ["fsl-replay", "fsl-replay-clause", "peer"]
"#,
        );
        write(
            root,
            "peer/Cargo.toml",
            "[package]\nname = \"peer\"\nversion = \"0.1.0\"\n",
        );
        write(
            root,
            "peer/src/lib.rs",
            r#"
            #[cfg(feature = "test-support")]
            mod inner {
                use fsl_replay_clause::test_support as helper;
                pub fn extra() { helper::undefined_finite_kernel_report(); }
            }
        "#,
        );
        assert!(problems(&dir)
            .iter()
            .any(|line| line.contains("caller in peer")));
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn fixed_test_support_schema_rejects_unknown_fields_and_scenarios() {
        for text in [
            "scenario = \"undefined-finite-kernel-report\"\ncallers = []\nallow = true",
            "scenario = \"arbitrary-request\"\ncallers = []",
        ] {
            assert!(toml::from_str::<TestSupport>(text).is_err(), "{text}");
        }
        let dir = fixture();
        assert!(check(
            dir.path(),
            "fsl-replay",
            "fsl_replay_clause::test_support::arbitrary",
            &support()
        )
        .unwrap()
        .iter()
        .any(|problem| problem.contains("not the approved")));
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn fixed_test_support_requires_one_honest_inventory_record() {
        let dir = fixture();
        assert!(inventory(dir.path(), "fsl-replay", &[ITEM])
            .unwrap()
            .is_empty());
        for items in [vec![], vec![ITEM, ITEM]] {
            assert!(inventory(dir.path(), "fsl-replay", &items)
                .unwrap()
                .iter()
                .any(|problem| problem.contains("exactly one typed test_support record")));
        }
    }
}
