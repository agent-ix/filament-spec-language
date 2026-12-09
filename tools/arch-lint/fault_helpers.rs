// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-059: keep primitive fault and malformed helpers in the designated module,
//! and keep that module below every domain ([`direction`]).

mod direction;

use std::{
    collections::BTreeSet,
    fs,
    ops::ControlFlow,
    path::{Path, PathBuf},
    process::Command,
};

use arch_lint::error::{Code, Error, Result};
use arch_lint::walk::{self, TokenLevels, UseLeafKind};
use ix_trace_rs::implements;
use proc_macro2::TokenTree;
use syn::{punctuated::Punctuated, Attribute, Item, ItemFn, ItemMod, Meta, Token};

/// The primitive fault types of FR-059.
const PRIMITIVES: [&str; 2] = ["InternalFault", "FaultEnvelope"];

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Helper {
    module: Vec<String>,
    name: String,
    signature: String,
    line: usize,
    /// Whether the return type names a primitive fault type.
    returns_primitive: bool,
}

fn designated_module(module: &[String]) -> bool {
    module.last().is_some_and(|part| part == "fault")
}

fn cfg_implies_test(predicate: &Meta) -> bool {
    match predicate {
        Meta::Path(path) => path.is_ident("test"),
        Meta::List(list) if list.path.is_ident("all") => list
            .parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
            .is_ok_and(|predicates| predicates.iter().any(cfg_implies_test)),
        Meta::List(list) if list.path.is_ident("any") => list
            .parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
            .is_ok_and(|predicates| {
                !predicates.is_empty() && predicates.iter().all(cfg_implies_test)
            }),
        _ => false,
    }
}

fn is_test_only(attributes: &[Attribute]) -> bool {
    attributes.iter().any(|attribute| {
        attribute.path().is_ident("test")
            || (attribute.path().is_ident("cfg")
                && attribute
                    .parse_args::<Meta>()
                    .is_ok_and(|predicate| cfg_implies_test(&predicate)))
    })
}

use quote::ToTokens;

/// Collects whether a token stream holds one of `names`.
struct Mentions<'a> {
    names: &'a BTreeSet<String>,
}

impl TokenLevels for Mentions<'_> {
    type Mode = ();
    type Stop = ();

    fn visit(
        &mut self,
        trees: &[TokenTree],
        from: usize,
        (): &(),
    ) -> ControlFlow<(), walk::Next<()>> {
        for (index, tree) in trees.iter().enumerate().skip(from) {
            match tree {
                TokenTree::Ident(ident) if self.names.contains(&ident.to_string()) => {
                    return ControlFlow::Break(());
                }
                TokenTree::Group(_) => {
                    return ControlFlow::Continue(walk::Next::Descend {
                        index,
                        mode: (),
                        resume: index + 1,
                    });
                }
                _ => {}
            }
        }
        ControlFlow::Continue(walk::Next::Done)
    }

    fn after(&mut self, _: &[TokenTree], _: usize, (): &()) -> ControlFlow<()> {
        ControlFlow::Continue(())
    }
}

fn mentions(node: &impl ToTokens, names: &BTreeSet<String>) -> bool {
    walk::token_levels(node.to_token_stream(), (), &mut Mentions { names }).is_break()
}

/// The primitive fault names of one file: the types themselves, their `use`
/// renames and the `type` aliases that name any of these.
#[derive(Default)]
struct Declared<'a> {
    renames: Vec<(String, String)>,
    aliases: Vec<&'a syn::ItemType>,
}

impl<'a> walk::ModuleItems<'a> for Declared<'a> {
    fn item(&mut self, item: &'a Item) {
        match item {
            Item::Use(item) => {
                for leaf in walk::use_leaves(&item.tree) {
                    if let UseLeafKind::Rename(rename) = leaf.kind {
                        self.renames
                            .push((rename.ident.to_string(), rename.rename.to_string()));
                    }
                }
            }
            Item::Type(item) => self.aliases.push(item),
            _ => {}
        }
    }

    fn module(&mut self, _: &'a ItemMod) -> bool {
        true
    }

    fn exit_module(&mut self, _: &'a ItemMod) {}
}

fn primitive_names(items: &[Item]) -> BTreeSet<String> {
    let mut declared = Declared::default();
    walk::module_items(items, &mut declared);
    let mut names: BTreeSet<String> = PRIMITIVES.map(str::to_owned).into();
    loop {
        let before = names.len();
        for (original, rename) in &declared.renames {
            if names.contains(original) {
                names.insert(rename.clone());
            }
        }
        for alias in &declared.aliases {
            if mentions(&alias.ty, &names) {
                names.insert(alias.ident.to_string());
            }
        }
        if names.len() == before {
            return names;
        }
    }
}

fn collect_items(
    items: &[Item],
    primitives: &BTreeSet<String>,
    module: &mut Vec<String>,
    out: &mut Vec<Helper>,
) {
    for item in items {
        match item {
            Item::Fn(function) if !is_test_only(&function.attrs) => {
                collect_function(function, primitives, module, out);
            }
            Item::Mod(child) if !is_test_only(&child.attrs) => {
                collect_module(child, primitives, module, out);
            }
            _ => {}
        }
    }
}

fn collect_module(
    item: &ItemMod,
    primitives: &BTreeSet<String>,
    module: &mut Vec<String>,
    out: &mut Vec<Helper>,
) {
    module.push(item.ident.to_string());
    if let Some((_, items)) = &item.content {
        collect_items(items, primitives, module, out);
    }
    module.pop();
}

fn collect_function(
    function: &ItemFn,
    primitives: &BTreeSet<String>,
    module: &[String],
    out: &mut Vec<Helper>,
) {
    let name = function.sig.ident.to_string();
    if matches!(name.as_str(), "fault" | "malformed") {
        let start = function.sig.fn_token.span.start().line;
        out.push(Helper {
            module: module.to_vec(),
            name,
            signature: function.sig.to_token_stream().to_string(),
            line: start,
            returns_primitive: match &function.sig.output {
                syn::ReturnType::Default => false,
                syn::ReturnType::Type(_, ty) => mentions(ty, primitives),
            },
        });
    }
}

fn source_module(path: &Path) -> Vec<String> {
    let Some(source_index) = path
        .components()
        .position(|component| component.as_os_str() == "src")
    else {
        return Vec::new();
    };
    let components: Vec<_> = path.components().skip(source_index + 1).collect();
    let mut modules: Vec<String> = components
        .iter()
        .filter_map(|component| component.as_os_str().to_str())
        .map(str::to_owned)
        .collect();
    if let Some(last) = modules.last().cloned() {
        if last == "lib.rs" || last == "main.rs" || last == "mod.rs" {
            modules.pop();
        } else if let Some(stem) = last.strip_suffix(".rs") {
            *modules.last_mut().expect("last module exists") = stem.to_owned();
        }
    }
    modules
}

#[expect(clippy::arc_with_non_send_sync, reason = "cached syntax trees are clone-shared among single-threaded source guards")]
fn parse_helpers(source: &str, path: &Path) -> Result<Vec<Helper>> {
    let parsed = match arch_lint::workspace::shared_syntax_path(path) {
        Some(parsed) => parsed?,
        None => std::sync::Arc::new(
            syn::parse_file(source).map_err(|error| Error::source_parse(path, error))?,
        ),
    };
    let mut result = Vec::new();
    collect_items(
        &parsed.items,
        &primitive_names(&parsed.items),
        &mut source_module(path),
        &mut result,
    );
    Ok(result)
}

fn collect_fault_modules(items: &[Item], module: &mut Vec<String>, out: &mut BTreeSet<String>) {
    for item in items {
        if let Item::Mod(child) = item {
            if is_test_only(&child.attrs) {
                continue;
            }
            module.push(child.ident.to_string());
            if designated_module(module) {
                out.insert(module.join("::"));
            }
            if let Some((_, items)) = &child.content {
                collect_fault_modules(items, module, out);
            }
            module.pop();
        }
    }
}

#[expect(clippy::arc_with_non_send_sync, reason = "cached syntax trees are clone-shared among single-threaded source guards")]
fn parse_fault_modules(source: &str, path: &Path) -> Result<BTreeSet<String>> {
    let parsed = match arch_lint::workspace::shared_syntax_path(path) {
        Some(parsed) => parsed?,
        None => std::sync::Arc::new(
            syn::parse_file(source).map_err(|error| Error::source_parse(path, error))?,
        ),
    };
    let mut modules = BTreeSet::new();
    let mut module = source_module(path);
    if designated_module(&module) {
        modules.insert(module.join("::"));
    }
    collect_fault_modules(&parsed.items, &mut module, &mut modules);
    Ok(modules)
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

fn current_designated_modules(root: &Path, crate_name: &str) -> Result<BTreeSet<String>> {
    let source = format!("{crate_name}/src");
    let files = git(root, &["ls-files", "--", &source])?;
    let mut modules = BTreeSet::new();
    for relative in files.lines().filter(|path| is_rust_source(path)) {
        let path = PathBuf::from(relative);
        let current_path = root.join(&path);
        if !current_path.is_file() {
            continue;
        }
        let current = match arch_lint::workspace::shared_text_path(&current_path) {
            Some(current) => current?.to_string(),
            None => fs::read_to_string(&current_path)
                .map_err(|error| Error::io(&current_path, error))?,
        };
        modules.extend(parse_fault_modules(&current, &path)?);
    }
    Ok(modules)
}

fn is_rust_source(path: &str) -> bool {
    path.ends_with(".rs")
}

fn is_new(helper: &Helper, baseline: &[Helper]) -> bool {
    !baseline.iter().any(|old| {
        old.module == helper.module && old.name == helper.name && old.signature == helper.signature
    })
}

fn helper_module(crate_name: &str, helper: &Helper) -> Option<(String, String)> {
    if !designated_module(&helper.module) {
        return None;
    }
    Some((crate_name.to_owned(), helper.module.join("::")))
}

/// Whether a newly added helper breaks the one-primitive-builder rule: it
/// returns a primitive fault from outside the designated module.
#[implements("FR-059-AC-16")]
fn is_local_primitive_helper(helper: &Helper) -> bool {
    helper.returns_primitive && !designated_module(&helper.module)
}

fn has_one_designated_module(modules: &BTreeSet<String>) -> bool {
    modules.len() <= 1
}

/// Compares the new helper definitions of the Rust files changed from `base`
/// with their prior module/name/signature identities, then checks the
/// direction of every fault module.
pub(crate) fn run(root: &Path, base: &str) -> Result<(String, bool)> {
    let changed = git(root, &["diff", "--name-only", base, "--"])?;
    let mut findings = Vec::new();
    let mut crates_with_new_helpers = BTreeSet::new();
    for relative in changed.lines().filter(|path| is_rust_source(path)) {
        let path = PathBuf::from(relative);
        let current_path = root.join(&path);
        if !current_path.is_file() {
            continue;
        }
        let current = match arch_lint::workspace::shared_text_path(&current_path) {
            Some(current) => current?.to_string(),
            None => fs::read_to_string(&current_path)
                .map_err(|error| Error::io(&current_path, error))?,
        };
        let baseline = base_source(root, base, relative)?;
        let old = baseline
            .as_deref()
            .map(|source| parse_helpers(source, &path))
            .transpose()?
            .unwrap_or_default();
        for helper in parse_helpers(&current, &path)? {
            if is_new(&helper, &old) {
                let crate_name = relative.split('/').next().unwrap_or(relative);
                if helper_module(crate_name, &helper).is_some() {
                    crates_with_new_helpers.insert(crate_name);
                } else if is_local_primitive_helper(&helper) {
                    findings.push((relative.to_owned(), helper));
                }
            }
        }
    }
    for crate_name in crates_with_new_helpers {
        let modules = current_designated_modules(root, crate_name)?;
        if !has_one_designated_module(&modules) {
            findings.push((
                crate_name.to_owned(),
                Helper {
                    module: modules.into_iter().collect(),
                    name: "fault module".to_owned(),
                    signature: String::new(),
                    line: 0,
                    returns_primitive: false,
                },
            ));
        }
    }

    let direction = direction::scan_workspace(root)?;
    let passed = findings.is_empty() && direction.violations.is_empty();

    let mut report = String::from("FR-059 fault-helper and fault-module direction check\n");
    report.push_str(&format!(
        "  fault modules scanned: {}\n",
        direction.modules.len()
    ));
    if passed {
        report.push_str("  PASS\n");
        return Ok((report, true));
    }
    if !findings.is_empty() {
        report.push_str(
            "  FAIL (new primitive fault helpers belong in the designated fault module)\n",
        );
    }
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
    if !direction.violations.is_empty() {
        report.push_str("  FAIL (a fault module may not name anything above the primitives)\n");
    }
    for violation in direction.violations {
        report.push_str(&format!(
            "    {}:{}: {} {}\n",
            violation.file, violation.line, violation.rule, violation.path
        ));
    }
    Ok((report, false))
}

#[cfg(test)]
mod tests {
    use super::{
        designated_module, has_one_designated_module, helper_module, is_local_primitive_helper,
        is_new, parse_fault_modules, parse_helpers,
    };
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
        let helpers = parse_helpers(source, Path::new("fsl-example/src/fixture.rs")).unwrap();
        assert_eq!(helpers.len(), 1);
        assert!(designated_module(&helpers[0].module));
    }

    #[test]
    #[trace("FR-059-AC-16")]
    fn the_crate_fault_file_is_the_designated_module() {
        let helpers = parse_helpers(
            "fn fault() {}\nfn malformed() {}",
            Path::new("fsl-replay/src/fault.rs"),
        )
        .unwrap();
        assert_eq!(helpers.len(), 2);
        assert!(helpers
            .iter()
            .all(|helper| designated_module(&helper.module)));
    }

    #[test]
    #[trace("FR-059-AC-16")]
    fn one_nested_fault_module_is_designated() {
        let helpers = parse_helpers(
            "mod fault { fn malformed() {} }",
            Path::new("fsl-package/src/bare.rs"),
        )
        .unwrap();
        assert_eq!(helpers.len(), 1);
        let module = helper_module("fsl-package", &helpers[0]).unwrap();
        assert_eq!(module, ("fsl-package".to_owned(), "bare::fault".to_owned()));
    }

    #[test]
    #[trace("FR-059-AC-16")]
    fn one_fault_module_is_accepted_without_named_helpers() {
        let modules = parse_fault_modules(
            "fn identity() {}",
            Path::new("fsl-package/src/bare/fault.rs"),
        )
        .unwrap();
        assert_eq!(modules, ["bare::fault".to_owned()].into_iter().collect());
        assert!(has_one_designated_module(&modules));
    }

    #[test]
    #[trace("FR-059-AC-16")]
    fn arbitrary_helpers_do_not_hide_a_second_fault_module() {
        let fault_file =
            parse_fault_modules("fn identity() {}", Path::new("fsl-eval/src/fault.rs")).unwrap();
        let declared_nested = parse_fault_modules(
            "mod replay { mod fault { fn identity() {} } }",
            Path::new("fsl-eval/src/lib.rs"),
        )
        .unwrap();
        let modules: std::collections::BTreeSet<String> =
            fault_file.union(&declared_nested).cloned().collect();
        assert!(modules.contains("fault"));
        assert!(modules.contains("replay::fault"));
        assert!(!has_one_designated_module(&modules));
    }

    #[test]
    #[trace("FR-059-AC-16")]
    fn second_fault_module_path_is_rejected() {
        let helpers = parse_helpers(
            "mod fault { fn fault() {} }",
            Path::new("fsl-package/src/lib.rs"),
        )
        .unwrap();
        let nested = parse_helpers(
            "mod fault { fn malformed() {} }",
            Path::new("fsl-package/src/bare.rs"),
        )
        .unwrap();
        assert_eq!(helpers.len(), 1);
        assert_eq!(nested.len(), 1);
        assert!(designated_module(&helpers[0].module));
        assert!(designated_module(&nested[0].module));
        let modules = [helpers[0].module.join("::"), nested[0].module.join("::")]
            .into_iter()
            .collect();
        assert!(!has_one_designated_module(&modules));
    }

    #[test]
    #[trace("FR-059-AC-16")]
    fn multiple_nested_fault_modules_are_distinct_crate_helpers() {
        let first = parse_helpers(
            "mod fault { fn fault() {} }",
            Path::new("fsl-package/src/bare.rs"),
        )
        .unwrap();
        let second = parse_helpers(
            "mod fault { fn malformed() {} }",
            Path::new("fsl-package/src/protocol_view.rs"),
        )
        .unwrap();
        let modules = [first[0].module.join("::"), second[0].module.join("::")]
            .into_iter()
            .collect::<std::collections::BTreeSet<_>>();

        assert!(!has_one_designated_module(&modules));
        assert!(modules.contains("bare::fault"));
        assert!(modules.contains("protocol_view::fault"));
    }

    #[test]
    #[trace("FR-059-AC-16")]
    fn cfg_predicates_exclude_only_items_that_require_test() {
        let helpers = parse_helpers(
            r#"
                #[cfg(not(test))] fn fault() {}
                #[cfg(any(test, feature = "diagnostics"))] fn malformed() {}
                #[cfg(all(test, feature = "diagnostics"))] fn fault() {}
            "#,
            Path::new("fsl-example/src/fixture.rs"),
        )
        .unwrap();

        assert_eq!(helpers.len(), 2);
        assert_eq!(helpers[0].name, "fault");
        assert_eq!(helpers[1].name, "malformed");
    }

    #[test]
    #[trace("FR-059-AC-16")]
    fn newly_added_local_primitive_helpers_are_reported() {
        for source in [
            "fn fault() -> InternalFault { loop {} }",
            "fn malformed() -> FaultEnvelope { loop {} }",
            "fn fault() -> Option<Box<InternalFault>> { loop {} }",
            "fn fault() -> Result<(), InternalFault> { loop {} }",
            "fn fault() -> (u8, Vec<Arc<FaultEnvelope>>) { loop {} }",
            "use sv::InternalFault as Identity;\nfn fault() -> Identity { loop {} }",
            "type Stop = Option<InternalFault>;\ntype Outer = Stop;\nfn fault() -> Outer { loop {} }",
            "mod nested { fn malformed() -> sv::catalog::InternalFault { loop {} } }",
        ] {
            let helpers = parse_helpers(source, Path::new("fsl-example/src/fixture.rs")).unwrap();
            assert_eq!(helpers.len(), 1, "{source}");
            assert!(is_local_primitive_helper(&helpers[0]), "{source}");
        }
    }

    #[test]
    #[trace("FR-059-AC-16")]
    fn domain_typed_and_designated_helpers_pass() {
        for (path, source) in [
            (
                "fsl-example/src/errors.rs",
                "fn malformed(member: &str) -> IdentityFileRefusal { loop {} }",
            ),
            (
                "fsl-example/src/errors.rs",
                "fn fault(invariant: InternalFault) -> StageFailure<Cause> { loop {} }",
            ),
            ("fsl-example/src/errors.rs", "fn fault() {}"),
            (
                "fsl-example/src/fault.rs",
                "fn fault() -> InternalFault { loop {} }",
            ),
        ] {
            let helpers = parse_helpers(source, Path::new(path)).unwrap();
            assert_eq!(helpers.len(), 1, "{source}");
            assert!(!is_local_primitive_helper(&helpers[0]), "{source}");
        }
    }

    #[test]
    #[trace("FR-059-AC-16")]
    fn unchanged_baseline_helper_does_not_count_as_new() {
        let baseline =
            parse_helpers("fn fault() {}", Path::new("fsl-example/src/fixture.rs")).unwrap();
        let current = parse_helpers(
            "fn fault() { let _ = 1; }",
            Path::new("fsl-example/src/fixture.rs"),
        )
        .unwrap();
        assert!(!is_new(&current[0], &baseline));
    }
}
