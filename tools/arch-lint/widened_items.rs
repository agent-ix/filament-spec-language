// SPDX-License-Identifier: AGPL-3.0-or-later
//! The guards on items widened for a crate split (ADR-039 criterion 3).
//!
//! The split crates of a facade are the workspace packages named
//! `<facade>-*`. A widened item is a `#[doc(hidden)] pub` item of a split
//! crate. Paths are read from `use` trees, paths, method calls and field
//! accesses outside test code; paths inside macro bodies are not read, and a
//! member's caller is matched by the member's name.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use ix_trace_rs::implements;
use syn::visit::Visit;

use crate::walk;

/// The longest chain of re-exports one path is followed through.
const REEXPORT_HOPS: usize = 16;

/// One `widened` row of the items file: the widened item's path from its
/// crate name (`fsl_replay_base::outcome::hex_bytes`) and the calling package.
#[derive(Clone, Debug)]
pub struct WidenedRow {
    /// The widened item.
    pub item: String,
    /// The higher split package that names it.
    pub caller: String,
}

/// One parsed source file of a package and its module path.
struct Source {
    module: Vec<String>,
    file: syn::File,
}

/// What a split package or the facade declares and names.
#[derive(Default)]
struct Scan {
    hidden: BTreeSet<Vec<String>>,
    /// Exported path to the path it re-exports.
    reexports: BTreeMap<Vec<String>, Vec<String>>,
    /// Targets of glob re-exports.
    globs: Vec<Vec<String>>,
    named: BTreeSet<Vec<String>>,
    members: BTreeSet<String>,
}

/// Check the widened items of `facade`'s split crates. `ranks` gives the rank
/// of each split package the plan names. Returns one line per violation.
#[implements("FR-059-AC-24")]
pub fn check(
    root: &Path,
    facade: &str,
    ranks: &BTreeMap<String, u8>,
    rows: &[WidenedRow],
) -> Result<Vec<String>, String> {
    let packages = packages(root)?;
    let prefix = format!("{facade}-");
    let mut problems = Vec::new();
    for (name, package) in &packages {
        if name == facade || name.starts_with(&prefix) {
            continue;
        }
        for dependency in package.dependencies.iter() {
            if dependency.starts_with(&prefix) {
                problems.push(format!(
                    "{name} depends on the split crate {dependency}; only {facade} and its split crates may"
                ));
            }
        }
    }

    let mut scans = BTreeMap::new();
    let mut facade_scan = Scan::default();
    let mut reexports = BTreeMap::new();
    for (name, package) in &packages {
        if name != facade && !name.starts_with(&prefix) {
            continue;
        }
        let scan = scan(&name.replace('-', "_"), &package.root)?;
        reexports.extend(scan.reexports.clone());
        if name == facade {
            facade_scan = scan;
        } else {
            scans.insert(name.clone(), scan);
        }
    }

    let listed: BTreeSet<Vec<String>> = rows.iter().map(|row| segments(&row.item)).collect();
    let hidden: BTreeSet<&Vec<String>> = scans.values().flat_map(|scan| &scan.hidden).collect();
    for item in &hidden {
        if !listed.contains(*item) {
            problems.push(format!(
                "{} is widened (`#[doc(hidden)] pub`) but has no `widened` row",
                item.join("::")
            ));
        }
    }

    for row in rows {
        let item = segments(&row.item);
        if !hidden.contains(&item) {
            problems.push(format!(
                "{}: a `widened` row names no `#[doc(hidden)] pub` item of a split crate",
                row.item
            ));
            continue;
        }
        let exported = facade_scan
            .reexports
            .values()
            .chain(&facade_scan.globs)
            .any(|target| item.starts_with(&follow(&reexports, target)));
        if exported {
            problems.push(format!("{}: {facade} re-exports a widened item", row.item));
        }
        let definer = scans
            .keys()
            .find(|name| item.first() == Some(&name.replace('-', "_")));
        let higher = definer
            .and_then(|name| ranks.get(name))
            .zip(ranks.get(&row.caller))
            .is_some_and(|(definer, caller)| caller > definer);
        let member = item
            .len()
            .checked_sub(2)
            .and_then(|index| item.get(index))
            .is_some_and(|owner| owner.starts_with(char::is_uppercase));
        let called = scans.get(&row.caller).is_some_and(|scan| {
            scan.named
                .iter()
                .any(|path| follow(&reexports, path) == item)
                || (member
                    && item
                        .last()
                        .is_some_and(|name| scan.members.contains(name.as_str())))
        });
        if !(higher && called) {
            problems.push(format!(
                "{}: no caller in the higher crate {}; remove the widening",
                row.item, row.caller
            ));
        }
    }
    Ok(problems)
}

fn segments(path: &str) -> Vec<String> {
    path.split("::").map(str::to_owned).collect()
}

/// `path` with every re-exported prefix replaced by what it names.
fn follow(reexports: &BTreeMap<Vec<String>, Vec<String>>, path: &[String]) -> Vec<String> {
    let mut path = path.to_vec();
    for _ in 0..REEXPORT_HOPS {
        let next = (1..=path.len()).rev().find_map(|length| {
            let (head, tail) = path.split_at_checked(length)?;
            let target = reexports.get(head)?;
            Some(target.iter().chain(tail).cloned().collect::<Vec<_>>())
        });
        match next {
            Some(next) if next != path => path = next,
            _ => break,
        }
    }
    path
}

struct Package {
    root: PathBuf,
    dependencies: BTreeSet<String>,
}

fn manifest(path: &Path) -> Result<toml::Value, String> {
    let text =
        fs::read_to_string(path).map_err(|error| format!("io: {error} ({})", path.display()))?;
    text.parse()
        .map_err(|error| format!("cannot parse {}: {error}", path.display()))
}

fn packages(root: &Path) -> Result<BTreeMap<String, Package>, String> {
    let workspace = manifest(&root.join("Cargo.toml"))?;
    let shared = workspace
        .get("workspace")
        .and_then(|workspace| workspace.get("dependencies"));
    let mut members = crate::size_ratchet::workspace_members(root)?;
    members.push(root.to_path_buf());
    let mut packages = BTreeMap::new();
    for member in members {
        let value = manifest(&member.join("Cargo.toml"))?;
        let Some(name) = value
            .get("package")
            .and_then(|package| package.get("name"))
            .and_then(toml::Value::as_str)
        else {
            continue;
        };
        let targets = value
            .get("target")
            .and_then(toml::Value::as_table)
            .into_iter()
            .flat_map(|targets| targets.values());
        let dependencies = std::iter::once(&value)
            .chain(targets)
            .flat_map(|table| {
                ["dependencies", "dev-dependencies", "build-dependencies"]
                    .iter()
                    .filter_map(|section| table.get(section)?.as_table())
            })
            .flatten()
            .map(|(alias, specification)| {
                let inherited = specification
                    .get("workspace")
                    .and_then(toml::Value::as_bool)
                    == Some(true);
                let specification = shared
                    .and_then(|shared| shared.get(alias))
                    .filter(|_| inherited)
                    .unwrap_or(specification);
                specification
                    .get("package")
                    .and_then(toml::Value::as_str)
                    .unwrap_or(alias)
                    .to_owned()
            })
            .collect();
        packages.insert(
            name.to_owned(),
            Package {
                root: member,
                dependencies,
            },
        );
    }
    Ok(packages)
}

fn sources(source_root: &Path) -> Result<Vec<Source>, String> {
    if !source_root.is_dir() {
        return Ok(Vec::new());
    }
    let files = walk::rs_files(source_root, |path, kind| {
        kind == walk::Kind::Dir || walk::is_rs(path)
    })
    .map_err(|error| format!("io: {} ({})", error.source, error.path.display()))?;
    let mut sources = Vec::new();
    for path in files.into_iter().filter(|path| walk::is_rs(path)) {
        let relative = path.strip_prefix(source_root).unwrap_or(&path);
        let mut module: Vec<String> = relative
            .with_extension("")
            .iter()
            .map(|part| part.to_string_lossy().into_owned())
            .collect();
        if module
            .iter()
            .any(|part| part == "tests" || part.ends_with("_tests"))
        {
            continue;
        }
        if module
            .last()
            .is_some_and(|stem| stem == "lib" || stem == "mod")
        {
            module.pop();
        }
        let text = fs::read_to_string(&path)
            .map_err(|error| format!("io: {error} ({})", path.display()))?;
        let file = syn::parse_file(&text)
            .map_err(|error| format!("cannot parse {}: {error}", path.display()))?;
        sources.push(Source { module, file });
    }
    Ok(sources)
}

fn scan(krate: &str, root: &Path) -> Result<Scan, String> {
    let mut scan = Scan::default();
    for source in sources(&root.join("src"))? {
        let mut module = vec![krate.to_owned()];
        module.extend(source.module);
        let mut bindings = Bindings::default();
        bindings.visit_file(&source.file);
        Collector {
            krate,
            module,
            owner: None,
            bindings: bindings.0,
            scan: &mut scan,
        }
        .visit_file(&source.file);
    }
    Ok(scan)
}

/// Every name a `use` in one file binds, to the path as written.
#[derive(Default)]
struct Bindings(BTreeMap<String, Vec<String>>);

impl<'ast> Visit<'ast> for Bindings {
    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        for (name, path) in leaves(&item.tree) {
            if let Some(name) = name {
                self.0.insert(name, path);
            }
        }
    }
}

/// Each leaf of a `use` tree: the name it binds (none for a glob) and its path.
fn leaves(tree: &syn::UseTree) -> Vec<(Option<String>, Vec<String>)> {
    walk::use_leaves(tree)
        .into_iter()
        .map(|leaf| {
            let mut path: Vec<String> = leaf.prefix.iter().map(|ident| ident.to_string()).collect();
            let name = match &leaf.kind {
                walk::UseLeafKind::Name(name) if name.ident == "self" => path.last().cloned(),
                walk::UseLeafKind::Name(name) => {
                    path.push(name.ident.to_string());
                    path.last().cloned()
                }
                walk::UseLeafKind::Rename(rename) => {
                    if rename.ident != "self" {
                        path.push(rename.ident.to_string());
                    }
                    Some(rename.rename.to_string())
                }
                walk::UseLeafKind::Glob(_) => None,
            };
            (name, path)
        })
        .collect()
}

fn doc_hidden(attributes: &[syn::Attribute]) -> bool {
    attributes.iter().any(|attribute| {
        attribute.path().is_ident("doc")
            && attribute
                .parse_args::<syn::Ident>()
                .is_ok_and(|argument| argument == "hidden")
    })
}

struct Collector<'a> {
    krate: &'a str,
    module: Vec<String>,
    owner: Option<String>,
    bindings: BTreeMap<String, Vec<String>>,
    scan: &'a mut Scan,
}

impl Collector<'_> {
    /// `path` as written, from its crate name.
    fn absolute(&self, path: &[String]) -> Vec<String> {
        let Some((first, rest)) = path.split_first() else {
            return Vec::new();
        };
        let mut head = match first.as_str() {
            "crate" => vec![self.krate.to_owned()],
            "self" => self.module.clone(),
            "super" => {
                let mut module = self.module.clone();
                module.pop();
                module
            }
            _ => vec![first.clone()],
        };
        let mut rest = rest;
        while let Some((_, tail)) = rest.split_first().filter(|(next, _)| *next == "super") {
            head.pop();
            rest = tail;
        }
        head.extend(rest.iter().cloned());
        head
    }

    fn declare(
        &mut self,
        visibility: &syn::Visibility,
        attributes: &[syn::Attribute],
        name: &syn::Ident,
    ) {
        if matches!(visibility, syn::Visibility::Public(_)) && doc_hidden(attributes) {
            let mut path = self.module.clone();
            path.extend(self.owner.clone());
            path.push(name.to_string());
            self.scan.hidden.insert(path);
        }
    }
}

macro_rules! declared {
    ($($visit:ident: $item:ty, $name:ident . $($ident:ident).+;)*) => {$(
        fn $visit(&mut self, item: &'ast $item) {
            if walk::test_only(&item.attrs) {
                return;
            }
            self.declare(&item.vis, &item.attrs, &item.$($ident).+);
            syn::visit::$visit(self, item);
        }
    )*};
}

impl<'ast> Visit<'ast> for Collector<'_> {
    declared! {
        visit_item_fn: syn::ItemFn, item.sig.ident;
        visit_item_struct: syn::ItemStruct, item.ident;
        visit_item_enum: syn::ItemEnum, item.ident;
        visit_item_const: syn::ItemConst, item.ident;
        visit_item_static: syn::ItemStatic, item.ident;
        visit_item_type: syn::ItemType, item.ident;
        visit_item_trait: syn::ItemTrait, item.ident;
        visit_impl_item_fn: syn::ImplItemFn, item.sig.ident;
        visit_impl_item_const: syn::ImplItemConst, item.ident;
    }

    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        if walk::test_only(&item.attrs) {
            return;
        }
        self.declare(&item.vis, &item.attrs, &item.ident);
        self.module.push(item.ident.to_string());
        syn::visit::visit_item_mod(self, item);
        self.module.pop();
    }

    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        if walk::test_only(&item.attrs) {
            return;
        }
        let owner = match item.self_ty.as_ref() {
            syn::Type::Path(path) => path.path.segments.last(),
            _ => None,
        };
        let previous = std::mem::replace(
            &mut self.owner,
            owner.map(|segment| segment.ident.to_string()),
        );
        syn::visit::visit_item_impl(self, item);
        self.owner = previous;
    }

    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        if walk::test_only(&item.attrs) {
            return;
        }
        let public = matches!(item.vis, syn::Visibility::Public(_));
        for (name, written) in leaves(&item.tree) {
            // A bare `child::Item` path in a `use` names a child module.
            let child = written.first().is_some_and(|first| {
                !matches!(first.as_str(), "crate" | "self" | "super")
                    && !first.starts_with(self.krate.split('_').next().unwrap_or(self.krate))
            });
            let target = if child {
                let mut target = self.module.clone();
                target.extend(written.iter().cloned());
                target
            } else {
                self.absolute(&written)
            };
            self.scan.named.insert(target.clone());
            match name {
                Some(name) if public => {
                    let mut exported = self.module.clone();
                    exported.push(name);
                    if exported != target {
                        self.scan.reexports.insert(exported, target);
                    }
                }
                None if public => self.scan.globs.push(target),
                _ => {}
            }
        }
    }

    fn visit_path(&mut self, path: &'ast syn::Path) {
        let mut written: Vec<String> = path
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect();
        if let Some(bound) = written.first().and_then(|first| self.bindings.get(first)) {
            written.splice(..1, bound.iter().cloned());
        }
        let named = self.absolute(&written);
        self.scan.named.insert(named);
        syn::visit::visit_path(self, path);
    }

    fn visit_expr_method_call(&mut self, call: &'ast syn::ExprMethodCall) {
        self.scan.members.insert(call.method.to_string());
        syn::visit::visit_expr_method_call(self, call);
    }

    fn visit_expr_field(&mut self, field: &'ast syn::ExprField) {
        if let syn::Member::Named(name) = &field.member {
            self.scan.members.insert(name.to_string());
        }
        syn::visit::visit_expr_field(self, field);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    const BASE: &str = "#[doc(hidden)]\npub fn hex_bytes() {}\n";
    const ENGINE: &str = "use app_base::hex_bytes;\nfn read() { hex_bytes(); }\n";

    fn write(root: &Path, relative: &str, contents: &str) {
        let path = root.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    fn member(root: &Path, name: &str, dependencies: &str, lib: &str) {
        let manifest = format!("[package]\nname = \"{name}\"\n[dependencies]\n{dependencies}");
        write(root, &format!("{name}/Cargo.toml"), &manifest);
        write(root, &format!("{name}/src/lib.rs"), lib);
    }

    /// A facade `app`, a base crate with one widened function, an engine that
    /// calls it, and an outside package `tool`.
    fn fixture(facade: &str, base: &str, engine: &str, tool: &str) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        write(
            root,
            "Cargo.toml",
            "[workspace]\nmembers = [\"app\", \"app-base\", \"app-engine\", \"tool\"]\n",
        );
        member(root, "app", "app-base = {}\n", facade);
        member(root, "app-base", "", base);
        member(root, "app-engine", "app-base = {}\n", engine);
        member(root, "tool", tool, "");
        dir
    }

    fn problems(dir: &tempfile::TempDir, rows: &[(&str, &str)]) -> Vec<String> {
        let ranks = BTreeMap::from([("app-base".to_owned(), 0), ("app-engine".to_owned(), 3)]);
        let rows: Vec<WidenedRow> = rows
            .iter()
            .map(|(item, caller)| WidenedRow {
                item: (*item).to_owned(),
                caller: (*caller).to_owned(),
            })
            .collect();
        check(dir.path(), "app", &ranks, &rows).unwrap()
    }

    const ROW: (&str, &str) = ("app_base::hex_bytes", "app-engine");

    #[test]
    #[trace("FR-059-AC-24")]
    fn a_listed_widened_item_with_a_higher_caller_passes() {
        let dir = fixture("pub use app_base::Other;\n", BASE, ENGINE, "app = {}\n");
        assert_eq!(problems(&dir, &[ROW]), Vec::<String>::new());
    }

    #[test]
    #[trace("FR-059-AC-24")]
    fn an_outside_package_may_not_depend_on_a_split_crate() {
        let dir = fixture("", BASE, ENGINE, "renamed = { package = \"app-base\" }\n");
        let found = problems(&dir, &[ROW]);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found[0].starts_with("tool depends on the split crate app-base"));
    }

    #[test]
    #[trace("FR-059-AC-24")]
    fn the_facade_may_not_re_export_a_widened_item() {
        for facade in [
            "pub use app_base::hex_bytes;\n",
            "pub use app_base::hex_bytes as hex;\n",
            "pub use app_base::*;\n",
            "pub use app_base as base;\n",
        ] {
            let dir = fixture(facade, BASE, ENGINE, "");
            let found = problems(&dir, &[ROW]);
            assert_eq!(
                found,
                ["app_base::hex_bytes: app re-exports a widened item"],
                "{facade}"
            );
        }
    }

    #[test]
    #[trace("FR-059-AC-24")]
    fn a_widened_item_without_a_higher_caller_fails() {
        let unused = fixture(
            "",
            BASE,
            "#[cfg(test)]\nfn t() { app_base::hex_bytes(); }\n",
            "",
        );
        let found = problems(&unused, &[ROW]);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found[0].contains("no caller in the higher crate app-engine"));

        let method =
            "pub struct Wire;\nimpl Wire {\n    #[doc(hidden)]\n    pub fn seconds(&self) {}\n}\n";
        let row = ("app_base::Wire::seconds", "app-engine");
        let called = fixture(
            "",
            method,
            "fn r(w: &app_base::Wire) { w.seconds(); }\n",
            "",
        );
        assert_eq!(problems(&called, &[row]), Vec::<String>::new());
        let stale = fixture("", method, "", "");
        assert_eq!(problems(&stale, &[row]).len(), 1);
    }

    #[test]
    #[trace("FR-059-AC-24")]
    fn a_widened_item_must_be_listed_and_a_row_must_name_one() {
        let dir = fixture("", BASE, ENGINE, "");
        assert_eq!(
            problems(&dir, &[]),
            ["app_base::hex_bytes is widened (`#[doc(hidden)] pub`) but has no `widened` row"]
        );
        let plain = fixture("", "pub fn hex_bytes() {}\n", ENGINE, "");
        let found = problems(&plain, &[ROW]);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found[0].contains("names no `#[doc(hidden)] pub` item"));
    }
}
