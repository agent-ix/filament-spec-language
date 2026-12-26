// SPDX-License-Identifier: AGPL-3.0-or-later
//! The guards on items widened for a crate split (ADR-039 criterion 3).
//!
//! The split crates of a facade are the workspace packages named
//! `<facade>-*`. A widened item is a `#[doc(hidden)] pub` item of a split
//! crate. Paths are read from `use` trees, paths, method calls and field
//! accesses outside test code; paths inside macro bodies are not read, and a
//! member's caller is matched by the member's name. During a staged cut,
//! a caller still in the facade must belong to a higher-ranked module or
//! item in the selected plan; a facade import alone is not a caller.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use ix_trace_rs::implements;
use syn::visit::Visit;

use crate::walk;

mod boundary;
mod preexisting;
mod results;
pub use preexisting::PreexistingPublic;

pub use boundary::{check_outside_dependencies, check_replay_boundary};

/// The longest chain of re-exports one path is followed through.
const REEXPORT_HOPS: usize = 16;

/// One `widened` row of the items file: the widened item's path from its
/// crate name (`fsl_replay_base::outcome::hex_bytes`) and the calling package.
#[derive(Clone, Debug)]
pub struct WidenedRow {
    /// The widened item.
    pub item: String,
    /// The higher split package, or facade holding a higher-ranked caller.
    pub caller: String,
    /// Additional caller packages measured for this exact item.
    pub also_called_by: Vec<String>,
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
    results: results::Results,
    inferred: BTreeSet<Vec<String>>,
    /// Members of an extension trait and the lexical scopes that import it.
    traits: BTreeMap<Vec<String>, BTreeSet<String>>,
    extensions: BTreeMap<Vec<String>, BTreeSet<Vec<String>>>,
    /// Exported path to the path it re-exports.
    reexports: BTreeMap<Vec<String>, Vec<String>>,
    /// Private imports can be named through a parent path by another module.
    /// Resolve them for callers without treating them as public exports.
    aliases: BTreeMap<Vec<String>, Vec<String>>,
    /// Targets of glob re-exports.
    globs: Vec<Vec<String>>,
    /// Imports count for existing physical split-package callers, but do not
    /// establish the rank of a caller still in the facade.
    imported: BTreeSet<Vec<String>>,
    /// References by lexical module/item path, without the crate prefix.
    callers: BTreeMap<Vec<String>, References>,
}

#[derive(Default)]
struct References {
    named: BTreeSet<Vec<String>>,
    members: BTreeSet<String>,
}

impl References {
    #[implements("FR-059-AC-25")]
    fn calls(&self, item: &[String], member: bool) -> bool {
        self.named
            .range(item.to_vec()..)
            .next()
            .is_some_and(|path| path.starts_with(item))
            || (member
                && item
                    .last()
                    .is_some_and(|name| self.members.contains(name.as_str())))
    }
}

/// Check the widened items of `facade`'s split crates. `ranks` gives the rank
/// of each split package the plan names; `facade_ranks` gives all of the
/// plan's module/item prefixes, relative to its source root. Returns one
/// line per violation.
#[implements("FR-059-AC-25")]
pub fn check(
    root: &Path,
    facade: &str,
    ranks: &BTreeMap<String, u8>,
    facade_ranks: &BTreeMap<Vec<String>, u8>,
    rows: &[WidenedRow],
) -> Result<Vec<String>, String> {
    let packages = packages(root)?;
    let mut problems = boundary::dependency_problems(&packages.members, facade, None)?;
    problems.extend(check_items(
        &packages.members,
        facade,
        ranks,
        facade_ranks,
        rows,
        &[],
    )?);
    Ok(problems)
}

/// Check measured widened rows independently of declared dependency edges.
/// The dispatcher checks dependencies even when it has no items file.
#[implements("FR-059-AC-25")]
pub fn check_widened(
    root: &Path,
    facade: &str,
    ranks: &BTreeMap<String, u8>,
    facade_ranks: &BTreeMap<Vec<String>, u8>,
    rows: &[WidenedRow],
    preserved: &[(&str, &PreexistingPublic)],
) -> Result<Vec<String>, String> {
    let mut original = Vec::new();
    for (item, evidence) in preserved {
        evidence.verify(root, facade, item)?;
        original.push((segments(item), evidence.original()));
    }
    check_items(
        &packages(root)?.members,
        facade,
        ranks,
        facade_ranks,
        rows,
        &original,
    )
}

#[implements("FR-059-AC-25")]
fn check_items(
    packages: &BTreeMap<String, Package>,
    facade: &str,
    ranks: &BTreeMap<String, u8>,
    facade_ranks: &BTreeMap<Vec<String>, u8>,
    rows: &[WidenedRow],
    original: &[(Vec<String>, Vec<String>)],
) -> Result<Vec<String>, String> {
    let prefix = format!("{facade}-");
    let mut problems = Vec::new();

    let mut scans = BTreeMap::new();
    let mut facade_scan = Scan::default();
    let mut reexports = BTreeMap::new();
    for (name, package) in packages {
        if name != facade
            && !name.starts_with(&prefix)
            && !package
                .dependencies
                .iter()
                .any(|edge| edge.target.starts_with(&prefix))
        {
            continue;
        }
        let externs = package
            .dependencies
            .iter()
            .filter(|edge| edge.target.starts_with(&prefix))
            .map(|edge| (edge.alias.replace('-', "_"), edge.target.replace('-', "_")))
            .collect();
        let mut scan =
            scan_with_dependencies(&name.replace('-', "_"), &package.root, false, &externs)?;
        if !name.starts_with(&prefix) {
            scan.hidden.clear();
        }
        reexports.extend(scan.aliases.clone());
        reexports.extend(scan.reexports.clone());
        if name == facade {
            facade_scan = scan;
        } else {
            scans.insert(name.clone(), scan);
        }
    }

    let mut results = results::Results::default();
    for scan in scans.values_mut().chain(std::iter::once(&mut facade_scan)) {
        results.extend(std::mem::take(&mut scan.results));
    }
    let (verdicts, receivers) = results.resolve(&reexports);
    // Resolve each use site once. A path to an associated item names its
    // owner too. A bare import still contributes no facade call.
    for scan in scans.values_mut().chain(std::iter::once(&mut facade_scan)) {
        for references in scan.callers.values_mut() {
            references.named = references
                .named
                .iter()
                .map(|path| follow(&reexports, path))
                .collect();
            for path in &references.named {
                if let Some(types) = receivers.get(path) {
                    scan.inferred.extend(types.iter().cloned());
                }
            }
        }
    }
    // An extension trait is used only where a scope imports the trait and
    // a caller in that scope actually refers to one of its members.
    for (scope, imports) in &facade_scan.extensions {
        for import in imports {
            let target = follow(&reexports, import);
            let Some(names) = scans.values().find_map(|scan| scan.traits.get(&target)) else {
                continue;
            };
            for (_, references) in facade_scan
                .callers
                .range_mut(scope.clone()..)
                .take_while(|(path, _)| path.starts_with(scope))
            {
                if !names.is_disjoint(&references.members)
                    || references
                        .named
                        .iter()
                        .any(|path| path.last().is_some_and(|name| names.contains(name)))
                {
                    references.named.insert(target.clone());
                }
            }
        }
    }
    let facade_callers: Vec<_> = facade_scan
        .callers
        .iter()
        .filter_map(|(caller, references)| {
            facade_ranks
                .iter()
                .filter(|(prefix, _)| caller.starts_with(prefix.as_slice()))
                .max_by_key(|(prefix, _)| prefix.len())
                .map(|(_, rank)| (*rank, references))
        })
        .collect();
    let mut listed: BTreeSet<Vec<String>> = rows.iter().map(|row| segments(&row.item)).collect();
    let hidden: BTreeSet<&Vec<String>> = scans.values().flat_map(|scan| &scan.hidden).collect();
    for (item, old_path) in original {
        if !hidden.contains(item)
            || !facade_scan
                .reexports
                .get(old_path)
                .is_some_and(|path| follow(&reexports, path) == *item)
            || !listed.insert(item.clone())
        {
            problems.push(format!("{}: pre-existing public item needs one hidden definition and its original facade export", item.join("::")));
        }
    }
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
        let definer_rank = definer.and_then(|name| ranks.get(name));
        let member = item
            .len()
            .checked_sub(2)
            .and_then(|index| item.get(index))
            .is_some_and(|owner| owner.starts_with(char::is_uppercase));
        if verdicts.contains(&item) {
            problems.push(format!(
                "{}: a widened constructor returns a verdict",
                row.item
            ));
        }
        let mut allowed = BTreeSet::from([row.caller.as_str()]);
        for caller in &row.also_called_by {
            if !allowed.insert(caller.as_str())
                || !packages.contains_key(caller)
                || definer == Some(caller)
            {
                problems.push(format!("{}: invalid additional caller {caller}", row.item));
            }
        }
        for (name, scan) in scans
            .iter()
            .map(|(n, s)| (n.as_str(), s))
            .chain(std::iter::once((facade, &facade_scan)))
        {
            if definer.is_some_and(|owner| owner == name)
                || allowed.contains(name)
                || (name == facade && exported)
            {
                continue;
            }
            let owner = &item[..item.len().saturating_sub(1)];
            let names_owner = member
                && (scan.inferred.contains(owner)
                    || scan
                        .imported
                        .iter()
                        .any(|path| follow(&reexports, path) == owner)
                    || scan
                        .callers
                        .values()
                        .any(|references| references.calls(owner, false)));
            if scan
                .imported
                .iter()
                .any(|path| follow(&reexports, path) == item)
                || scan
                    .callers
                    .values()
                    .any(|references| references.calls(&item, names_owner))
            {
                problems.push(format!("{}: unlisted caller {name}", row.item));
            }
        }
        let called = if row.caller == facade {
            facade_callers.iter().any(|(caller_rank, references)| {
                definer_rank.is_some_and(|definer| caller_rank > definer)
                    && references.calls(&item, member)
            })
        } else {
            let higher = definer_rank
                .zip(ranks.get(&row.caller))
                .is_some_and(|(definer, caller)| caller > definer);
            higher
                && scans.get(&row.caller).is_some_and(|scan| {
                    scan.imported
                        .iter()
                        .any(|path| follow(&reexports, path) == item)
                        || scan
                            .callers
                            .values()
                            .any(|references| references.calls(&item, member))
                })
        };
        if !called {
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

/// Reuse the package reader and alias/re-export resolver for the closed
/// test-support contract, without changing normal widening semantics.
#[implements("FR-059-AC-25")]
pub(crate) fn test_support_context(
    root: &Path,
    facade: &str,
    item: &str,
) -> Result<(BTreeMap<String, PathBuf>, Vec<String>), String> {
    let packages = packages(root)?.members;
    let mut scans = Vec::new();
    let mut reexports = BTreeMap::new();
    for (name, package) in &packages {
        // Only the facade has approved callers. Its registered test tree
        // is checked separately. All other roots include gated code here.
        let scan = scan_sources(&name.replace('-', "_"), &package.root, name != facade)?;
        reexports.extend(scan.aliases.clone());
        reexports.extend(scan.reexports.clone());
        scans.push((name, scan));
    }
    let target = segments(item);
    let mut problems = Vec::new();
    for (name, scan) in scans {
        if name == facade
            && scan
                .reexports
                .values()
                .chain(&scan.globs)
                .any(|path| target.starts_with(&follow(&reexports, path)))
        {
            problems.push(format!("{item}: facade re-exports test support"));
        }
        if scan.callers.values().any(|references| {
            references
                .named
                .iter()
                .any(|path| follow(&reexports, path).starts_with(&target))
        }) {
            problems.push(format!("{item}: production caller in {name}"));
        }
    }
    Ok((
        packages
            .into_iter()
            .map(|(name, package)| (name, package.root))
            .collect(),
        problems,
    ))
}

/// Resolve facade exports for the separate test-support contract, including
/// gated exports. Normal widening keeps its existing test exclusions.
#[implements("FR-059-AC-25")]
pub(crate) fn test_support_facade(
    facade: &str,
    item: &str,
    uses: &[(Vec<String>, syn::ItemUse)],
    functions: &[(Vec<String>, &syn::ItemFn)],
) -> (bool, BTreeSet<Vec<String>>) {
    let krate = facade.replace('-', "_");
    let mut scan = Scan::default();
    for (module, item) in uses {
        let mut absolute = vec![krate.clone()];
        absolute.extend(module.iter().cloned());
        let mut item = item.clone();
        // This separate contract forbids facade exports even behind cfg.
        item.attrs.clear();
        Collector {
            externs: &BTreeMap::new(),
            include_gated: true,
            krate: &krate,
            module: absolute,
            caller: module.clone(),
            owner: None,
            bindings: Bindings::default(),
            scan: &mut scan,
        }
        .visit_item_use(&item);
    }
    for (module, function) in functions {
        let mut bindings = Bindings::default();
        for (_, item) in uses.iter().filter(|(scope, _)| scope == module) {
            bindings.visit_item_use(item);
        }
        bindings.visit_item_fn(function);
        let mut absolute = vec![krate.clone()];
        absolute.extend(module.iter().cloned());
        let mut caller = module.clone();
        caller.push(function.sig.ident.to_string());
        Collector {
            externs: &BTreeMap::new(),
            include_gated: true,
            krate: &krate,
            module: absolute,
            caller,
            owner: None,
            bindings,
            scan: &mut scan,
        }
        .visit_block(&function.block);
    }
    let mut reexports = scan.aliases.clone();
    reexports.extend(scan.reexports.clone());
    let target = segments(item);
    let exported = scan
        .reexports
        .values()
        .chain(&scan.globs)
        .any(|path| target.starts_with(&follow(&reexports, path)));
    let callers = scan
        .callers
        .iter()
        .filter(|(_, references)| {
            references
                .named
                .iter()
                .any(|path| follow(&reexports, path).starts_with(&target))
        })
        .map(|(caller, _)| caller.clone())
        .collect();
    (exported, callers)
}

/// The canonical workspace package reader for the closed scenario inventory.
pub(crate) fn test_support_package_roots(root: &Path) -> Result<BTreeMap<String, PathBuf>, String> {
    Ok(packages(root)?
        .members
        .into_iter()
        .map(|(name, package)| (name, package.root))
        .collect())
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
    manifest: String,
    dependencies: Vec<boundary::DependencyEdge>,
    features: BTreeMap<String, Vec<String>>,
}

struct WorkspacePackages {
    members: BTreeMap<String, Package>,
    separate_build_features: bool,
}

fn manifest(path: &Path) -> Result<toml::Value, String> {
    let text =
        fs::read_to_string(path).map_err(|error| format!("io: {error} ({})", path.display()))?;
    text.parse()
        .map_err(|error| format!("cannot parse {}: {error}", path.display()))
}

#[implements("FR-059-AC-25")]
fn packages(root: &Path) -> Result<WorkspacePackages, String> {
    let workspace = manifest(&root.join("Cargo.toml"))?;
    let separate_build_features = boundary::separate_build_features(&workspace)?;
    let shared = workspace
        .get("workspace")
        .and_then(|workspace| workspace.get("dependencies"));
    let mut members = crate::size_ratchet::workspace_members(root)?;
    members.push(root.to_path_buf());
    members.sort();
    members.dedup();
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
        let path = member.join("Cargo.toml");
        let relative = path.strip_prefix(root).unwrap_or(&path);
        let dependencies = boundary::declared_dependencies(&value, shared, relative)?;
        let features = boundary::declared_features(&value, relative)?;
        if packages
            .insert(
                name.to_owned(),
                Package {
                    root: member,
                    manifest: relative.display().to_string(),
                    dependencies,
                    features,
                },
            )
            .is_some()
        {
            return Err(format!(
                "{}: duplicate workspace package {name}",
                relative.display()
            ));
        }
    }
    Ok(WorkspacePackages {
        members: packages,
        separate_build_features,
    })
}

fn sources(source_root: &Path, include_gated: bool) -> Result<Vec<Source>, String> {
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
        if !include_gated
            && module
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

#[implements("FR-059-AC-25")]
fn scan_sources(krate: &str, root: &Path, include_gated: bool) -> Result<Scan, String> {
    scan_with_dependencies(krate, root, include_gated, &BTreeMap::new())
}

#[implements("FR-059-AC-25")]
fn scan_with_dependencies(
    krate: &str,
    root: &Path,
    include_gated: bool,
    externs: &BTreeMap<String, String>,
) -> Result<Scan, String> {
    let mut scan = Scan::default();
    for source in sources(&root.join("src"), include_gated)? {
        let mut module = vec![krate.to_owned()];
        module.extend(source.module.iter().cloned());
        let mut bindings = Bindings::default();
        bindings.visit_file(&source.file);
        Collector {
            externs,
            include_gated,
            krate,
            module,
            caller: source.module.clone(),
            owner: None,
            bindings,
            scan: &mut scan,
        }
        .visit_file(&source.file);
    }
    Ok(scan)
}

/// Every name a `use` in one file binds, to the path as written.
#[derive(Default)]
struct Bindings {
    imports: BTreeMap<String, Vec<String>>,
    globs: Vec<Vec<String>>,
}

impl<'ast> Visit<'ast> for Bindings {
    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        for (name, path) in leaves(&item.tree) {
            if let Some(name) = name {
                self.imports.insert(name, path);
            } else {
                self.globs.push(path);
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
    externs: &'a BTreeMap<String, String>,
    include_gated: bool,
    krate: &'a str,
    module: Vec<String>,
    caller: Vec<String>,
    owner: Option<String>,
    bindings: Bindings,
    scan: &'a mut Scan,
}

impl Collector<'_> {
    fn references(&mut self) -> &mut References {
        self.scan.callers.entry(self.caller.clone()).or_default()
    }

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
            _ => vec![self.externs.get(first).unwrap_or(first).clone()],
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
        #[implements("FR-059-AC-25")]
        fn $visit(&mut self, item: &'ast $item) {
            if !self.include_gated && walk::test_only(&item.attrs) {
                return;
            }
            self.declare(&item.vis, &item.attrs, &item.$($ident).+);
            self.caller.push(item.$($ident).+.to_string());
            syn::visit::$visit(self, item);
            self.caller.pop();
        }
    )*};
}

// These item kinds already contribute references, but not widened
// declarations. Preserve that distinction while recording caller ownership.
macro_rules! scoped {
    ($($visit:ident: $item:ty, $name:ident . $($ident:ident).+;)*) => {$(
        #[implements("FR-059-AC-25")]
        fn $visit(&mut self, item: &'ast $item) {
            if !self.include_gated && walk::test_only(&item.attrs) {
                return;
            }
            self.caller.push(item.$($ident).+.to_string());
            syn::visit::$visit(self, item);
            self.caller.pop();
        }
    )*};
}

impl<'ast> Visit<'ast> for Collector<'_> {
    #[implements("FR-059-AC-25")]
    fn visit_signature(&mut self, signature: &'ast syn::Signature) {
        let mut path = self.module.clone();
        path.extend(self.owner.clone());
        path.push(signature.ident.to_string());
        self.record_result(path, &signature.output);
        syn::visit::visit_signature(self, signature);
    }
    declared! {
        visit_item_fn: syn::ItemFn, item.sig.ident;
        visit_item_enum: syn::ItemEnum, item.ident;
        visit_item_const: syn::ItemConst, item.ident;
        visit_item_static: syn::ItemStatic, item.ident;
        visit_impl_item_fn: syn::ImplItemFn, item.sig.ident;
        visit_impl_item_const: syn::ImplItemConst, item.ident;
    }

    #[implements("FR-059-AC-25")]
    fn visit_item_type(&mut self, item: &'ast syn::ItemType) {
        if !self.include_gated && walk::test_only(&item.attrs) {
            return;
        }
        self.declare(&item.vis, &item.attrs, &item.ident);
        self.record_alias(item);
        self.caller.push(item.ident.to_string());
        syn::visit::visit_item_type(self, item);
        self.caller.pop();
    }

    #[implements("FR-059-AC-25")]
    fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
        if !self.include_gated && walk::test_only(&item.attrs) {
            return;
        }
        self.declare(&item.vis, &item.attrs, &item.ident);
        let mut path = self.module.clone();
        path.push(item.ident.to_string());
        let names = item
            .items
            .iter()
            .filter_map(|member| match member {
                syn::TraitItem::Fn(function)
                    if self.include_gated || !walk::test_only(&function.attrs) =>
                {
                    self.record_result(path.clone(), &function.sig.output);
                    Some(function.sig.ident.to_string())
                }
                syn::TraitItem::Const(constant)
                    if self.include_gated || !walk::test_only(&constant.attrs) =>
                {
                    Some(constant.ident.to_string())
                }
                _ => None,
            })
            .collect();
        self.scan.traits.insert(path, names);
        self.caller.push(item.ident.to_string());
        syn::visit::visit_item_trait(self, item);
        self.caller.pop();
    }

    #[implements("FR-059-AC-25")]
    fn visit_item_struct(&mut self, item: &'ast syn::ItemStruct) {
        if !self.include_gated && walk::test_only(&item.attrs) {
            return;
        }
        self.declare(&item.vis, &item.attrs, &item.ident);
        self.caller.push(item.ident.to_string());
        let previous = self.owner.replace(item.ident.to_string());
        for field in &item.fields {
            if let Some(name) = &field.ident {
                if self.include_gated || !walk::test_only(&field.attrs) {
                    self.declare(&field.vis, &field.attrs, name);
                }
            }
        }
        self.owner = previous;
        syn::visit::visit_item_struct(self, item);
        self.caller.pop();
    }

    #[implements("FR-059-AC-25")]
    fn visit_field_value(&mut self, field: &'ast syn::FieldValue) {
        if let syn::Member::Named(name) = &field.member {
            self.references().members.insert(name.to_string());
        }
        syn::visit::visit_field_value(self, field);
    }

    #[implements("FR-059-AC-25")]
    fn visit_field_pat(&mut self, field: &'ast syn::FieldPat) {
        if let syn::Member::Named(name) = &field.member {
            self.references().members.insert(name.to_string());
        }
        syn::visit::visit_field_pat(self, field);
    }

    scoped! {
        visit_item_union: syn::ItemUnion, item.ident;
        visit_impl_item_type: syn::ImplItemType, item.ident;
        visit_trait_item_fn: syn::TraitItemFn, item.sig.ident;
        visit_trait_item_const: syn::TraitItemConst, item.ident;
        visit_trait_item_type: syn::TraitItemType, item.ident;
    }

    #[implements("FR-059-AC-25")]
    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        if !self.include_gated && walk::test_only(&item.attrs) {
            return;
        }
        self.declare(&item.vis, &item.attrs, &item.ident);
        self.module.push(item.ident.to_string());
        self.caller.push(item.ident.to_string());
        syn::visit::visit_item_mod(self, item);
        self.caller.pop();
        self.module.pop();
    }

    #[implements("FR-059-AC-25")]
    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        if !self.include_gated && walk::test_only(&item.attrs) {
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
        if let Some(owner) = &self.owner {
            self.caller.push(owner.clone());
        }
        syn::visit::visit_item_impl(self, item);
        if self.owner.is_some() {
            self.caller.pop();
        }
        self.owner = previous;
    }

    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        if !self.include_gated && walk::test_only(&item.attrs) {
            return;
        }
        let public = matches!(item.vis, syn::Visibility::Public(_));
        for (name, written) in leaves(&item.tree) {
            // A bare `child::Item` path in a `use` names a child module.
            let child = written.first().is_some_and(|first| {
                !matches!(first.as_str(), "crate" | "self" | "super")
                    && !self.externs.contains_key(first)
                    && !first.starts_with(self.krate.split('_').next().unwrap_or(self.krate))
            });
            let target = if child {
                let mut target = self.module.clone();
                target.extend(written.iter().cloned());
                target
            } else {
                self.absolute(&written)
            };
            self.scan.imported.insert(target.clone());
            if name.as_deref() == Some("_") {
                self.scan
                    .extensions
                    .entry(self.caller.clone())
                    .or_default()
                    .insert(target);
                continue;
            }
            match name {
                Some(name) => {
                    let mut exported = self.module.clone();
                    exported.push(name);
                    if exported != target {
                        if public {
                            self.scan.reexports.insert(exported, target);
                        } else {
                            self.scan.aliases.insert(exported, target);
                        }
                    }
                }
                None if public => self.scan.globs.push(target),
                _ => {}
            }
        }
    }

    // Serde invokes the function named by a field's deserialize_with.
    #[implements("FR-059-AC-25")]
    fn visit_attribute(&mut self, attr: &'ast syn::Attribute) {
        if attr.path().is_ident("serde") {
            let args = attr.parse_args_with(
                syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
            );
            for arg in args.into_iter().flatten() {
                let syn::Meta::NameValue(pair) = arg else {
                    continue;
                };
                if !pair.path.is_ident("deserialize_with") {
                    continue;
                }
                let syn::Expr::Lit(expr) = pair.value else {
                    continue;
                };
                if let syn::Lit::Str(text) = expr.lit {
                    if let Ok(path) = text.parse::<syn::Path>() {
                        self.visit_path(&path);
                    }
                }
            }
        }
        syn::visit::visit_attribute(self, attr);
    }

    fn visit_path(&mut self, path: &'ast syn::Path) {
        let mut written: Vec<String> = path
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect();
        if let Some(bound) = written
            .first()
            .and_then(|first| self.bindings.imports.get(first))
        {
            written.splice(..1, bound.iter().cloned());
        } else if let Some(first) = written.first() {
            if !matches!(first.as_str(), "self" | "crate" | "super" | "Self") {
                for glob in &self.bindings.globs {
                    let mut qualified = self.absolute(glob);
                    qualified.extend(written.iter().cloned());
                    self.scan
                        .callers
                        .entry(self.caller.clone())
                        .or_default()
                        .named
                        .insert(qualified);
                }
            }
        }
        let named = self.absolute(&written);
        self.references().named.insert(named);
        syn::visit::visit_path(self, path);
    }

    fn visit_expr_method_call(&mut self, call: &'ast syn::ExprMethodCall) {
        self.references().members.insert(call.method.to_string());
        syn::visit::visit_expr_method_call(self, call);
    }

    fn visit_expr_field(&mut self, field: &'ast syn::ExprField) {
        if let syn::Member::Named(name) = &field.member {
            self.references().members.insert(name.to_string());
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

    pub(super) fn write(root: &Path, relative: &str, contents: &str) {
        let path = root.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    pub(super) fn member(root: &Path, name: &str, dependencies: &str, lib: &str) {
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
                also_called_by: Vec::new(),
            })
            .collect();
        check(dir.path(), "app", &ranks, &BTreeMap::new(), &rows).unwrap()
    }

    const ROW: (&str, &str) = ("app_base::hex_bytes", "app-engine");

    #[test]
    #[trace("FR-059-AC-25")]
    fn widened_caller_list_excludes_other_direct_consumers() {
        let dir = fixture("", BASE, ENGINE, "app-base = {}\n");
        write(
            dir.path(),
            "tool/src/lib.rs",
            "use app_base::hex_bytes as build; fn run() { build(); }",
        );
        let found = problems(&dir, &[ROW]);
        assert!(
            found.iter().any(|line| line.contains("app_base::hex_bytes")
                && line.contains("unlisted caller tool")),
            "{found:?}"
        );
    }

    #[test]
    #[trace("FR-059-AC-25", "FR-289-AC-3")]
    fn widened_verdict_constructor_is_forbidden_even_with_a_named_caller() {
        let base = "pub struct TerminalRecord; #[doc(hidden)] pub fn mint() -> Option<TerminalRecord> { Some(TerminalRecord) }";
        let dir = fixture("", base, "fn read() { app_base::mint(); }", "");
        let found = problems(&dir, &[("app_base::mint", "app-engine")]);
        assert!(
            found
                .iter()
                .any(|line| line.contains("app_base::mint") && line.contains("verdict")),
            "{found:?}"
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn caller_imports_resolve_dependency_renames_in_the_declaring_package() {
        let dir = fixture("", BASE, ENGINE, "local = { package = \"app-base\" }\n");
        write(
            dir.path(),
            "tool/src/lib.rs",
            "pub use local::hex_bytes as other;",
        );
        let found = problems(&dir, &[ROW]);
        assert!(
            found
                .iter()
                .any(|line| line.contains("unlisted caller tool")),
            "{found:?}"
        );
    }

    #[test]
    #[trace("FR-059-AC-25", "FR-289-AC-3")]
    fn a_local_import_cannot_rename_a_verdict_out_of_the_guard() {
        let base = "use crate::TerminalRecord as R; pub struct TerminalRecord; #[doc(hidden)] pub fn mint() -> Box<R> { todo!() }";
        let dir = fixture("", base, "fn run() { app_base::mint(); }", "");
        let found = problems(&dir, &[("app_base::mint", "app-engine")]);
        assert!(
            found.iter().any(|line| line.contains("returns a verdict")),
            "{found:?}"
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn a_glob_does_not_let_an_unlisted_package_call_a_widened_item() {
        let dir = fixture("", BASE, ENGINE, "app-base = {}\n");
        write(
            dir.path(),
            "tool/src/lib.rs",
            "use app_base::*; fn run() { hex_bytes(); }",
        );
        let found = problems(&dir, &[ROW]);
        assert!(
            found
                .iter()
                .any(|line| line.contains("unlisted caller tool")),
            "{found:?}"
        );
    }

    #[test]
    #[trace("FR-059-AC-25", "FR-289-AC-3")]
    fn a_type_alias_does_not_hide_a_widened_verdict_constructor() {
        let base = "pub struct TerminalRecord; type Stored = Box<TerminalRecord>; #[doc(hidden)] pub fn mint() -> Stored { todo!() }";
        let dir = fixture("", base, "fn run() { app_base::mint(); }", "");
        let found = problems(&dir, &[("app_base::mint", "app-engine")]);
        assert!(
            found.iter().any(|line| line.contains("returns a verdict")),
            "{found:?}"
        );
    }

    #[test]
    #[trace("FR-059-AC-25", "FR-289-AC-3")]
    fn a_sibling_module_alias_cannot_hide_an_owned_verdict() {
        let base = "pub struct TerminalRecord; mod types; #[doc(hidden)] pub fn mint() -> types::Stored { todo!() }";
        let dir = fixture("", base, "fn read() { app_base::mint(); }", "");
        write(
            dir.path(),
            "app-base/src/types.rs",
            "pub type Stored = Box<crate::TerminalRecord>;",
        );
        let found = problems(&dir, &[("app_base::mint", "app-engine")]);
        assert_eq!(
            found,
            ["app_base::mint: a widened constructor returns a verdict"]
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn a_glob_imported_sibling_alias_cannot_hide_an_owned_verdict() {
        let base = "pub struct TerminalRecord; mod types; use types::*;
                    #[doc(hidden)] pub fn mint() -> Stored { todo!() }";
        let dir = fixture("", base, "fn read() { app_base::mint(); }", "");
        write(
            dir.path(),
            "app-base/src/types.rs",
            "pub type Stored = Box<crate::TerminalRecord>;",
        );
        let found = problems(&dir, &[("app_base::mint", "app-engine")]);
        assert_eq!(
            found,
            ["app_base::mint: a widened constructor returns a verdict"]
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn an_inferred_receiver_cannot_hide_an_unlisted_caller() {
        let base = "pub struct Widget; impl Widget { #[doc(hidden)] pub fn widened(&self) {} }
                    pub fn make() -> Widget { Widget }";
        let dir = fixture(
            "",
            base,
            "fn allowed() { app_base::Widget.widened(); }",
            "app-base = {}\n",
        );
        let row = ("app_base::Widget::widened", "app-engine");
        // The unrelated outside-dependency rule reports tool -> app-base in
        // both cases. Only the unlisted call should change the diagnostics.
        let mut expected = check_outside_dependencies(dir.path(), "app").unwrap();
        assert_eq!(problems(&dir, &[row]), expected);
        write(
            dir.path(),
            "tool/src/lib.rs",
            "fn call() { app_base::make().widened(); }",
        );
        expected.push("app_base::Widget::widened: unlisted caller tool".to_owned());
        assert_eq!(problems(&dir, &[row]), expected);
    }

    fn facade_problems(
        dir: &tempfile::TempDir,
        base_item: &str,
        prefixes: &[(&str, u8)],
    ) -> Vec<String> {
        let ranks = BTreeMap::from([("app-base".to_owned(), 0), ("app-engine".to_owned(), 3)]);
        let facade_ranks = prefixes
            .iter()
            .map(|(path, rank)| (segments(path), *rank))
            .collect();
        let row = WidenedRow {
            item: base_item.to_owned(),
            caller: "app".to_owned(),
            also_called_by: Vec::new(),
        };
        check(dir.path(), "app", &ranks, &facade_ranks, &[row]).unwrap()
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn a_higher_facade_item_calls_a_widened_item_through_a_renamed_import() {
        let dir = fixture("mod high;", BASE, "", "");
        write(
            dir.path(),
            "app/src/high.rs",
            "mod nested { use app_base::hex_bytes as encode; fn read() { encode(); } }",
        );
        assert_eq!(
            facade_problems(&dir, "app_base::hex_bytes", &[("high", 3)]),
            Vec::<String>::new()
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn a_base_facade_module_or_item_cannot_justify_a_widening() {
        for (facade, prefixes) in [
            (
                "mod low { fn read() { app_base::hex_bytes(); } }",
                vec![("low", 0)],
            ),
            (
                "mod high { use app_base::hex_bytes; fn read() { hex_bytes(); } }",
                vec![("high", 3), ("high::read", 0)],
            ),
            (
                "mod high { mod nested { fn read() { app_base::hex_bytes(); } } }",
                vec![("high", 3), ("high::nested", 0)],
            ),
            (
                "mod high { struct Low; impl Low { fn read() { app_base::hex_bytes(); } } }",
                vec![("high", 3), ("high::Low", 0)],
            ),
            (
                "fn unclassified() { app_base::hex_bytes(); }",
                vec![("high", 3)],
            ),
            (
                "mod high { trait Low { fn read() { app_base::hex_bytes(); } } }",
                vec![("high", 3), ("high::Low::read", 0)],
            ),
        ] {
            let dir = fixture(facade, BASE, "", "");
            assert_eq!(
                facade_problems(&dir, "app_base::hex_bytes", &prefixes),
                ["app_base::hex_bytes: no caller in the higher crate app; remove the widening"],
                "{facade}"
            );
        }
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn a_facade_import_or_test_only_call_does_not_justify_a_widening() {
        for facade in [
            "mod high { use app_base::hex_bytes; }",
            "mod high { #[cfg(test)] fn read() { app_base::hex_bytes(); } }",
            "mod high {}",
        ] {
            let dir = fixture(facade, BASE, "", "");
            assert_eq!(
                facade_problems(&dir, "app_base::hex_bytes", &[("high", 3)]),
                ["app_base::hex_bytes: no caller in the higher crate app; remove the widening"],
                "{facade}"
            );
        }
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn a_facade_member_occurrence_uses_its_own_item_rank_and_bare_name() {
        let base = "pub struct Wire; impl Wire { #[doc(hidden)] pub fn seconds(&self) {} }";
        let facade = "mod high { struct Other; impl Other { fn seconds(&self) {} } fn read(other: &Other) { other.seconds(); } }";
        let dir = fixture(facade, base, "", "");
        assert_eq!(
            facade_problems(&dir, "app_base::Wire::seconds", &[("high", 3)]),
            Vec::<String>::new()
        );
        assert_eq!(
            facade_problems(
                &dir,
                "app_base::Wire::seconds",
                &[("high", 3), ("high::read", 0)]
            ),
            ["app_base::Wire::seconds: no caller in the higher crate app; remove the widening"]
        );
        write(
            dir.path(),
            "app/src/lib.rs",
            "mod high { struct Other { seconds: u8 } fn read(other: &Other) { let _ = other.seconds; } }",
        );
        assert_eq!(
            facade_problems(&dir, "app_base::Wire::seconds", &[("high", 3)]),
            Vec::<String>::new()
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn a_higher_facade_caller_does_not_permit_exports_or_outside_dependencies() {
        let facade =
            "pub use app_base::hex_bytes; mod high { fn read() { app_base::hex_bytes(); } }";
        let dir = fixture(facade, BASE, "", "");
        assert_eq!(
            facade_problems(&dir, "app_base::hex_bytes", &[("high", 3)]),
            ["app_base::hex_bytes: app re-exports a widened item"]
        );
        let dir = fixture(
            "mod high { fn read() { app_base::hex_bytes(); } }",
            BASE,
            "",
            "app-base = {}",
        );
        assert_eq!(
            facade_problems(&dir, "app_base::hex_bytes", &[("high", 3)]),
            ["tool depends on the split crate app-base; only app and its split crates may (normal at tool/Cargo.toml [dependencies].app-base)"]
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn a_facade_hidden_item_is_not_a_split_crate_definition() {
        let dir = fixture(
            "#[doc(hidden)] pub fn hex_bytes() {} mod high { fn read() { crate::hex_bytes(); } }",
            "",
            "",
            "",
        );
        assert_eq!(
            facade_problems(&dir, "app::hex_bytes", &[("high", 3)]),
            ["app::hex_bytes: a `widened` row names no `#[doc(hidden)] pub` item of a split crate"]
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn a_listed_widened_item_with_a_higher_caller_passes() {
        let dir = fixture("pub use app_base::Other;\n", BASE, ENGINE, "app = {}\n");
        assert_eq!(problems(&dir, &[ROW]), Vec::<String>::new());
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn a_physical_split_caller_keeps_import_and_bare_member_matching() {
        let dir = fixture("", BASE, "use app_base::hex_bytes;", "");
        assert_eq!(problems(&dir, &[ROW]), Vec::<String>::new());
        let base = "pub struct Wire; impl Wire { #[doc(hidden)] pub fn seconds(&self) {} }";
        let engine = "struct Other; impl Other { fn seconds(&self) {} } fn read(other: &Other) { other.seconds(); }";
        let dir = fixture("", base, engine, "");
        assert_eq!(
            problems(&dir, &[("app_base::Wire::seconds", "app-engine")]),
            Vec::<String>::new()
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn an_outside_package_may_not_depend_on_a_split_crate() {
        let dir = fixture("", BASE, ENGINE, "renamed = { package = \"app-base\" }\n");
        let found = problems(&dir, &[ROW]);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found[0].starts_with("tool depends on the split crate app-base"));
    }

    #[test]
    #[trace("FR-059-AC-25")]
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
    #[trace("FR-059-AC-25")]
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
    #[trace("FR-059-AC-25")]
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
    #[test]
    #[trace("FR-059-AC-25")]
    fn only_calls_to_imported_extension_members_and_serde_readers_count() {
        let base = "#[doc(hidden)] pub trait WireExt { fn decode(&self); }\n#[doc(hidden)] pub fn read() {}";
        let verify = |dir: &tempfile::TempDir| {
            let ranks = BTreeMap::from([("app-base".to_owned(), 0)]);
            let prefixes = BTreeMap::from([(segments("high"), 1)]);
            let rows = ["app_base::WireExt", "app_base::read"].map(|name| WidenedRow {
                item: name.to_owned(),
                caller: "app".to_owned(),
                also_called_by: Vec::new(),
            });
            check(dir.path(), "app", &ranks, &prefixes, &rows).unwrap()
        };
        let unused = fixture(
            "mod high { use app_base::{WireExt as _, read}; }",
            base,
            "",
            "",
        );
        assert_eq!(verify(&unused).len(), 2);
        let used = fixture(
            r#"mod high {
                use app_base::{WireExt as _, read};
                struct Record { #[serde(deserialize_with = "read")] data: u8 }
                fn check(w: Record) { w.decode(); }
            }"#,
            base,
            "",
            "",
        );
        assert_eq!(verify(&used), Vec::<String>::new());
    }
}
