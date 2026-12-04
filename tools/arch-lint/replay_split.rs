// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4182: the module-cycle report and ratchet for the `fsl-replay` split.
//!
//! `arch-lint replay-split --fsl <path>` reads `spec/architecture/replay-split.toml`,
//! which assigns every module path of `fsl-replay/src` to a planned crate with
//! a rank. A reference from shipped code in one planned crate to another is a
//! violation when the target has a higher rank (upward) or the same rank in a
//! different crate (sideways). The report also gives the size of the largest
//! strongly connected component of top-level modules. The data file's
//! `[ratchet]` holds the counts reached so far: a count above it fails, so the
//! cycle cuts only ever lower it.
//!
//! A reference is a `crate::`, `self::` or `super::` path (resolved against the
//! file's own module path) in a `use` tree or an expression, type or pattern
//! path, outside `#[cfg(test)]` items and outside test-only files. Paths that
//! start with a root re-export name are resolved through `lib.rs`'s `pub use`
//! list. Paths inside macro bodies are not read.
//!
//! `--print-surface` lists the root names and public modules of `lib.rs`;
//! the committed snapshot `spec/architecture/replay-root-surface.txt` must equal
//! it, so a cut that changes the facade surface fails.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

use arch_lint::{
    error::{Code, Error, Result},
    walk,
};
use serde::Deserialize;
use syn::visit::Visit;

use crate::api_surface::cfg_test_lines;

const SRC: &str = "fsl-replay/src";
const DATA: &str = "spec/architecture/replay-split.toml";
const SURFACE: &str = "spec/architecture/replay-root-surface.txt";
const CONSUMERS: &str = "spec/architecture/replay-path-consumers.txt";
const ITEMS: &str = "spec/architecture/replay-split-items.toml";

#[derive(Debug, Deserialize)]
struct Policy {
    ratchet: Ratchet,
    crates: Vec<PlannedCrate>,
}

#[derive(Debug, Deserialize)]
struct Ratchet {
    upward: usize,
    sideways: usize,
    scc_modules: usize,
    /// Distinct crossing items (not file pairs) reached so far; checked when set.
    #[serde(default)]
    items_upward: Option<usize>,
    #[serde(default)]
    items_sideways: Option<usize>,
}

#[derive(Debug, Deserialize)]
struct PlannedCrate {
    name: String,
    rank: u8,
    paths: Vec<String>,
}

/// The committed classification of every crossing item.
#[derive(Debug, Deserialize)]
struct Table {
    item: Vec<Classified>,
}

#[derive(Debug, Deserialize)]
struct Classified {
    item: String,
    class: String,
    #[serde(default)]
    held_by: Vec<String>,
    #[serde(default)]
    #[allow(dead_code)] // read by people and reviewers; not by the check
    note: String,
}

const CLASSES: [&str; 4] = ["move-down", "remap-up", "invert", "wait-4737"];

/// One module-path prefix and the planned crate that owns it.
struct Owner {
    prefix: Vec<String>,
    krate: usize,
}

struct Map<'p> {
    crates: &'p [PlannedCrate],
    owners: Vec<Owner>,
}

impl<'p> Map<'p> {
    fn new(policy: &'p Policy) -> Self {
        let mut owners = Vec::new();
        for (index, krate) in policy.crates.iter().enumerate() {
            for path in &krate.paths {
                owners.push(Owner {
                    prefix: path.split("::").map(str::to_owned).collect(),
                    krate: index,
                });
            }
        }
        Self {
            crates: &policy.crates,
            owners,
        }
    }

    /// The longest owned prefix of `path`: its text and its crate.
    fn owner(&self, path: &[String]) -> Option<(String, usize)> {
        self.owners
            .iter()
            .filter(|owner| path.starts_with(&owner.prefix))
            .max_by_key(|owner| owner.prefix.len())
            .map(|owner| (owner.prefix.join("::"), owner.krate))
    }
}

/// A reference found in a file: the absolute module path and its first line.
struct Reference {
    path: Vec<String>,
    line: usize,
}

struct Collector<'a> {
    module: &'a [String],
    found: Vec<Reference>,
}

impl Collector<'_> {
    /// Resolve `segments` (as written) to an absolute path from the crate
    /// root, or `None` when they do not start with `crate`, `self` or `super`
    /// or with a name the caller resolves itself.
    fn resolve(&self, segments: &[String]) -> Option<Vec<String>> {
        let first = segments.first()?;
        let (mut base, rest): (Vec<String>, &[String]) = match first.as_str() {
            "crate" => (Vec::new(), &segments[1..]),
            "self" => (self.module.to_vec(), &segments[1..]),
            "super" => (self.module.to_vec(), segments),
            _ => return None,
        };
        let mut index = 0;
        while rest.get(index).is_some_and(|segment| segment == "super") {
            base.pop()?;
            index += 1;
        }
        base.extend(rest[index..].iter().cloned());
        Some(base)
    }

    fn add(&mut self, segments: &[String], line: usize) {
        if let Some(path) = self.resolve(segments) {
            self.found.push(Reference { path, line });
        }
    }
}

impl<'ast> Visit<'ast> for Collector<'_> {
    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        for leaf in walk::use_leaves(&item.tree) {
            let mut segments: Vec<String> =
                leaf.prefix.iter().map(|ident| ident.to_string()).collect();
            let line = match &leaf.kind {
                walk::UseLeafKind::Name(name) => {
                    if name.ident != "self" {
                        segments.push(name.ident.to_string());
                    }
                    name.ident.span().start().line
                }
                walk::UseLeafKind::Rename(rename) => {
                    segments.push(rename.ident.to_string());
                    rename.ident.span().start().line
                }
                walk::UseLeafKind::Glob(glob) => glob.star_token.spans[0].start().line,
            };
            self.add(&segments, line);
        }
    }

    fn visit_path(&mut self, path: &'ast syn::Path) {
        let segments: Vec<String> = path
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect();
        let line = path
            .segments
            .first()
            .map_or(0, |segment| segment.ident.span().start().line);
        self.add(&segments, line);
        syn::visit::visit_path(self, path);
    }
}

fn is_test_file(relative: &Path) -> bool {
    let stem = relative
        .file_stem()
        .and_then(|stem| stem.to_str())
        .unwrap_or_default();
    relative
        .components()
        .any(|component| component.as_os_str() == "tests")
        || stem == "tests"
        || stem.ends_with("_tests")
        || stem.contains("fixture")
        || matches!(stem, "heavy_test" | "test_clock_reference" | "golden")
}

/// The module path of a file under `src`: `a/b.rs` and `a/b/mod.rs` are
/// `[a, b]`; `lib.rs` is the crate root.
fn module_of(relative: &Path) -> Vec<String> {
    let mut parts: Vec<String> = relative
        .iter()
        .map(|part| part.to_string_lossy().into_owned())
        .collect();
    if let Some(last) = parts.pop() {
        let stem = last.strip_suffix(".rs").unwrap_or(&last).to_owned();
        if stem != "mod" && stem != "lib" {
            parts.push(stem);
        }
    }
    parts
}

struct Source {
    relative: PathBuf,
    module: Vec<String>,
    lines: usize,
    text: String,
}

fn read_sources(src: &Path) -> Result<Vec<Source>> {
    let files = walk::rs_files(src, |path, kind| {
        kind == walk::Kind::Dir || walk::is_rs(path)
    })
    .map_err(|error| Error::io(&error.path, error.source))?;
    let mut sources = Vec::new();
    for file in files.into_iter().filter(|file| walk::is_rs(file)) {
        let relative = file.strip_prefix(src).unwrap_or(&file).to_path_buf();
        let text = fs::read_to_string(&file).map_err(|error| Error::io(&file, error))?;
        sources.push(Source {
            module: module_of(&relative),
            lines: text.lines().count(),
            relative,
            text,
        });
    }
    if sources.iter().all(|source| source.module.is_empty()) {
        return Err(Error::new(
            Code::Usage,
            format!("no modules under {}: the file set is empty", src.display()),
        ));
    }
    Ok(sources)
}

/// Root re-exports: the name a `pub use` in `lib.rs` binds, and the
/// absolute path it names.
fn root_exports(lib: &Source) -> Result<BTreeMap<String, Vec<String>>> {
    let parsed =
        syn::parse_file(&lib.text).map_err(|source| Error::source_parse(&lib.relative, source))?;
    let mut exports = BTreeMap::new();
    let collector = Collector {
        module: &[],
        found: Vec::new(),
    };
    for item in &parsed.items {
        let syn::Item::Use(item_use) = item else {
            continue;
        };
        for leaf in walk::use_leaves(&item_use.tree) {
            let mut segments: Vec<String> =
                leaf.prefix.iter().map(|ident| ident.to_string()).collect();
            let name = match &leaf.kind {
                walk::UseLeafKind::Name(name) => {
                    segments.push(name.ident.to_string());
                    name.ident.to_string()
                }
                walk::UseLeafKind::Rename(rename) => {
                    segments.push(rename.ident.to_string());
                    rename.rename.to_string()
                }
                walk::UseLeafKind::Glob(_) => continue,
            };
            let absolute = collector
                .resolve(&segments)
                .or_else(|| (!matches!(segments[0].as_str(), "crate")).then(|| segments.clone()));
            if let Some(absolute) = absolute {
                exports.insert(name, absolute);
            }
        }
    }
    Ok(exports)
}

/// The sorted root surface: `name` for each `pub use` leaf, `mod name` for
/// each `pub mod`, `glob path` for each glob.
pub(crate) fn surface(root: &Path) -> Result<Vec<String>> {
    let lib_path = root.join(SRC).join("lib.rs");
    let text = fs::read_to_string(&lib_path).map_err(|error| Error::io(&lib_path, error))?;
    let parsed = syn::parse_file(&text).map_err(|source| Error::source_parse(&lib_path, source))?;
    let mut lines = BTreeSet::new();
    for item in &parsed.items {
        match item {
            syn::Item::Use(item_use) if matches!(item_use.vis, syn::Visibility::Public(_)) => {
                for leaf in walk::use_leaves(&item_use.tree) {
                    let prefix: Vec<String> =
                        leaf.prefix.iter().map(|ident| ident.to_string()).collect();
                    match &leaf.kind {
                        walk::UseLeafKind::Name(name) => {
                            lines.insert(format!("use {}", name.ident));
                        }
                        walk::UseLeafKind::Rename(rename) => {
                            lines.insert(format!("use {}", rename.rename));
                        }
                        walk::UseLeafKind::Glob(_) => {
                            lines.insert(format!("glob {}", prefix.join("::")));
                        }
                    }
                }
            }
            syn::Item::Mod(module) if matches!(module.vis, syn::Visibility::Public(_)) => {
                lines.insert(format!("mod {}", module.ident));
            }
            _ => {}
        }
    }
    Ok(lines.into_iter().collect())
}

/// An item that crosses a crate boundary upward or sideways, with the files
/// that reference it.
#[derive(Debug, Clone)]
struct CrossItem {
    from: String,
    to: String,
    item: String,
    sideways: bool,
    files: BTreeSet<String>,
}

/// The item a path names: the path up to and including its first type-like
/// (upper-case) segment, with a trailing `self` dropped. Lower-case paths are
/// a module or function and stay whole.
fn item_of(path: &[String]) -> String {
    let mut kept: Vec<&str> = Vec::new();
    for segment in path {
        if segment == "self" && !kept.is_empty() {
            break;
        }
        kept.push(segment);
        if segment.chars().next().is_some_and(char::is_uppercase) {
            break;
        }
    }
    kept.join("::")
}

struct Counts {
    modules: usize,
    items: Vec<CrossItem>,
    scc_modules: usize,
    scc_lines: usize,
    total_lines: usize,
    cross: usize,
    upward: Vec<String>,
    sideways: Vec<String>,
}

fn analyse(root: &Path, policy: &Policy) -> Result<Counts> {
    let map = Map::new(policy);
    let sources = read_sources(&root.join(SRC))?;
    let lib = sources
        .iter()
        .find(|source| source.module.is_empty())
        .ok_or_else(|| Error::new(Code::Usage, format!("{SRC}/lib.rs is missing")))?;
    let exports = root_exports(lib)?;

    // Every module of the tree must be owned, so a new module cannot hide.
    let mut unmapped = BTreeSet::new();
    let mut top_lines: BTreeMap<String, usize> = BTreeMap::new();
    let mut total_lines = 0;
    for source in sources.iter().filter(|source| !source.module.is_empty()) {
        total_lines += source.lines;
        if let Some(top) = source.module.first() {
            *top_lines.entry(top.clone()).or_default() += source.lines;
        }
        if map.owner(&source.module).is_none() {
            unmapped.insert(source.module.join("::"));
        }
    }
    if !unmapped.is_empty() {
        return Err(Error::new(
            Code::Usage,
            format!(
                "{DATA} owns no crate for: {}",
                unmapped.into_iter().collect::<Vec<_>>().join(", ")
            ),
        ));
    }

    // Edges: (source file, owner prefix of the target) with the source and
    // target crate; module edges among top-level modules for the component.
    let mut pairs: BTreeMap<(String, String), (usize, usize, usize, String)> = BTreeMap::new();
    let mut module_edges: BTreeSet<(String, String)> = BTreeSet::new();
    let mut crossing: BTreeMap<(usize, usize, String), BTreeSet<String>> = BTreeMap::new();
    for source in sources.iter().filter(|source| !source.module.is_empty()) {
        if is_test_file(&source.relative) {
            continue;
        }
        let Some((_, from_crate)) = map.owner(&source.module) else {
            continue;
        };
        let parsed = syn::parse_file(&source.text)
            .map_err(|error| Error::source_parse(&source.relative, error))?;
        let excluded = cfg_test_lines(&parsed);
        let mut collector = Collector {
            module: &source.module,
            found: Vec::new(),
        };
        collector.visit_file(&parsed);
        for reference in collector.found {
            if excluded.contains(&reference.line) {
                continue;
            }
            let mut path = reference.path;
            if map.owner(&path).is_none() {
                match path.first().and_then(|name| exports.get(name)) {
                    Some(exported) if path.len() == 1 => path = exported.clone(),
                    Some(exported) => {
                        let mut resolved = exported.clone();
                        resolved.extend(path.iter().skip(1).cloned());
                        path = resolved;
                    }
                    None => continue,
                }
            }
            let Some((prefix, to_crate)) = map.owner(&path) else {
                continue;
            };
            let (Some(from_top), Some(to_top)) = (source.module.first(), path.first()) else {
                continue;
            };
            if from_top != to_top {
                module_edges.insert((from_top.clone(), to_top.clone()));
            }
            if from_crate != to_crate {
                crossing
                    .entry((from_crate, to_crate, item_of(&path)))
                    .or_default()
                    .insert(source.relative.display().to_string());
                pairs
                    .entry((source.relative.display().to_string(), prefix))
                    .or_insert((from_crate, to_crate, reference.line, path.join("::")));
            }
        }
    }

    let mut items = Vec::new();
    for ((from, to, item), files) in crossing {
        let (from_crate, to_crate) = (&map.crates[from], &map.crates[to]);
        if to_crate.rank >= from_crate.rank {
            items.push(CrossItem {
                from: from_crate.name.clone(),
                to: to_crate.name.clone(),
                item,
                sideways: to_crate.rank == from_crate.rank,
                files,
            });
        }
    }
    let mut upward = Vec::new();
    let mut sideways = Vec::new();
    for ((file, _), (from, to, line, item)) in &pairs {
        let (from_crate, to_crate) = (&map.crates[*from], &map.crates[*to]);
        let text = format!(
            "{file}:{line} ({}) -> {item} ({})",
            from_crate.name, to_crate.name
        );
        if to_crate.rank > from_crate.rank {
            upward.push(text);
        } else if to_crate.rank == from_crate.rank {
            sideways.push(text);
        }
    }

    // The largest strongly connected component of top-level modules.
    let nodes: Vec<String> = top_lines.keys().cloned().collect();
    let index: BTreeMap<&str, usize> = nodes
        .iter()
        .enumerate()
        .map(|(index, name)| (name.as_str(), index))
        .collect();
    let size = nodes.len();
    let mut reach = vec![vec![false; size]; size];
    for (index_a, row) in reach.iter_mut().enumerate() {
        row[index_a] = true;
    }
    for (from, to) in &module_edges {
        if let (Some(&a), Some(&b)) = (index.get(from.as_str()), index.get(to.as_str())) {
            reach[a][b] = true;
        }
    }
    for via in 0..size {
        for a in 0..size {
            if reach[a][via] {
                for b in 0..size {
                    if reach[via][b] {
                        reach[a][b] = true;
                    }
                }
            }
        }
    }
    let component_of = |a: usize| -> Vec<usize> {
        (0..size)
            .filter(|&b| reach[a][b] && reach[b][a])
            .collect::<Vec<_>>()
    };
    let largest = (0..size)
        .map(component_of)
        .max_by_key(Vec::len)
        .unwrap_or_default();
    let scc_lines = largest
        .iter()
        .map(|&member| top_lines.get(&nodes[member]).copied().unwrap_or(0))
        .sum();
    Ok(Counts {
        modules: size,
        items,
        scc_modules: largest.len(),
        scc_lines,
        total_lines,
        cross: pairs.len(),
        upward,
        sideways,
    })
}

/// The entries of the path-consumer inventory that are missing or no longer
/// name `fsl-replay`; an empty inventory is itself a problem.
fn consumer_problems(root: &Path) -> Result<Vec<String>> {
    let path = root.join(CONSUMERS);
    let text = fs::read_to_string(&path).map_err(|error| Error::io(&path, error))?;
    let entries: Vec<&str> = text
        .lines()
        .filter(|line| !line.starts_with('#') && !line.trim().is_empty())
        .collect();
    if entries.is_empty() {
        return Ok(vec!["the inventory lists no file".to_owned()]);
    }
    let mut problems = Vec::new();
    for entry in entries {
        match fs::read_to_string(root.join(entry)) {
            Ok(body) if body.contains("fsl-replay") || body.contains("fsl_replay") => {}
            Ok(_) => problems.push(format!("{entry} no longer names fsl-replay")),
            Err(_) => problems.push(format!("{entry} is missing")),
        }
    }
    Ok(problems)
}

/// The item-level report: crossing items per boundary with their files, the
/// class counts, and the failures for an unclassified item, an unknown class
/// or an item count above its ratchet. A classified item that no longer
/// crosses is listed as resolved and is not a failure.
fn item_report(items: &[CrossItem], table: &Table, ratchet: &Ratchet, passed: &mut bool) -> String {
    let mut report = String::new();
    let classes: BTreeMap<&str, &Classified> = table
        .item
        .iter()
        .map(|entry| (entry.item.as_str(), entry))
        .collect();
    let upward = items.iter().filter(|item| !item.sideways).count();
    let sideways = items.len() - upward;
    report.push_str(&format!(
        "  crossing items: upward {upward}; sideways {sideways}; classified entries {}\n",
        table.item.len()
    ));
    for (label, found, limit) in [
        ("item upward", upward, ratchet.items_upward),
        ("item sideways", sideways, ratchet.items_sideways),
    ] {
        match limit {
            Some(limit) if found > limit => {
                *passed = false;
                report.push_str(&format!("  FAIL {label}: {found} above ratchet {limit}\n"));
            }
            Some(limit) if found < limit => report.push_str(&format!(
                "  {label}: {found} is below ratchet {limit}; lower `[ratchet]` in {DATA}\n"
            )),
            _ => {}
        }
    }
    for entry in &table.item {
        if !CLASSES.contains(&entry.class.as_str()) {
            *passed = false;
            report.push_str(&format!(
                "  FAIL {ITEMS}: {} has unknown class {}\n",
                entry.item, entry.class
            ));
        }
    }
    let mut by_boundary: BTreeMap<(&str, &str), Vec<&CrossItem>> = BTreeMap::new();
    let mut by_class: BTreeMap<&str, usize> = BTreeMap::new();
    for item in items {
        by_boundary
            .entry((item.from.as_str(), item.to.as_str()))
            .or_default()
            .push(item);
        match classes.get(item.item.as_str()) {
            Some(entry) => *by_class.entry(entry.class.as_str()).or_default() += 1,
            None => {
                *passed = false;
                report.push_str(&format!(
                    "  FAIL {ITEMS}: {} ({} -> {}) is not classified\n",
                    item.item, item.from, item.to
                ));
            }
        }
    }
    let crossing: BTreeSet<&str> = items.iter().map(|item| item.item.as_str()).collect();
    let resolved = table
        .item
        .iter()
        .filter(|entry| !crossing.contains(entry.item.as_str()))
        .count();
    report.push_str(&format!(
        "  classes of crossing items: {by_class:?}; classified entries that no longer cross: {resolved}\n"
    ));
    report.push_str("  items per boundary (referencing files):\n");
    for ((from, to), list) in &by_boundary {
        let kind = if list.iter().any(|item| item.sideways) {
            "sideways"
        } else {
            "upward"
        };
        report.push_str(&format!(
            "    {from} -> {to} ({kind}): {} items\n",
            list.len()
        ));
        for item in list {
            let entry = classes.get(item.item.as_str());
            let class = entry.map_or("?", |e| e.class.as_str());
            let held = entry
                .filter(|e| !e.held_by.is_empty())
                .map_or(String::new(), |e| {
                    format!(" held by {}", e.held_by.join(" "))
                });
            let files: Vec<&str> = item.files.iter().map(String::as_str).collect();
            report.push_str(&format!(
                "      {} [{class}]{held} <- {}\n",
                item.item,
                files.join(", ")
            ));
        }
    }
    report
}

/// Run the report. `print_surface` prints the root surface instead.
pub(crate) fn run(root: &Path, print_surface: bool) -> Result<(String, bool)> {
    if print_surface {
        return Ok((surface(root)?.join("\n"), true));
    }
    let data_path = root.join(DATA);
    let data = fs::read_to_string(&data_path).map_err(|error| Error::io(&data_path, error))?;
    let policy: Policy = toml::from_str(&data)
        .map_err(|error| Error::new(Code::LayeringPolicy, format!("{DATA}: {error}")))?;
    let counts = analyse(root, &policy)?;

    let mut report = String::new();
    report.push_str("QSL-4182 fsl-replay split: module cycles and planned-crate order\n");
    report.push_str(&format!(
        "  top-level modules: {}; largest cycle: {} modules, {} of {} lines\n",
        counts.modules, counts.scc_modules, counts.scc_lines, counts.total_lines
    ));
    report.push_str(&format!(
        "  cross-crate pairs: {}; upward: {}; sideways: {}\n",
        counts.cross,
        counts.upward.len(),
        counts.sideways.len()
    ));
    let mut passed = true;
    for (label, found, limit) in [
        ("upward", counts.upward.len(), policy.ratchet.upward),
        ("sideways", counts.sideways.len(), policy.ratchet.sideways),
        (
            "cycle modules",
            counts.scc_modules,
            policy.ratchet.scc_modules,
        ),
    ] {
        if found > limit {
            passed = false;
            report.push_str(&format!("  FAIL {label}: {found} above ratchet {limit}\n"));
        } else if found < limit {
            report.push_str(&format!(
                "  {label}: {found} is below ratchet {limit}; lower `[ratchet]` in {DATA}\n"
            ));
        }
    }
    let table_path = root.join(ITEMS);
    let table_text =
        fs::read_to_string(&table_path).map_err(|error| Error::io(&table_path, error))?;
    let table: Table = toml::from_str(&table_text)
        .map_err(|error| Error::new(Code::LayeringPolicy, format!("{ITEMS}: {error}")))?;
    report.push_str(&item_report(
        &counts.items,
        &table,
        &policy.ratchet,
        &mut passed,
    ));
    for problem in consumer_problems(root)? {
        passed = false;
        report.push_str(&format!("  FAIL {CONSUMERS}: {problem}\n"));
    }
    let committed_path = root.join(SURFACE);
    let committed =
        fs::read_to_string(&committed_path).map_err(|error| Error::io(&committed_path, error))?;
    let mut current = surface(root)?.join("\n");
    current.push('\n');
    if committed != current {
        passed = false;
        report.push_str(&format!(
            "  FAIL root surface differs from {SURFACE} (arch-lint replay-split --print-surface)\n"
        ));
    }
    for (title, list) in [("upward", &counts.upward), ("sideways", &counts.sideways)] {
        if !list.is_empty() {
            report.push_str(&format!("  {title}:\n"));
            for line in list {
                report.push_str(&format!("    {line}\n"));
            }
        }
    }
    Ok((report, passed))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn write(root: &Path, relative: &str, contents: &str) {
        let path = root.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    const POLICY: &str = r#"
[ratchet]
upward = 0
sideways = 0
scc_modules = 1

[[crates]]
name = "low"
rank = 0
paths = ["low", "split", "split::down"]

[[crates]]
name = "high"
rank = 1
paths = ["high", "split::up"]

[[crates]]
name = "side"
rank = 1
paths = ["side"]
"#;

    fn fixture(files: &[(&str, &str)]) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        write(dir.path(), DATA, POLICY);
        write(
            dir.path(),
            "fsl-replay/src/lib.rs",
            "pub mod low;\npub mod high;\npub use low::Item;\n",
        );
        write(dir.path(), "fsl-replay/src/low.rs", "pub struct Item;\n");
        write(dir.path(), "fsl-replay/src/high.rs", "pub struct Top;\n");
        write(dir.path(), "fsl-replay/src/side.rs", "pub struct Side;\n");
        write(dir.path(), "fsl-replay/src/split.rs", "");
        write(dir.path(), "fsl-replay/src/split/down.rs", "");
        write(dir.path(), "fsl-replay/src/split/up.rs", "");
        for (path, text) in files {
            write(dir.path(), &format!("fsl-replay/src/{path}"), text);
        }
        let surface_text = surface(dir.path()).unwrap().join("\n") + "\n";
        write(dir.path(), SURFACE, &surface_text);
        write(dir.path(), "Cargo.toml", "members = [\"fsl-replay\"]\n");
        write(dir.path(), CONSUMERS, "# inventory\nCargo.toml\n");
        write(dir.path(), ITEMS, "item = []\n");
        dir
    }

    fn counts(dir: &tempfile::TempDir) -> Counts {
        let data = fs::read_to_string(dir.path().join(DATA)).unwrap();
        analyse(dir.path(), &toml::from_str(&data).unwrap()).unwrap()
    }

    #[test]
    fn a_downward_reference_is_not_a_violation() {
        let dir = fixture(&[("high.rs", "use crate::low::Item;\npub struct Top;\n")]);
        let found = counts(&dir);
        assert_eq!((found.upward.len(), found.sideways.len()), (0, 0));
        assert_eq!(found.cross, 1);
    }

    #[test]
    fn an_upward_and_a_sideways_reference_are_counted_once_per_file_and_target() {
        let dir = fixture(&[
            (
                "low.rs",
                "use crate::high::Top;\nfn f() -> crate::high::Top { crate::high::Top }\npub struct Item;\n",
            ),
            ("high.rs", "use crate::side::Side;\npub struct Top;\n"),
        ]);
        let found = counts(&dir);
        assert_eq!(found.upward.len(), 1, "{:?}", found.upward);
        assert_eq!(found.sideways.len(), 1, "{:?}", found.sideways);
    }

    #[test]
    fn super_and_root_re_exports_resolve_to_their_owner() {
        let dir = fixture(&[
            ("split/down.rs", "use super::up::Thing;\n"),
            ("high.rs", "use crate::Item;\npub struct Top;\n"),
        ]);
        let found = counts(&dir);
        assert_eq!(found.upward.len(), 1, "{:?}", found.upward);
        assert!(found.upward[0].contains("split/down.rs"));
        assert_eq!(found.cross, 2);
    }

    #[test]
    fn test_code_is_not_a_reference() {
        let dir = fixture(&[
            (
                "low.rs",
                "pub struct Item;\n#[cfg(test)]\nmod t { fn f() { let _ = crate::high::Top; } }\n",
            ),
            ("low/tests.rs", "use crate::high::Top;\n"),
        ]);
        let found = counts(&dir);
        assert_eq!(found.upward.len(), 0);
    }

    #[test]
    fn crossing_items_are_counted_once_with_their_files() {
        let dir = fixture(&[
            ("low.rs", "use crate::high::Top;\npub struct Item;\n"),
            (
                "split/down.rs",
                "fn f() -> crate::high::Top::Made { todo!() }\n",
            ),
        ]);
        let found = counts(&dir);
        assert_eq!(found.items.len(), 1, "{:?}", found.items);
        let item = &found.items[0];
        assert_eq!(item.item, "high::Top");
        assert!(!item.sideways);
        assert_eq!(item.files.len(), 2);
        assert_eq!(item_of(&["a".into(), "B".into(), "c".into()]), "a::B");
        assert_eq!(item_of(&["a".into(), "b".into(), "self".into()]), "a::b");
    }

    #[test]
    fn an_unclassified_crossing_item_fails_the_run_and_a_classified_one_passes() {
        let dir = fixture(&[("low.rs", "use crate::high::Top;\npub struct Item;\n")]);
        let mut data = fs::read_to_string(dir.path().join(DATA)).unwrap();
        data = data.replace("upward = 0", "upward = 1\nitems_upward = 1");
        write(dir.path(), DATA, &data);
        let (report, passed) = run(dir.path(), false).unwrap();
        assert!(
            !passed && report.contains("high::Top (low -> high) is not classified"),
            "{report}"
        );
        write(
            dir.path(),
            ITEMS,
            "[[item]]\nitem = \"high::Top\"\nclass = \"invert\"\n",
        );
        let (report, passed) = run(dir.path(), false).unwrap();
        assert!(passed, "{report}");
        write(
            dir.path(),
            ITEMS,
            "[[item]]\nitem = \"high::Top\"\nclass = \"bogus\"\n",
        );
        let (report, passed) = run(dir.path(), false).unwrap();
        assert!(
            !passed && report.contains("unknown class bogus"),
            "{report}"
        );
    }

    #[test]
    fn a_cycle_is_one_component() {
        let dir = fixture(&[
            ("low.rs", "use crate::high::Top;\npub struct Item;\n"),
            ("high.rs", "use crate::low::Item;\npub struct Top;\n"),
        ]);
        assert_eq!(counts(&dir).scc_modules, 2);
    }

    #[test]
    fn an_unowned_module_and_an_empty_tree_fail() {
        let dir = fixture(&[("stray.rs", "")]);
        let data = fs::read_to_string(dir.path().join(DATA)).unwrap();
        let error = analyse(dir.path(), &toml::from_str(&data).unwrap())
            .err()
            .expect("an unowned module fails");
        assert!(error.to_string().contains("stray"));

        let empty = tempfile::tempdir().unwrap();
        write(empty.path(), "fsl-replay/src/lib.rs", "");
        let error = read_sources(&empty.path().join(SRC))
            .err()
            .expect("empty fails");
        assert!(error.to_string().contains("empty"));
    }

    #[test]
    fn the_ratchet_and_the_surface_snapshot_fail_the_run() {
        let dir = fixture(&[("low.rs", "use crate::high::Top;\npub struct Item;\n")]);
        let (report, passed) = run(dir.path(), false).unwrap();
        assert!(!passed, "{report}");
        assert!(
            report.contains("FAIL upward: 1 above ratchet 0"),
            "{report}"
        );

        let clean = fixture(&[]);
        let (report, passed) = run(clean.path(), false).unwrap();
        assert!(passed, "{report}");
        write(
            clean.path(),
            "fsl-replay/src/lib.rs",
            "pub mod low;\npub mod high;\n",
        );
        let (report, passed) = run(clean.path(), false).unwrap();
        assert!(
            !passed && report.contains("root surface differs"),
            "{report}"
        );
    }

    #[test]
    fn a_stale_or_empty_consumer_inventory_fails_the_run() {
        let dir = fixture(&[]);
        write(dir.path(), "Cargo.toml", "members = []\n");
        let problems = consumer_problems(dir.path()).unwrap();
        assert_eq!(problems, vec!["Cargo.toml no longer names fsl-replay"]);
        write(dir.path(), CONSUMERS, "# only a comment\ngone.rs\n");
        assert_eq!(
            consumer_problems(dir.path()).unwrap(),
            vec!["gone.rs is missing"]
        );
        write(dir.path(), CONSUMERS, "# only a comment\n");
        assert_eq!(
            consumer_problems(dir.path()).unwrap(),
            vec!["the inventory lists no file"]
        );
    }
}
