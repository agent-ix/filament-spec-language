// SPDX-License-Identifier: AGPL-3.0-or-later
//! Static crate-split reference census and ratchet (QSL-4435).
//!
//! `arch-lint crate-split <plan> --fsl <path>` reads a TOML plan, which assigns
//! every module path under its `source` to a planned crate with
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
//! list, and through the `pub use` chains of the modules they pass (glob
//! re-exports are not followed). A bare `child::Item` path is a path into a
//! child module. Paths inside macro bodies are not read.
//!
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    sync::Arc,
};

use arch_lint::{
    error::{Code, Error, Result},
    walk,
    widened_items::{self, WidenedRow},
    workspace,
};
use ix_trace_rs::implements;
use serde::Deserialize;
use syn::visit::Visit;

use crate::api_surface::cfg_test_lines;

#[derive(Debug, Deserialize)]
struct Policy {
    source: String,
    #[serde(default)]
    consumers: Option<String>,
    #[serde(default)]
    consumer_crate: Option<String>,
    #[serde(default)]
    items: Option<String>,
    #[serde(default)]
    settlement_vocabulary: Option<SettlementVocabulary>,
    ratchet: Option<Ratchet>,
    crates: Vec<PlannedCrate>,
    #[serde(default)]
    mirrored_modules: Vec<MirroredModule>,
}

/// A module name that more than one crate holds, with its decided owners.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct MirroredModule {
    name: String,
    owners: Vec<MirrorOwner>,
}

/// One owner of a mirrored name: a planned crate of the plan's `source`, or,
/// where `source` is given, an existing crate with that source root.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct MirrorOwner {
    #[serde(rename = "crate")]
    krate: String,
    role: String,
    #[serde(default)]
    source: Option<String>,
}

/// Settlement types and functions that planned engine crates must not name.
#[derive(Debug, Deserialize)]
struct SettlementVocabulary {
    items: Vec<String>,
    #[serde(default)]
    settling_items: Vec<String>,
    #[serde(default)]
    checker_exceptions: Vec<CheckerException>,
    forbidden_crates: Vec<String>,
    ratchet_crate: String,
    ratchet_item: String,
    max_lines: usize,
}

/// A temporary producer-side certificate checker explicitly retained by an ADR.
#[derive(Debug, Deserialize)]
struct CheckerException {
    item: String,
    ticket: String,
}

#[derive(Debug, Deserialize)]
struct Ratchet {
    upward: usize,
    sideways: usize,
    scc_modules: usize,
    /// Upper bound on the names allowed in any nontrivial module component.
    /// A subset is allowed so a cycle can shrink without updating the table.
    #[serde(default)]
    scc_members: BTreeSet<String>,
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
    /// The package this planned crate becomes; the widened-item guards run
    /// when a plan names one.
    #[serde(default)]
    package: Option<String>,
}

/// The committed classification of every crossing item.
#[derive(Debug, Deserialize)]
struct Table {
    item: Vec<Classified>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Classified {
    item: String,
    #[serde(default)]
    class: String,
    /// The higher split package that names a widened item; such a row has no
    /// class and is not a crossing item.
    #[serde(default)]
    widened: Option<String>,
    #[serde(default)]
    also_called_by: Vec<String>,
    #[serde(default)]
    test_support: Option<arch_lint::test_support_items::TestSupport>,
    #[serde(default)]
    preexisting_public: Option<widened_items::PreexistingPublic>,
    #[serde(default)]
    held_by: Vec<String>,
    #[serde(default)]
    #[allow(dead_code)] // read by people and reviewers; not by the check
    note: String,
}

const CLASSES: [&str; 3] = ["move-down", "remap-up", "invert"];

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

/// Resolve `segments` (as written in `module`) to an absolute path from the crate
/// root, or `None` when they do not start with `crate`, `self` or `super`.
fn resolve_in(module: &[String], segments: &[String]) -> Option<Vec<String>> {
    let first = segments.first()?;
    let (mut base, rest): (Vec<String>, &[String]) = match first.as_str() {
        "crate" => (Vec::new(), &segments[1..]),
        "self" => (module.to_vec(), &segments[1..]),
        "super" => (module.to_vec(), segments),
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

struct Collector<'a> {
    module: &'a [String],
    /// Every module of the tree, so a bare `child::Item` path resolves.
    known: Option<&'a BTreeSet<Vec<String>>>,
    /// Names a `use` binds to a path outside the crate or tree (`use std::fmt as up`):
    /// they win over a child module of the same name.
    shadowed: BTreeSet<String>,
    found: Vec<Reference>,
    /// Names a `use` binds to a crate path, so `alias::Item` resolves.
    aliases: BTreeMap<String, Vec<String>>,
    /// `use` leaves by bound name; one whose name is then used as a module
    /// prefix is an import of the module, not of an item.
    uses: Vec<(String, Reference)>,
    prefixed: BTreeSet<String>,
}

/// One name a `use` binds: the bound name, the path as written, whether the
/// leaf is `self` (a module import) and its line.
struct Binding {
    name: String,
    segments: Vec<String>,
    is_self: bool,
    line: usize,
}

fn use_bindings(item: &syn::ItemUse) -> (Vec<Binding>, Vec<(Vec<String>, usize)>) {
    let mut bindings = Vec::new();
    let mut globs = Vec::new();
    for leaf in walk::use_leaves(&item.tree) {
        let mut segments: Vec<String> = leaf.prefix.iter().map(|ident| ident.to_string()).collect();
        match &leaf.kind {
            walk::UseLeafKind::Name(name) => {
                let is_self = name.ident == "self";
                if !is_self {
                    segments.push(name.ident.to_string());
                }
                if let Some(bound) = segments.last().cloned() {
                    bindings.push(Binding {
                        name: bound,
                        segments,
                        is_self,
                        line: name.ident.span().start().line,
                    });
                }
            }
            walk::UseLeafKind::Rename(rename) => {
                segments.push(rename.ident.to_string());
                bindings.push(Binding {
                    name: rename.rename.to_string(),
                    segments,
                    is_self: false,
                    line: rename.ident.span().start().line,
                });
            }
            walk::UseLeafKind::Glob(glob) => {
                globs.push((segments, glob.star_token.spans[0].start().line))
            }
        }
    }
    (bindings, globs)
}

/// Binds the names of every `use` in a file before the paths are read.
struct AliasScan<'c, 'a>(&'c mut Collector<'a>);

impl<'ast> Visit<'ast> for AliasScan<'_, '_> {
    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        let (bindings, _) = use_bindings(item);
        for binding in bindings {
            if let Some(path) = self.0.resolve(&binding.segments) {
                self.0.aliases.insert(binding.name, path);
            } else if !binding.is_self {
                self.0.shadowed.insert(binding.name);
            }
        }
    }
}

impl<'a> Collector<'a> {
    fn with_known(mut self, known: &'a BTreeSet<Vec<String>>) -> Self {
        self.known = Some(known);
        self
    }

    fn new(module: &'a [String]) -> Self {
        Self {
            module,
            known: None,
            shadowed: BTreeSet::new(),
            found: Vec::new(),
            aliases: BTreeMap::new(),
            uses: Vec::new(),
            prefixed: BTreeSet::new(),
        }
    }

    /// Read a file: the aliases first, then every path. A name that a `use`
    /// binds and the file then uses as `name::Item` yields `Item`, not the
    /// module.
    fn read(mut self, file: &syn::File) -> Vec<Reference> {
        AliasScan(&mut self).visit_file(file);
        self.visit_file(file);
        let Collector {
            mut found,
            uses,
            prefixed,
            ..
        } = self;
        found.extend(
            uses.into_iter()
                .filter(|(name, _)| !prefixed.contains(name))
                .map(|(_, reference)| reference),
        );
        found
    }
}

impl Collector<'_> {
    /// Resolve `segments` (as written) to an absolute path from the crate
    /// root, or `None` when they do not start with `crate`, `self` or `super`
    /// or with a name the caller resolves itself.
    fn resolve(&self, segments: &[String]) -> Option<Vec<String>> {
        if let Some(path) = resolve_in(self.module, segments) {
            return Some(path);
        }
        // A bare `child::Item` names an item of a child module of this one.
        let known = self.known?;
        let first = segments.first()?;
        let mut child = self.module.to_vec();
        child.push(first.clone());
        if segments.len() >= 2 && !self.shadowed.contains(first) && known.contains(&child) {
            child.extend(segments[1..].iter().cloned());
            return Some(child);
        }
        None
    }

    fn add(&mut self, segments: &[String], line: usize) {
        if let Some(path) = self.resolve(segments) {
            self.found.push(Reference { path, line });
        }
    }
}

impl<'ast> Visit<'ast> for Collector<'_> {
    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        let (bindings, globs) = use_bindings(item);
        for binding in bindings {
            if binding.is_self {
                continue;
            }
            if let Some(path) = self.resolve(&binding.segments) {
                self.uses.push((
                    binding.name,
                    Reference {
                        path,
                        line: binding.line,
                    },
                ));
            }
        }
        for (segments, line) in globs {
            self.add(&segments, line);
        }
    }

    /// `pub(super)` and `pub(in path)` name a scope, not an item.
    fn visit_vis_restricted(&mut self, _: &'ast syn::VisRestricted) {}

    fn visit_path(&mut self, path: &'ast syn::Path) {
        let mut segments: Vec<String> = path
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect();
        let line = path
            .segments
            .first()
            .map_or(0, |segment| segment.ident.span().start().line);
        if segments.len() >= 2 {
            if let Some(base) = segments.first().and_then(|first| self.aliases.get(first)) {
                self.prefixed.insert(segments[0].clone());
                let mut expanded = base.clone();
                expanded.extend(segments.drain(1..));
                self.found.push(Reference {
                    path: expanded,
                    line,
                });
                syn::visit::visit_path(self, path);
                return;
            }
        }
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
    parsed: Arc<syn::File>,
}

#[implements("FR-059-AC-19")]
fn read_sources(src: &Path) -> Result<Vec<Source>> {
    let source_root = fs::canonicalize(src).map_err(|error| Error::io(src, error))?;
    let shared = arch_lint::workspace::shared_paths_under(&source_root);
    let files = match shared {
        Some(paths) => paths,
        None => walk::rs_files(&source_root, |path, kind| {
            kind == walk::Kind::Dir || walk::is_rs(path)
        })
        .map_err(|error| Error::io(&error.path, error.source))?,
    };
    let mut sources = Vec::new();
    for file in files.into_iter().filter(|file| walk::is_rs(file)) {
        let relative = file
            .strip_prefix(&source_root)
            .unwrap_or(&file)
            .to_path_buf();
        let (text, parsed) = match (
            arch_lint::workspace::shared_text_path(&file),
            arch_lint::workspace::shared_syntax_path(&file),
        ) {
            (Some(text), Some(parsed)) => (text?.to_string(), parsed?),
            _ => {
                let text = fs::read_to_string(&file).map_err(|error| Error::io(&file, error))?;
                let parsed = syn::parse_file(&text)
                    .map(Arc::new)
                    .map_err(|error| Error::source_parse(&file, error))?;
                (text, parsed)
            }
        };
        sources.push(Source {
            module: module_of(&relative),
            lines: text.lines().count(),
            relative,
            parsed,
        });
    }
    if sources.is_empty() || sources.iter().all(|source| source.parsed.items.is_empty()) {
        return Err(Error::new(
            Code::Usage,
            format!("no modules under {}: the source tree is empty", src.display()),
        ));
    }
    Ok(sources)
}

/// Root re-exports: the name a `pub use` in `lib.rs` binds, and the
/// absolute path it names.
fn root_exports(lib: &Source) -> Result<BTreeMap<String, Vec<String>>> {
    let parsed = &lib.parsed;
    let mut exports = BTreeMap::new();
    let collector = Collector::new(&[]);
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

/// A name a `pub use` binds in a module, to the absolute path it names:
/// `(module, name) -> path`. Glob re-exports are not read.
type Reexports = BTreeMap<(Vec<String>, String), Vec<String>>;

fn module_set(sources: &[Source]) -> BTreeSet<Vec<String>> {
    let mut known = BTreeSet::new();
    for source in sources {
        for end in 1..=source.module.len() {
            known.insert(source.module[..end].to_vec());
        }
    }
    known
}

fn reexports(sources: &[Source], known: &BTreeSet<Vec<String>>) -> Result<Reexports> {
    let mut found = Reexports::new();
    for source in sources
        .iter()
        .filter(|source| !is_test_file(&source.relative))
    {
        let parsed = &source.parsed;
        let collector = Collector::new(&source.module).with_known(known);
        for item in &parsed.items {
            let syn::Item::Use(item_use) = item else {
                continue;
            };
            if matches!(item_use.vis, syn::Visibility::Inherited) {
                continue;
            }
            let (bindings, _) = use_bindings(item_use);
            for binding in bindings.into_iter().filter(|binding| !binding.is_self) {
                if let Some(path) = collector.resolve(&binding.segments) {
                    found.insert((source.module.clone(), binding.name), path);
                }
            }
        }
    }
    Ok(found)
}

/// Follow `pub use` chains: a path through a module that re-exports its
/// first remaining segment names the item where it is defined.
fn through_reexports(
    mut path: Vec<String>,
    reexports: &Reexports,
    known: &BTreeSet<Vec<String>>,
) -> Vec<String> {
    'again: for _ in 0..16 {
        for end in 0..path.len() {
            let key = (path[..end].to_vec(), path[end].clone());
            if let Some(target) = reexports.get(&key) {
                if target.starts_with(&path[..=end]) {
                    continue;
                }
                // A module in the middle of a path is renamed only by a re-export
                // of a module, not by a function or constant of the same name.
                if end + 1 < path.len() && !known.contains(target) {
                    continue;
                }
                let mut next = target.clone();
                next.extend(path[end + 1..].iter().cloned());
                path = next;
                continue 'again;
            }
        }
        break;
    }
    path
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
    derived: Option<Derived>,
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

/// A struct, enum, union or type alias of the crate: its module, its name, the
/// `use` bindings of its file and the paths its fields mention.
struct Def {
    name: String,
    module: Vec<String>,
    imports: std::rc::Rc<BTreeMap<String, Vec<String>>>,
    deps: BTreeSet<Vec<String>>,
}

/// Every path in a type, as written.
#[derive(Default)]
struct TypePaths(BTreeSet<Vec<String>>);

impl<'ast> Visit<'ast> for TypePaths {
    fn visit_path(&mut self, path: &'ast syn::Path) {
        self.0
            .insert(path.segments.iter().map(|s| s.ident.to_string()).collect());
        syn::visit::visit_path(self, path);
    }
}

struct DefCollector<'a> {
    module: &'a [String],
    excluded: &'a BTreeSet<usize>,
    imports: std::rc::Rc<BTreeMap<String, Vec<String>>>,
    defs: Vec<Def>,
}

impl DefCollector<'_> {
    fn push(&mut self, ident: &syn::Ident, types: &[&syn::Type]) {
        if self.excluded.contains(&ident.span().start().line) {
            return;
        }
        let mut paths = TypePaths::default();
        for ty in types {
            paths.visit_type(ty);
        }
        self.defs.push(Def {
            name: ident.to_string(),
            module: self.module.to_vec(),
            imports: self.imports.clone(),
            deps: paths.0,
        });
    }
}

impl<'ast> Visit<'ast> for DefCollector<'_> {
    fn visit_item_struct(&mut self, item: &'ast syn::ItemStruct) {
        let types: Vec<&syn::Type> = item.fields.iter().map(|field| &field.ty).collect();
        self.push(&item.ident, &types);
    }

    fn visit_item_enum(&mut self, item: &'ast syn::ItemEnum) {
        let types: Vec<&syn::Type> = item
            .variants
            .iter()
            .flat_map(|variant| variant.fields.iter().map(|field| &field.ty))
            .collect();
        self.push(&item.ident, &types);
    }

    fn visit_item_union(&mut self, item: &'ast syn::ItemUnion) {
        let types: Vec<&syn::Type> = item.fields.named.iter().map(|field| &field.ty).collect();
        self.push(&item.ident, &types);
    }

    fn visit_item_type(&mut self, item: &'ast syn::ItemType) {
        self.push(&item.ident, &[&*item.ty]);
    }
}

/// A type that carries more than this many field types of its own crate with
/// it is reported as an inversion: moving it down would drag a part of the
/// higher crate along.
const CARRY_LIMIT: usize = 20;

/// What a type's fields need, read from its definition and the definitions of
/// its field types: the ones in a crate above the item's own crate, which
/// make the item an inversion, and the ones above the referencing crate,
/// which must move with it. Field paths resolve through the file's `use`
/// bindings or the same module; a name that neither gives (a prelude or
/// external type, or a glob import) is not followed.
#[derive(Debug, Clone, Default)]
struct Derived {
    carries: Vec<String>,
    pulls_up: Vec<String>,
}

impl Derived {
    fn class(&self) -> &'static str {
        if self.pulls_up.is_empty() && self.carries.len() <= CARRY_LIMIT {
            "move-down"
        } else {
            "invert"
        }
    }
}

type ByName<'d> = BTreeMap<&'d str, Vec<usize>>;

/// The definitions an absolute path names: those called its last segment whose
/// module starts with the rest (a re-export names a module above the
/// definition), the shallowest first.
fn lookup<'d>(defs: &'d [Def], by_name: &ByName<'_>, path: &[String]) -> Vec<&'d Def> {
    let Some((name, module)) = path.split_last() else {
        return Vec::new();
    };
    let Some(found) = by_name.get(name.as_str()) else {
        return Vec::new();
    };
    let matching: Vec<&Def> = found
        .iter()
        .map(|&index| &defs[index])
        .filter(|def| def.module.starts_with(module))
        .collect();
    let shallowest = matching.iter().map(|def| def.module.len()).min();
    matching
        .into_iter()
        .filter(|def| Some(def.module.len()) == shallowest)
        .collect()
}

/// Where the path `written`, as a field type of `def`, points.
fn follow<'d>(
    defs: &'d [Def],
    by_name: &ByName<'_>,
    def: &Def,
    written: &[String],
) -> Vec<&'d Def> {
    let Some(first) = written.first() else {
        return Vec::new();
    };
    let absolute = match resolve_in(&def.module, written) {
        Some(path) => path,
        None => match def.imports.get(first) {
            Some(base) => {
                let mut path = base.clone();
                path.extend(written[1..].iter().cloned());
                path
            }
            None if written.len() == 1 => {
                let mut path = def.module.clone();
                path.push(first.clone());
                path
            }
            None => return Vec::new(),
        },
    };
    lookup(defs, by_name, &absolute)
}

fn derive(
    item: &str,
    defs: &[Def],
    by_name: &ByName<'_>,
    map: &Map<'_>,
    from_rank: u8,
) -> Option<Derived> {
    let path: Vec<String> = item.split("::").map(str::to_owned).collect();
    let start = lookup(defs, by_name, &path);
    if start.is_empty() {
        return None;
    }
    let rank_of = |def: &Def| {
        map.owner(&def.module)
            .map_or(0, |(_, krate)| map.crates[krate].rank)
    };
    let own_rank = start.iter().map(|def| rank_of(def)).max().unwrap_or(0);
    let own: BTreeSet<(Vec<String>, String)> = start
        .iter()
        .map(|def| (def.module.clone(), def.name.clone()))
        .collect();
    let mut seen: BTreeSet<(Vec<String>, String)> = BTreeSet::new();
    let mut pending: Vec<&Def> = start;
    let mut derived = Derived::default();
    while let Some(def) = pending.pop() {
        let key = (def.module.clone(), def.name.clone());
        if !seen.insert(key.clone()) {
            continue;
        }
        if !own.contains(&key) {
            let label = format!("{}::{}", def.module.join("::"), def.name);
            let rank = rank_of(def);
            if rank > own_rank {
                derived.pulls_up.push(label);
            } else if rank > from_rank {
                derived.carries.push(label);
            }
        }
        for dep in &def.deps {
            pending.extend(follow(defs, by_name, def, dep));
        }
    }
    derived.carries.sort();
    derived.pulls_up.sort();
    Some(derived)
}

struct Counts {
    modules: usize,
    items: Vec<CrossItem>,
    scc_modules: usize,
    scc_lines: usize,
    scc_names: Vec<String>,
    nontrivial_components: Vec<Vec<String>>,
    total_lines: usize,
    cross: usize,
    upward: Vec<String>,
    sideways: Vec<String>,
    settlement_lines: BTreeMap<String, BTreeSet<(String, usize, String)>>,
    settlement_ratchet_lines: BTreeMap<String, BTreeSet<(String, usize, String)>>,
}

struct VocabularyReferences<'a> {
    items: &'a BTreeSet<String>,
    settling_items: &'a BTreeSet<String>,
    found: BTreeSet<(usize, String)>,
    ratchet_found: BTreeSet<(usize, String)>,
}

impl<'ast> Visit<'ast> for VocabularyReferences<'_> {
    #[implements("FR-059-AC-23")]
    fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
        self.record(item.sig.ident.span(), &item.sig.ident.to_string());
        syn::visit::visit_item_fn(self, item);
    }

    #[implements("FR-059-AC-23")]
    fn visit_item_struct(&mut self, item: &'ast syn::ItemStruct) {
        self.record(item.ident.span(), &item.ident.to_string());
        syn::visit::visit_item_struct(self, item);
    }

    #[implements("FR-059-AC-23")]
    fn visit_item_enum(&mut self, item: &'ast syn::ItemEnum) {
        self.record(item.ident.span(), &item.ident.to_string());
        syn::visit::visit_item_enum(self, item);
    }

    #[implements("FR-059-AC-23")]
    fn visit_item_type(&mut self, item: &'ast syn::ItemType) {
        self.record(item.ident.span(), &item.ident.to_string());
        syn::visit::visit_item_type(self, item);
    }

    #[implements("FR-059-AC-23")]
    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        self.record(item.sig.ident.span(), &item.sig.ident.to_string());
        syn::visit::visit_impl_item_fn(self, item);
    }

    #[implements("FR-059-AC-23")]
    fn visit_trait_item_fn(&mut self, item: &'ast syn::TraitItemFn) {
        self.record(item.sig.ident.span(), &item.sig.ident.to_string());
        syn::visit::visit_trait_item_fn(self, item);
    }

    #[implements("FR-059-AC-23")]
    fn visit_path(&mut self, path: &'ast syn::Path) {
        for part in &path.segments {
            let name = part.ident.to_string();
            self.record(part.ident.span(), &name);
        }
        syn::visit::visit_path(self, path);
    }

    #[implements("FR-059-AC-23")]
    fn visit_use_name(&mut self, item: &'ast syn::UseName) {
        self.record_settlement_reference(item.ident.span(), &item.ident.to_string());
        syn::visit::visit_use_name(self, item);
    }

    #[implements("FR-059-AC-23")]
    fn visit_use_rename(&mut self, item: &'ast syn::UseRename) {
        self.record_settlement_reference(item.ident.span(), &item.ident.to_string());
        self.record_settlement_reference(item.rename.span(), &item.rename.to_string());
        syn::visit::visit_use_rename(self, item);
    }

    #[implements("FR-059-AC-23")]
    fn visit_expr_method_call(&mut self, expression: &'ast syn::ExprMethodCall) {
        self.record_settlement_reference(expression.method.span(), &expression.method.to_string());
        syn::visit::visit_expr_method_call(self, expression);
    }
}

impl VocabularyReferences<'_> {
    #[implements("FR-059-AC-23")]
    fn record(&mut self, span: proc_macro2::Span, name: &str) {
        if self.items.contains(name) || self.settling_items.contains(name) {
            let entry = (span.start().line, name.to_owned());
            self.found.insert(entry.clone());
            self.ratchet_found.insert(entry);
        }
    }

    #[implements("FR-059-AC-23")]
    fn record_settlement_reference(&mut self, span: proc_macro2::Span, name: &str) {
        if self.settling_items.contains(name) {
            self.found.insert((span.start().line, name.to_owned()));
        }
    }
}

/// Direction counts for a plan, without applying that plan's own ratchet.
#[implements("FR-059-AC-20")]
pub(crate) struct DirectionCounts {
    pub(crate) upward: usize,
    pub(crate) sideways: usize,
}

/// Count module-direction edges using a plan's ownership map and current source.
#[implements("FR-059-AC-20")]
pub(crate) fn direction_counts(root: &Path, plan_path: &Path) -> Result<DirectionCounts> {
    let policy = load_policy(root, plan_path)?;
    let counts = analyse(root, &policy)?;
    Ok(DirectionCounts {
        upward: counts.upward.len(),
        sideways: counts.sideways.len(),
    })
}

#[implements("FR-059-AC-19")]
fn analyse(root: &Path, policy: &Policy) -> Result<Counts> {
    let map = Map::new(policy);
    let source_root = Path::new(&policy.source);
    let sources = read_sources(&root.join(source_root))?;
    let lib = sources
        .iter()
        .find(|source| source.module.is_empty())
        .ok_or_else(|| Error::new(Code::Usage, format!("{}/lib.rs is missing", policy.source)))?;
    let exports = root_exports(lib)?;
    let known = module_set(&sources);
    let reexported = reexports(&sources, &known)?;

    if let Some(rule) = &policy.settlement_vocabulary {
        for exception in &rule.checker_exceptions {
            let mut path_parts = exception.item.split("::").collect::<Vec<_>>();
            let Some(item_name) = path_parts.pop() else {
                unreachable!("split of a string always has one element");
            };
            let module_path = path_parts.join("::");
            let item_exists = sources.iter().any(|source| {
                !source.module.is_empty()
                    && source.module.join("::") == module_path
                    && source.parsed.items.iter().any(|item| {
                        matches!(item, syn::Item::Fn(function) if function.sig.ident == item_name)
                    })
            });
            if exception.item.trim().is_empty()
                || !item_exists
                || !exception.ticket.starts_with("QSL-")
                || exception.ticket.len() <= 4
                || !exception.ticket[4..]
                    .chars()
                    .all(|digit| digit.is_ascii_digit())
            {
                return Err(Error::new(
                    Code::LayeringPolicy,
                    format!(
                        "settlement-vocabulary checker exception must name a shipped function and QSL ticket: {} ({})",
                        exception.item, exception.ticket
                    ),
                ));
            }
        }
    }

    let mut settlement_lines: BTreeMap<String, BTreeSet<(String, usize, String)>> = BTreeMap::new();
    let mut settlement_ratchet_lines: BTreeMap<String, BTreeSet<(String, usize, String)>> =
        BTreeMap::new();
    if let Some(rule) = &policy.settlement_vocabulary {
        let names: BTreeSet<String> = rule.items.iter().cloned().collect();
        let settling_items: BTreeSet<String> = rule.settling_items.iter().cloned().collect();
        let known_crates: BTreeSet<&str> =
            map.crates.iter().map(|krate| krate.name.as_str()).collect();
        for crate_name in rule
            .forbidden_crates
            .iter()
            .chain((rule.ratchet_crate != "*").then_some(&rule.ratchet_crate))
        {
            if !known_crates.contains(crate_name.as_str()) {
                return Err(Error::new(
                    Code::LayeringPolicy,
                    format!("settlement-vocabulary names unknown crate {crate_name}"),
                ));
            }
        }
        if !names.contains(&rule.ratchet_item) {
            return Err(Error::new(
                Code::LayeringPolicy,
                format!(
                    "settlement-vocabulary ratchet item {} is not listed in items",
                    rule.ratchet_item
                ),
            ));
        }
        for source in sources
            .iter()
            .filter(|source| !source.module.is_empty() && !is_test_file(&source.relative))
        {
            let Some((_, crate_index)) = map.owner(&source.module) else {
                continue;
            };
            let crate_name = &map.crates[crate_index].name;
            if !rule.forbidden_crates.contains(crate_name)
                && rule.ratchet_crate != "*"
                && crate_name != &rule.ratchet_crate
            {
                continue;
            }
            let excluded = cfg_test_lines(&source.parsed);
            let mut visitor = VocabularyReferences {
                items: &names,
                settling_items: &settling_items,
                found: BTreeSet::new(),
                ratchet_found: BTreeSet::new(),
            };
            visitor.visit_file(&source.parsed);
            for (line, item) in visitor.found {
                if excluded.contains(&line) {
                    continue;
                }
                settlement_lines
                    .entry(crate_name.clone())
                    .or_default()
                    .insert((source.relative.display().to_string(), line, item));
            }
            for (line, item) in visitor.ratchet_found {
                if excluded.contains(&line) {
                    continue;
                }
                settlement_ratchet_lines
                    .entry(crate_name.clone())
                    .or_default()
                    .insert((source.relative.display().to_string(), line, item));
            }
        }
    }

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
                "plan owns no crate for: {}",
                unmapped.into_iter().collect::<Vec<_>>().join(", ")
            ),
        ));
    }

    // Edges: (source file, owner prefix of the target) with the source and
    // target crate; module edges among top-level modules for the component.
    let mut pairs: BTreeMap<(String, String), (usize, usize, usize, String)> = BTreeMap::new();
    let mut module_edges: BTreeSet<(String, String)> = BTreeSet::new();
    let mut crossing: BTreeMap<(usize, usize, String), BTreeSet<String>> = BTreeMap::new();
    let mut all_defs: Vec<Def> = Vec::new();
    for source in sources.iter().filter(|source| !source.module.is_empty()) {
        if is_test_file(&source.relative) {
            continue;
        }
        let Some((_, from_crate)) = map.owner(&source.module) else {
            continue;
        };
        let parsed = &source.parsed;
        let excluded = cfg_test_lines(&parsed);
        let mut scan = Collector::new(&source.module).with_known(&known);
        AliasScan(&mut scan).visit_file(&parsed);
        let mut defs = DefCollector {
            module: &source.module,
            excluded: &excluded,
            imports: std::rc::Rc::new(scan.aliases),
            defs: Vec::new(),
        };
        defs.visit_file(&parsed);
        all_defs.extend(defs.defs);
        for reference in Collector::new(&source.module)
            .with_known(&known)
            .read(&parsed)
        {
            if excluded.contains(&reference.line) {
                continue;
            }
            let mut path = through_reexports(reference.path, &reexported, &known);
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

    let mut by_name: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (index, def) in all_defs.iter().enumerate() {
        by_name.entry(def.name.as_str()).or_default().push(index);
    }
    let mut items = Vec::new();
    for ((from, to, item), files) in crossing {
        let derived = derive(&item, &all_defs, &by_name, &map, map.crates[from].rank);
        let (from_crate, to_crate) = (&map.crates[from], &map.crates[to]);
        if to_crate.rank >= from_crate.rank {
            items.push(CrossItem {
                from: from_crate.name.clone(),
                to: to_crate.name.clone(),
                item,
                sideways: to_crate.rank == from_crate.rank,
                files,
                derived,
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
    let mut seen_components = BTreeSet::new();
    let mut nontrivial_components = Vec::new();
    for node in 0..size {
        let mut members = component_of(node)
            .into_iter()
            .map(|member| nodes[member].clone())
            .collect::<Vec<_>>();
        members.sort();
        let is_self_cycle = members.len() == 1
            && module_edges.contains(&(members[0].clone(), members[0].clone()));
        if (members.len() > 1 || is_self_cycle) && seen_components.insert(members.clone()) {
            nontrivial_components.push(members);
        }
    }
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
        scc_names: largest.iter().map(|&i| nodes[i].clone()).collect(),
        nontrivial_components,
        scc_lines,
        total_lines,
        cross: pairs.len(),
        upward,
        sideways,
        settlement_lines,
        settlement_ratchet_lines,
    })
}

/// Modules of a mirrored name held by a crate the owner table does not list.
///
/// Inside the plan's source every shipped module under the name must belong to
/// a planned owner; elsewhere only a listed source root may hold a root module
/// of that name.
#[implements("FR-059-AC-24")]
fn mirrored_problems(root: &Path, policy: &Policy) -> Result<Vec<String>> {
    if policy.mirrored_modules.is_empty() {
        return Ok(Vec::new());
    }
    let map = Map::new(policy);
    let sources = read_sources(&root.join(&policy.source))?;
    let mut problems = Vec::new();
    for entry in &policy.mirrored_modules {
        let planned: BTreeSet<&str> = entry
            .owners
            .iter()
            .filter(|owner| owner.source.is_none())
            .map(|owner| owner.krate.as_str())
            .collect();
        if let Some(unknown) = planned
            .iter()
            .find(|name| !policy.crates.iter().any(|krate| krate.name == **name))
        {
            return Err(Error::new(
                Code::LayeringPolicy,
                format!(
                    "mirrored module {}: {unknown} is not a planned crate",
                    entry.name
                ),
            ));
        }
        let owners = entry
            .owners
            .iter()
            .map(|owner| format!("{} ({})", owner.krate, owner.role))
            .collect::<Vec<_>>()
            .join(", ");
        for source in &sources {
            if source.module.first() != Some(&entry.name) {
                continue;
            }
            if let Some((_, krate)) = map.owner(&source.module) {
                let holder = &map.crates[krate].name;
                if !planned.contains(holder.as_str()) {
                    problems.push(format!(
                        "{} is planned for {holder}; owners of {}: {owners}",
                        source.module.join("::"),
                        entry.name
                    ));
                }
            }
        }
        let allowed: BTreeSet<PathBuf> = entry
            .owners
            .iter()
            .filter_map(|owner| owner.source.as_deref())
            .chain([policy.source.as_str()])
            .map(PathBuf::from)
            .collect();
        for crate_root in workspace::crate_roots() {
            if allowed.contains(&crate_root) {
                continue;
            }
            if package_name_for_source_root(root, &crate_root)
                .is_some_and(|name| planned.contains(name.as_str()))
            {
                continue;
            }
            let module = root.join(&crate_root).join(&entry.name);
            if module.is_dir() || module.with_extension("rs").is_file() {
                problems.push(format!(
                    "{} holds a module {}; owners: {owners}",
                    crate_root.display(),
                    entry.name
                ));
            }
        }
    }
    Ok(problems)
}

/// The Cargo package owning one workspace source root, if its manifest is
/// present. This lets the mirrored-root check match explicit planned owners
/// without exempting any other workspace roots.
#[implements("FR-059-AC-24")]
fn package_name_for_source_root(workspace_root: &Path, source_root: &Path) -> Option<String> {
    let package_root = source_root.parent()?;
    let manifest = workspace_root.join(package_root).join("Cargo.toml");
    let contents = fs::read_to_string(manifest).ok()?;
    let manifest: toml::Value = toml::from_str(&contents).ok()?;
    manifest
        .get("package")?
        .get("name")?
        .as_str()
        .map(str::to_owned)
}

/// The entries of the path-consumer inventory that are missing or no longer
/// name the plan's crate; an empty inventory is itself a problem.
#[implements("FR-059-AC-19")]
fn consumer_problems(root: &Path, inventory: &str, crate_name: &str) -> Result<Vec<String>> {
    let path = root.join(inventory);
    let text = fs::read_to_string(&path).map_err(|error| Error::io(&path, error))?;
    let entries: Vec<&str> = text
        .lines()
        .filter(|line| !line.starts_with('#') && !line.trim().is_empty())
        .collect();
    if entries.is_empty() {
        return Ok(vec!["the inventory lists no file".to_owned()]);
    }
    let mut problems = Vec::new();
    let crate_ident = crate_name.replace('-', "_");
    for entry in entries {
        match fs::read_to_string(root.join(entry)) {
            Ok(body) if body.contains(crate_name) || body.contains(&crate_ident) => {}
            Ok(_) => problems.push(format!("{entry} no longer names {crate_name}")),
            Err(_) => problems.push(format!("{entry} is missing")),
        }
    }
    Ok(problems)
}

/// The item-level report: crossing items per boundary with their files, the
/// class counts, and the failures for an unclassified item, an unknown class
/// or an item count above its ratchet. A classified item that no longer
/// crosses is listed as resolved and is not a failure.
#[implements("FR-059-AC-25")]
fn item_report(
    items: &[CrossItem],
    table: &Table,
    ratchet: &Ratchet,
    item_path: &str,
    plan_path: &str,
    passed: &mut bool,
) -> String {
    let mut report = String::new();
    let classes: BTreeMap<&str, &Classified> = table
        .item
        .iter()
        .filter(|entry| entry.widened.is_none() && entry.test_support.is_none() && entry.preexisting_public.is_none())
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
                "  {label}: {found} is below ratchet {limit}; lower `[ratchet]` in {plan_path}\n"
            )),
            _ => {}
        }
    }
    for entry in table
        .item
        .iter()
        .filter(|entry| entry.widened.is_none() && entry.test_support.is_none() && entry.preexisting_public.is_none())
    {
        if !CLASSES.contains(&entry.class.as_str()) {
            *passed = false;
            report.push_str(&format!(
                "  FAIL {item_path}: {} has unknown class {}\n",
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
            Some(entry) => {
                *by_class.entry(entry.class.as_str()).or_default() += 1;
                if let Some(derived) = &item.derived {
                    let fields = derived.class();
                    let every = items
                        .iter()
                        .filter(|other| other.item == item.item)
                        .filter_map(|other| other.derived.as_ref())
                        .map(Derived::class);
                    // move-down needs every crossing to be data; invert needs one
                    // crossing whose fields require it.
                    let wrong = match entry.class.as_str() {
                        "move-down" => fields == "invert",
                        "invert" => every.clone().all(|class| class == "move-down"),
                        _ => false,
                    };
                    if wrong {
                        *passed = false;
                        report.push_str(&format!(
                            "  FAIL {item_path}: {} is {} but its fields say {fields} (above: {:?}; carries {})\n",
                            item.item,
                            entry.class,
                            derived.pulls_up,
                            derived.carries.len()
                        ));
                    }
                }
            }
            None => {
                *passed = false;
                report.push_str(&format!(
                    "  FAIL {item_path}: {} ({} -> {}) is not classified\n",
                    item.item, item.from, item.to
                ));
            }
        }
    }
    let crossing: BTreeSet<&str> = items.iter().map(|item| item.item.as_str()).collect();
    let resolved = table
        .item
        .iter()
        .filter(|entry| {
            entry.widened.is_none()
                && entry.test_support.is_none() && entry.preexisting_public.is_none()
                && !crossing.contains(entry.item.as_str())
        })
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
            let fields = item.derived.as_ref().map_or(String::new(), |d| {
                format!(
                    " fields:{}+{}{{{}}}",
                    d.class(),
                    d.carries.len(),
                    d.carries.join(",")
                )
            });
            report.push_str(&format!(
                "      {} [{class}]{held}{fields} <- {}\n",
                item.item,
                files.join(", ")
            ));
        }
    }
    report
}

/// Run the reference-direction, cycle, and ratchet report.
#[implements("FR-059-AC-19")]
pub(crate) fn run(root: &Path, plan_path: &Path) -> Result<(String, bool)> {
    let plan_name = plan_path.display().to_string();
    let policy = load_policy(root, plan_path)?;
    let ratchet = policy.ratchet.as_ref().ok_or_else(|| {
        Error::new(
            Code::LayeringPolicy,
            format!("{plan_name}: missing [ratchet] section"),
        )
    })?;
    let counts = analyse(root, &policy)?;

    let mut report = String::new();
    report.push_str(&format!(
        "crate split plan {plan_name}: reference direction and cycles\n"
    ));
    report.push_str(&format!(
        "  top-level modules: {}; largest cycle: {} modules, {} of {} lines\n",
        counts.modules, counts.scc_modules, counts.scc_lines, counts.total_lines
    ));
    report.push_str(&format!(
        "  largest component: {}\n",
        counts.scc_names.join(", ")
    ));
    report.push_str(&format!(
        "  cross-crate pairs: {}; upward: {}; sideways: {}\n",
        counts.cross,
        counts.upward.len(),
        counts.sideways.len()
    ));
    let mut passed = true;
    for problem in outside_problems(root, &policy)? {
        passed = false;
        report.push_str(&format!("  FAIL split dependency: {problem}\n"));
    }
    if policy.source == "fsl-replay/src" {
        report.push_str("  probability scenario feature boundary: declared workspace normal/build defaults and ordinary features; target conditions combined, external feature bodies not inspected\n");
    }
    for (label, found, limit) in [
        ("upward", counts.upward.len(), ratchet.upward),
        ("sideways", counts.sideways.len(), ratchet.sideways),
        ("cycle modules", counts.scc_modules, ratchet.scc_modules),
    ] {
        if found > limit {
            passed = false;
            report.push_str(&format!("  FAIL {label}: {found} above ratchet {limit}\n"));
        } else if found < limit {
            report.push_str(&format!(
                "  {label}: {found} is below ratchet {limit}; lower `[ratchet]` in {plan_name}\n"
            ));
        }
    }
    for component in &counts.nontrivial_components {
        let outsiders = component
            .iter()
            .filter(|member| !ratchet.scc_members.contains(member.as_str()))
            .cloned()
            .collect::<Vec<_>>();
        if !outsiders.is_empty() {
            passed = false;
            report.push_str(&format!(
                "  FAIL cycle membership: component [{}] contains unlisted module(s) [{}]\n",
                component.join(", "),
                outsiders.join(", ")
            ));
        }
    }
    if let Some(rule) = &policy.settlement_vocabulary {
        let settlement_items: BTreeSet<&str> = rule
            .items
            .iter()
            .chain(&rule.settling_items)
            .map(String::as_str)
            .collect();
        for crate_name in &rule.forbidden_crates {
            let found = counts.settlement_lines.get(crate_name);
            if let Some(found) = found.filter(|found| {
                found
                    .iter()
                    .any(|(_, _, item)| settlement_items.contains(item.as_str()))
            }) {
                passed = false;
                let forbidden = found
                    .iter()
                    .filter(|(_, _, item)| settlement_items.contains(item.as_str()))
                    .collect::<Vec<_>>();
                report.push_str(&format!(
                    "  FAIL settlement vocabulary: {crate_name} names {} forbidden item(s)\n",
                    forbidden.len()
                ));
                for (file, line, item) in forbidden {
                    report.push_str(&format!("    {file}:{line} {item}\n"));
                }
            }
        }
        for exception in &rule.checker_exceptions {
            report.push_str(&format!(
                "  temporary certificate-checker exception: {} ({})\n",
                exception.item, exception.ticket
            ));
        }
        let found = counts
            .settlement_ratchet_lines
            .iter()
            .filter(|(crate_name, _)| {
                rule.ratchet_crate == "*" || *crate_name == &rule.ratchet_crate
            })
            .flat_map(|(_, lines)| lines.iter())
            .filter(|(_, _, item)| item == &rule.ratchet_item)
            .count();
        if found > rule.max_lines {
            passed = false;
            report.push_str(&format!(
                "  FAIL settlement vocabulary ratchet: {} names {} on {found} lines above maximum {}\n",
                rule.ratchet_crate, rule.ratchet_item, rule.max_lines
            ));
        } else if found < rule.max_lines {
            report.push_str(&format!(
                "  settlement vocabulary ratchet: {} names {} on {found} lines below maximum {}; lower `max_lines` in {plan_name}\n",
                rule.ratchet_crate, rule.ratchet_item, rule.max_lines
            ));
        }
    }
    if let Some(items_path) = &policy.items {
        let table_path = root.join(items_path);
        let table_text =
            fs::read_to_string(&table_path).map_err(|error| Error::io(&table_path, error))?;
        let table: Table = toml::from_str(&table_text)
            .map_err(|error| Error::new(Code::LayeringPolicy, format!("{items_path}: {error}")))?;
        for problem in widened_problems(root, &policy, &table)? {
            passed = false;
            report.push_str(&format!("  FAIL {items_path}: {problem}\n"));
        }
        report.push_str(&item_report(
            &counts.items,
            &table,
            ratchet,
            items_path,
            &plan_name,
            &mut passed,
        ));
    }
    if let Some(inventory) = &policy.consumers {
        match policy.consumer_crate.as_deref() {
            Some(crate_name) => {
                for problem in consumer_problems(root, inventory, crate_name)? {
                    passed = false;
                    report.push_str(&format!("  FAIL {inventory}: {problem}\n"));
                }
            }
            None => {
                passed = false;
                report.push_str(&format!(
                    "  FAIL {inventory}: plan must name consumer_crate\n"
                ));
            }
        }
    }
    for problem in mirrored_problems(root, &policy)? {
        passed = false;
        report.push_str(&format!("  FAIL mirrored module: {problem}\n"));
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

/// ADR-039 criterion 3's guards, for a plan that names its packages.
#[implements("FR-059-AC-25")]
fn outside_problems(root: &Path, policy: &Policy) -> Result<Vec<String>> {
    if policy.source == "fsl-replay/src" {
        if policy.consumer_crate.as_deref() != Some("fsl-replay") {
            return Err(Error::new(
                Code::LayeringPolicy,
                "a replay facade plan must register consumer_crate = fsl-replay",
            ));
        }
        let layering = arch_lint::layering::Policy::load(root)?;
        return widened_items::check_replay_boundary(root, &|package, target, kind| {
            layering
                .permits_dependency(package, target, kind)
                .map_err(|error| error.to_string())
        })
        .map_err(|error| Error::new(Code::LayeringPolicy, error));
    }
    let Some(facade) = policy
        .consumer_crate
        .as_deref()
        .filter(|_| policy.crates.iter().any(|krate| krate.package.is_some()))
    else {
        return Ok(Vec::new());
    };
    widened_items::check_outside_dependencies(root, facade)
        .map_err(|error| Error::new(Code::LayeringPolicy, error))
}

/// Measured widened rows remain independent of dependency registration.
#[implements("FR-059-AC-25")]
fn widened_problems(root: &Path, policy: &Policy, table: &Table) -> Result<Vec<String>> {
    let ranks: BTreeMap<String, u8> = policy
        .crates
        .iter()
        .filter_map(|krate| Some((krate.package.clone()?, krate.rank)))
        .collect();
    let Some(facade) = policy
        .consumer_crate
        .as_deref()
        .filter(|_| !ranks.is_empty())
    else {
        return Ok(Vec::new());
    };
    let rows: Vec<WidenedRow> = table
        .item
        .iter()
        .filter_map(|entry| {
            Some(WidenedRow {
                item: entry.item.clone(),
                caller: entry.widened.clone()?,
                also_called_by: entry.also_called_by.clone(),
            })
        })
        .collect();
    let facade_ranks = policy
        .crates
        .iter()
        .flat_map(|krate| {
            krate
                .paths
                .iter()
                .map(|path| (path.split("::").map(str::to_owned).collect(), krate.rank))
        })
        .collect();
    let mut preserved = Vec::new();
    for entry in &table.item {
        if let Some(evidence) = &entry.preexisting_public {
            if entry.widened.is_some() || entry.test_support.is_some()
                || !entry.class.is_empty() || !entry.held_by.is_empty()
            {
                return Err(Error::new(Code::LayeringPolicy,
                    format!("{}: preexisting_public cannot also classify another crossing", entry.item)));
            }
            preserved.push((entry.item.as_str(), evidence));
        }
    }
    let mut problems = widened_items::check_widened(root, facade, &ranks, &facade_ranks, &rows, &preserved)
        .map_err(|error| Error::new(Code::LayeringPolicy, error))?;
    let support_items: Vec<&str> = table
        .item
        .iter()
        .filter(|entry| entry.test_support.is_some())
        .map(|entry| entry.item.as_str())
        .collect();
    problems.extend(
        arch_lint::test_support_items::inventory(root, facade, &support_items)
            .map_err(|error| Error::new(Code::LayeringPolicy, error))?,
    );
    for entry in &table.item {
        if let Some(support) = &entry.test_support {
            if entry.widened.is_some() || !entry.class.is_empty() || !entry.held_by.is_empty() {
                problems.push(format!(
                    "{}: test_support cannot also classify a crossing or widening",
                    entry.item
                ));
            }
            problems.extend(
                arch_lint::test_support_items::check(root, facade, &entry.item, support)
                    .map_err(|error| Error::new(Code::LayeringPolicy, error))?,
            );
        }
    }
    Ok(problems)
}

fn load_policy(root: &Path, plan_path: &Path) -> Result<Policy> {
    let path = if plan_path.is_absolute() {
        plan_path.to_path_buf()
    } else {
        root.join(plan_path)
    };
    let data = fs::read_to_string(&path).map_err(|error| Error::io(&path, error))?;
    toml::from_str(&data).map_err(|error| {
        Error::new(
            Code::LayeringPolicy,
            format!("{}: {error}", plan_path.display()),
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    const DATA: &str = "spec/architecture/replay-split.toml";
    const CONSUMERS: &str = "spec/architecture/replay-path-consumers.txt";
    const ITEMS: &str = "spec/architecture/replay-split-items.toml";
    const SRC: &str = "fsl-replay/src";

    #[test]
    #[trace("FR-059-AC-25")]
    fn test_support_rows_are_typed_and_unknown_fields_fail_closed() {
        let row = "[[item]]\nitem = \"fsl_replay_clause::test_support::undefined_finite_kernel_report\"\ntest_support = { scenario = \"undefined-finite-kernel-report\", callers = [] }\n";
        let table: Table = toml::from_str(row).unwrap();
        assert!(table.item[0].test_support.is_some());
        assert!(table.item[0].widened.is_none());
        assert!(table.item[0].class.is_empty());
        assert!(toml::from_str::<Table>(&format!("{row}ignored_allowance = true\n")).is_err());
        assert!(toml::from_str::<Table>(
            &row.replace("callers = []", "callers = [], allow = true")
        )
        .is_err());
    }

    fn run(root: &Path) -> Result<(String, bool)> {
        super::run(root, Path::new(DATA))
    }

    fn write(root: &Path, relative: &str, contents: &str) {
        let path = root.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    const POLICY: &str = r#"
source = "fsl-replay/src"
consumers = "spec/architecture/replay-path-consumers.txt"
consumer_crate = "fsl-replay"
items = "spec/architecture/replay-split-items.toml"

[ratchet]
upward = 0
sideways = 0
scc_modules = 1
scc_members = ["low", "high"]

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

[[crates]]
name = "peak"
rank = 2
paths = ["top"]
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
        write(dir.path(), "fsl-replay/src/top.rs", "pub struct Peak;\n");
        write(dir.path(), "fsl-replay/src/split.rs", "");
        write(dir.path(), "fsl-replay/src/split/down.rs", "");
        write(dir.path(), "fsl-replay/src/split/up.rs", "");
        for (path, text) in files {
            write(dir.path(), &format!("fsl-replay/src/{path}"), text);
        }
        register_replay_boundary(dir.path());
        write(dir.path(), CONSUMERS, "# inventory\nCargo.toml\n");
        write(dir.path(), ITEMS, "item = []\n");
        dir
    }

    fn set_cycle_members(dir: &tempfile::TempDir, limit: usize, members: &[&str]) {
        let mut policy = fs::read_to_string(dir.path().join(DATA)).unwrap();
        policy = policy.replace("upward = 0", "upward = 1");
        policy = policy.replace("scc_modules = 1", &format!("scc_modules = {limit}"));
        policy = policy.replace(
            "scc_members = [\"low\", \"high\"]",
            &format!("scc_members = {members:?}"),
        );
        write(dir.path(), DATA, &policy);
    }

    fn register_replay_boundary(root: &Path) {
        let names = [
            "fsl-replay",
            "fsl-replay-base",
            "fsl-engine-arms",
            "fsl-engine-explicit",
            "fsl-engine-kernel",
            "fsl-engine-plan",
            "fsl-engine-probabilistic",
            "fsl-engine-protocol",
            "fsl-engine-statistical",
            "fsl-engine-zone",
        ];
        write(
            root,
            "Cargo.toml",
            &format!("[workspace]\nmembers = {names:?}\n"),
        );
        let mut policy = "version = 1\nexternal = []\ngoverned_prefixes = [\"fsl-\"]\n".to_owned();
        for name in names {
            write(
                root,
                &format!("{name}/Cargo.toml"),
                &format!("[package]\nname = {name:?}\n"),
            );
            if name != "fsl-replay" {
                write(root, &format!("{name}/src/lib.rs"), "");
            }
            let normal = if name.starts_with("fsl-engine-") {
                vec!["fsl-replay-base"]
            } else {
                Vec::new()
            };
            policy.push_str(&format!("[[packages]]\nname = {name:?}\nlayer = \"6\"\ncore = false\nnormal = {normal:?}\ndev = []\nbuild = []\n"));
        }
        write(root, "spec/architecture/layering.toml", &policy);
    }

    /// `run` itself applies the widened guards to a plan that names packages,
    /// and does not read a `widened` row as a crossing item.
    #[test]
    #[trace("FR-059-AC-25")]
    fn a_plan_that_names_packages_runs_the_widened_guards() {
        let dir = fixture(&[]);
        let policy = POLICY.replace(
            "name = \"low\"",
            "name = \"low\"\npackage = \"fsl-replay-base\"",
        );
        write(dir.path(), DATA, &policy);
        write(
            dir.path(),
            "fsl-replay-base/src/lib.rs",
            "#[doc(hidden)]\npub fn widened() {}\n",
        );

        let (report, passed) = run(dir.path()).unwrap();
        assert!(!passed, "{report}");
        assert!(report.contains("has no `widened` row"), "{report}");

        write(
            dir.path(),
            ITEMS,
            "[[item]]\nitem = \"fsl_replay_base::widened\"\nwidened = \"fsl-replay-engine\"\n",
        );
        let (report, passed) = run(dir.path()).unwrap();
        assert!(!passed, "{report}");
        assert!(report.contains("no caller in the higher crate"), "{report}");
        assert!(!report.contains("unknown class"), "{report}");
        assert!(report.contains("no longer cross: 0"), "{report}");
    }

    #[test]
    #[trace("FR-059-AC-25", "FR-059-AC-15")]
    fn the_replay_boundary_requires_all_engines_and_checks_base_kinds_without_items() {
        let dir = fixture(&[]);
        let policy = POLICY
            .replace("items = \"spec/architecture/replay-split-items.toml\"", "")
            .replace(
                "name = \"low\"",
                "name = \"low\"\npackage = \"fsl-replay-base\"",
            );
        write(dir.path(), DATA, &policy);
        fs::remove_file(dir.path().join(ITEMS)).unwrap();
        for section in ["dependencies", "dev-dependencies", "build-dependencies"] {
            write(dir.path(), "fsl-engine-statistical/Cargo.toml", &format!("[package]\nname = \"fsl-engine-statistical\"\n[{section}]\nfsl-replay-base = {{}}\n"));
            let (report, passed) = run(dir.path()).unwrap();
            if section == "build-dependencies" {
                assert!(!passed, "{report}");
                assert!(
                    report.contains("build at fsl-engine-statistical/Cargo.toml"),
                    "{report}"
                );
            } else {
                assert!(passed, "{report}");
            }
        }
        write(
            dir.path(),
            "fsl-engine-statistical/Cargo.toml",
            "[package]\nname = \"fsl-engine-statistical\"\n[dependencies]\nfsl-replay = {}\n",
        );
        let (report, passed) = run(dir.path()).unwrap();
        assert!(!passed, "{report}");
        assert!(
            report.contains("fsl-engine-statistical -> fsl-replay: forbidden normal dependency"),
            "{report}"
        );
        write(
            dir.path(),
            "fsl-engine-statistical/Cargo.toml",
            "[package]\nname = \"fsl-engine-statistical\"\n",
        );
        write(dir.path(), "fsl-engine-probabilistic/Cargo.toml", "[package]\nname = \"fsl-engine-probabilistic\"\n[features]\ndefault = [\"test-support\"]\ntest-support = []\n");
        let (report, passed) = run(dir.path()).unwrap();
        assert!(!passed, "{report}");
        assert!(
            report.contains(
                "declared production feature path enables fsl-engine-probabilistic/test-support"
            ),
            "{report}"
        );
        fs::remove_file(dir.path().join("fsl-engine-zone/src/lib.rs")).unwrap();
        let (report, passed) = run(dir.path()).unwrap();
        assert!(!passed, "{report}");
        assert!(
            report.contains("required source root for fsl-engine-zone"),
            "{report}"
        );
        write(
            dir.path(),
            DATA,
            &policy.replace("consumer_crate = \"fsl-replay\"", ""),
        );
        let error = run(dir.path()).unwrap_err();
        assert!(
            error.to_string().contains("must register consumer_crate"),
            "{error}"
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn a_plan_resolves_facade_callers_by_longest_item_prefix() {
        let dir = fixture(&[(
            "high.rs",
            "pub struct Top; fn read() { fsl_replay_base::widened(); }",
        )]);
        let policy = POLICY.replace(
            "name = \"low\"",
            "name = \"low\"\npackage = \"fsl-replay-base\"",
        );
        write(dir.path(), DATA, &policy);
        write(
            dir.path(),
            "Cargo.toml",
            "[workspace]\nmembers = [\"fsl-replay\", \"fsl-replay-base\"]\n",
        );
        for name in ["fsl-replay", "fsl-replay-base"] {
            write(
                dir.path(),
                &format!("{name}/Cargo.toml"),
                &format!("[package]\nname = \"{name}\"\n"),
            );
        }
        write(
            dir.path(),
            "fsl-replay-base/src/lib.rs",
            "#[doc(hidden)] pub fn widened() {}",
        );
        let table: Table = toml::from_str(
            "[[item]]\nitem = \"fsl_replay_base::widened\"\nwidened = \"fsl-replay\"\n",
        )
        .unwrap();
        let loaded = load_policy(dir.path(), Path::new(DATA)).unwrap();
        assert_eq!(
            widened_problems(dir.path(), &loaded, &table).unwrap(),
            Vec::<String>::new()
        );

        // An item-specific base prefix wins over its higher parent, including
        // when only the base package (not the parent) has been extracted.
        let policy = policy.replace("paths = [\"low\",", "paths = [\"low\", \"high::read\",");
        write(dir.path(), DATA, &policy);
        let loaded = load_policy(dir.path(), Path::new(DATA)).unwrap();
        assert_eq!(
            widened_problems(dir.path(), &loaded, &table).unwrap(),
            ["fsl_replay_base::widened: no caller in the higher crate fsl-replay; remove the widening"]
        );
    }

    #[test]
    #[trace("FR-059-AC-19")]
    fn an_explicit_plan_path_selects_the_plan_being_checked() {
        let dir = fixture(&[("low.rs", "use crate::high::Top;\npub struct Item;\n")]);
        let alternate = "spec/architecture/alternate-split.toml";
        write(dir.path(), alternate, POLICY);
        let (report, passed) = super::run(dir.path(), Path::new(alternate)).unwrap();
        assert!(!passed, "{report}");
        assert!(
            report.contains("FAIL upward: 1 above ratchet 0"),
            "{report}"
        );
        assert!(report.contains(alternate), "{report}");
    }

    #[test]
    #[trace("FR-059-AC-24")]
    fn a_mirrored_module_outside_its_listed_owners_fails_the_run() {
        let dir = fixture(&[]);
        let table = |owner: &str| {
            format!(
                "{POLICY}\n[[mirrored_modules]]\nname = \"split\"\nowners = [\n  {{ crate = \"low\", role = \"engine\" }},\n  {{ crate = \"{owner}\", role = \"adapter\" }},\n]\n"
            )
        };
        write(dir.path(), DATA, &table("high"));
        let (report, passed) = run(dir.path()).unwrap();
        assert!(passed, "{report}");

        // `split::up` is planned for `high`, which this table does not list.
        write(dir.path(), DATA, &table("side"));
        let (report, passed) = run(dir.path()).unwrap();
        assert!(!passed, "{report}");
        assert!(report.contains("split::up is planned for high"), "{report}");

        // Another crate root holds a module of the name.
        write(dir.path(), DATA, &table("high"));
        write(dir.path(), "fsl-eval/src/split.rs", "");
        let (report, passed) = run(dir.path()).unwrap();
        assert!(!passed, "{report}");
        assert!(
            report.contains("fsl-eval/src holds a module split"),
            "{report}"
        );

        // Naming that root as an owner's source admits it.
        write(
            dir.path(),
            DATA,
            &table("high").replace(
                "role = \"adapter\" },\n]",
                "role = \"adapter\" },\n  { crate = \"fsl-eval\", role = \"replay\", source = \"fsl-eval/src\" },\n]",
            ),
        );
        let (report, passed) = run(dir.path()).unwrap();
        assert!(passed, "{report}");
    }

    #[test]
    #[trace("FR-059-AC-23")]
    fn settlement_vocabulary_blocks_engine_names_and_ratchets_adapter_names() {
        let dir = fixture(&[(
            "high.rs",
            "use crate::low::Item;\nuse crate::low::{TerminalValue, ResultLabel, SettlementBasis, Certification};\npub use crate::low::settle_zone_check;\nuse crate::low::settle_zone_check as settle_alias;\nstruct Item;\nfn decide(value: Item) -> Item { value }\nfn settle_zone_check() {}\nimpl Item { fn settle_zone_check(&self) {} }\nfn settle_user() { settle_zone_check(); }\nfn alias_user() { settle_alias(); }\nfn method_user(value: Item) { value.settle_zone_check(); }\nfn forbidden_types(_: TerminalValue, _: ResultLabel, _: SettlementBasis, _: Certification) {}\nfn forbidden_method(value: Item) { value.Certification(); }\n",
        )]);
        let mut policy = fs::read_to_string(dir.path().join(DATA)).unwrap();
        policy.push_str(
            "\n[settlement_vocabulary]\nitems = [\"Item\", \"TerminalValue\", \"ResultLabel\", \"SettlementBasis\", \"Certification\"]\nsettling_items = [\"settle_zone_check\", \"TerminalValue\", \"ResultLabel\", \"SettlementBasis\", \"Certification\"]\nforbidden_crates = [\"high\"]\nratchet_crate = \"low\"\nratchet_item = \"Item\"\nmax_lines = 0\n",
        );
        write(dir.path(), DATA, &policy);
        let (report, passed) = run(dir.path()).unwrap();
        assert!(
            !passed
                && report.contains("FAIL settlement vocabulary: high names")
                && report.contains("high.rs:3 settle_zone_check")
                && report.contains("high.rs:4 settle_zone_check")
                && report.contains("high.rs:11 settle_zone_check")
                && report.contains("high.rs:2 TerminalValue")
                && report.contains("high.rs:2 ResultLabel")
                && report.contains("high.rs:2 SettlementBasis")
                && report.contains("high.rs:2 Certification")
                && report.contains("high.rs:13 Certification"),
            "{report}"
        );

        write(dir.path(), "fsl-replay/src/high.rs", "pub struct Top;\n");
        write(
            dir.path(),
            "fsl-replay/src/low.rs",
            "pub struct Item;\npub fn settle_zone_check() {}\nfn label(value: Item) -> Item { value }\n",
        );
        let (report, passed) = run(dir.path()).unwrap();
        assert!(
            !passed && report.contains("low names Item on 2 lines above maximum 0"),
            "{report}"
        );
    }

    #[test]
    #[trace("FR-059-AC-23")]
    fn settlement_vocabulary_reports_named_checker_exception() {
        let dir = fixture(&[
            ("low.rs", "pub struct Item;\n"),
            ("plan_search.rs", "pub mod certificate;\n"),
            ("plan_search/certificate.rs", "pub fn check() {}\n"),
        ]);
        write(
            dir.path(),
            "fsl-replay/src/lib.rs",
            "pub mod low;\npub mod high;\npub mod side;\npub mod split;\npub mod top;\npub mod plan_search;\npub use low::Item;\n",
        );
        let mut policy = fs::read_to_string(dir.path().join(DATA)).unwrap();
        policy = policy.replace(
            "paths = [\"high\", \"split::up\"]",
            "paths = [\"high\", \"split::up\", \"plan_search\"]",
        );
        policy.push_str(
            "\n[settlement_vocabulary]\nitems = [\"Item\"]\nforbidden_crates = [\"high\"]\nratchet_crate = \"low\"\nratchet_item = \"Item\"\nmax_lines = 1\n\n[[settlement_vocabulary.checker_exceptions]]\nitem = \"plan_search::certificate::check\"\nticket = \"QSL-4411\"\n",
        );
        write(dir.path(), DATA, &policy);
        let (report, passed) = run(dir.path()).unwrap();
        assert!(passed, "{report}");
        assert!(
            report.contains(
                "temporary certificate-checker exception: plan_search::certificate::check (QSL-4411)"
            ),
            "{report}"
        );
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
    fn a_bare_child_path_resolves_to_the_child_module() {
        let dir = fixture(&[
            ("split.rs", "fn f() { up::thing(); }\n"),
            ("split/up.rs", "pub fn thing() {}\n"),
        ]);
        let found = counts(&dir);
        assert_eq!(found.upward.len(), 1, "{:?}", found.upward);
        assert!(found.upward[0].contains("split.rs"), "{:?}", found.upward);
    }

    #[test]
    fn a_bare_child_use_resolves_to_the_child_module() {
        let dir = fixture(&[
            ("split.rs", "use up::Thing;\n"),
            ("split/up.rs", "pub struct Thing;\n"),
        ]);
        let found = counts(&dir);
        assert_eq!(found.upward.len(), 1, "{:?}", found.upward);
    }

    #[test]
    fn a_pub_use_through_the_parent_resolves_to_the_defining_module() {
        let dir = fixture(&[
            ("split.rs", "pub use up::Thing;\n"),
            ("split/up.rs", "pub struct Thing;\n"),
            ("split/down.rs", "use crate::split::Thing;\n"),
        ]);
        let found = counts(&dir);
        assert!(
            found
                .upward
                .iter()
                .any(|pair| pair.contains("split/down.rs")),
            "{:?}",
            found.upward
        );
    }

    #[test]
    fn a_root_re_export_that_names_a_child_through_a_parent_resolves() {
        let dir = fixture(&[
            (
                "lib.rs",
                "pub mod low;\npub mod high;\npub mod split;\npub use low::Item;\npub use split::Thing;\n",
            ),
            ("split.rs", "pub use up::Thing;\n"),
            ("split/up.rs", "pub struct Thing;\n"),
            ("low.rs", "use crate::Thing;\npub struct Item;\n"),
        ]);
        let found = counts(&dir);
        assert!(
            found.upward.iter().any(|pair| pair.contains("low.rs")),
            "{:?}",
            found.upward
        );
    }

    #[test]
    fn a_function_re_export_does_not_rename_a_module_in_the_middle_of_a_path() {
        let dir = fixture(&[
            ("side.rs", "pub fn up() {}\n"),
            ("split.rs", "pub use crate::side::up;\n"),
            ("split/up.rs", "pub struct Thing;\n"),
            ("split/down.rs", "use crate::split::up::Thing;\n"),
        ]);
        let found = counts(&dir);
        let from_down: Vec<&String> = found
            .upward
            .iter()
            .filter(|pair| pair.contains("split/down.rs"))
            .collect();
        assert_eq!(from_down.len(), 1, "{:?}", found.upward);
        assert!(
            from_down[0].contains("split::up::Thing") && from_down[0].contains("(high)"),
            "{from_down:?}"
        );
    }

    #[test]
    fn a_block_scoped_alias_of_an_outside_path_wins_over_a_child_module() {
        let dir = fixture(&[
            (
                "split.rs",
                "fn f() { use std::fmt as up; let _: Option<up::Error> = None; }\n",
            ),
            ("split/up.rs", "pub struct Error;\n"),
        ]);
        let found = counts(&dir);
        assert!(
            !found.upward.iter().any(|pair| pair.contains("split.rs")),
            "{:?}",
            found.upward
        );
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
        let (report, passed) = run(dir.path()).unwrap();
        assert!(
            !passed && report.contains("high::Top (low -> high) is not classified"),
            "{report}"
        );
        write(
            dir.path(),
            ITEMS,
            "[[item]]\nitem = \"high::Top\"\nclass = \"move-down\"\n",
        );
        let (report, passed) = run(dir.path()).unwrap();
        assert!(passed, "{report}");
        write(
            dir.path(),
            ITEMS,
            "[[item]]\nitem = \"high::Top\"\nclass = \"bogus\"\n",
        );
        let (report, passed) = run(dir.path()).unwrap();
        assert!(
            !passed && report.contains("unknown class bogus"),
            "{report}"
        );
    }

    #[test]
    fn items_named_through_an_imported_module_are_counted_and_the_module_is_not() {
        let dir = fixture(&[
            (
                "low.rs",
                "use crate::high::{self};\nfn f(x: high::Top) -> &'static str {\n    match x {\n        high::Top::A => \"a\",\n        high::Top::B => \"b\",\n    }\n}\npub struct Item;\n",
            ),
            (
                "split/down.rs",
                "use crate::high;\nfn g() -> high::Made { high::make() }\n",
            ),
        ]);
        let found = counts(&dir);
        let names: Vec<&str> = found.items.iter().map(|item| item.item.as_str()).collect();
        assert_eq!(
            names,
            ["high::Made", "high::Top", "high::make"],
            "{names:?}"
        );
    }

    #[test]
    fn a_visibility_scope_is_not_a_reference() {
        let dir = fixture(&[(
            "low.rs",
            "pub(super) fn f() {}\npub(in crate::high) fn g() {}\npub struct Item;\n",
        )]);
        assert!(counts(&dir).items.is_empty());
    }

    #[test]
    fn a_type_is_data_when_its_fields_stay_at_or_below_its_crate() {
        // `Top` (high, rank 1) is used by `low`; its field `Inner` is also in
        // high and moves with it; `Side` (rank 1) is not above `Top`.
        let dir = fixture(&[
            ("low.rs", "use crate::high::Top;\npub struct Item;\n"),
            (
                "high.rs",
                "use crate::side::Side;\npub struct Top { a: Inner, b: Side, c: Vec<u8> }\npub struct Inner(u8);\n",
            ),
        ]);
        let found = counts(&dir);
        let top = found.items.iter().find(|i| i.item == "high::Top").unwrap();
        let derived = top.derived.as_ref().expect("a definition is found");
        assert_eq!(derived.class(), "move-down");
        assert!(derived.pulls_up.is_empty());
        assert_eq!(
            derived.carries,
            ["high::Inner", "side::Side"],
            "{derived:?}"
        );
    }

    #[test]
    fn a_field_in_a_higher_crate_makes_the_type_an_inversion() {
        let dir = fixture(&[
            ("low.rs", "use crate::side::Side;\npub struct Item;\n"),
            ("side.rs", "use crate::top::Peak;\npub struct Side(Peak);\n"),
        ]);
        let found = counts(&dir);
        let side = found.items.iter().find(|i| i.item == "side::Side").unwrap();
        let derived = side.derived.as_ref().unwrap();
        assert_eq!(derived.class(), "invert");
        assert_eq!(derived.pulls_up, ["top::Peak"]);

        let mut data = fs::read_to_string(dir.path().join(DATA)).unwrap();
        data = data.replace("upward = 0", "upward = 1");
        write(dir.path(), DATA, &data);
        write(
            dir.path(),
            ITEMS,
            "[[item]]\nitem = \"side::Side\"\nclass = \"move-down\"\n",
        );
        let (report, passed) = run(dir.path()).unwrap();
        assert!(
            !passed && report.contains("is move-down but its fields say invert"),
            "{report}"
        );
    }

    #[test]
    fn a_table_class_the_fields_contradict_fails_the_run() {
        let dir = fixture(&[
            ("low.rs", "use crate::high::Top;\npub struct Item;\n"),
            ("high.rs", "pub struct Top(u8);\n"),
        ]);
        let mut data = fs::read_to_string(dir.path().join(DATA)).unwrap();
        data = data.replace("upward = 0", "upward = 1\nitems_upward = 1");
        write(dir.path(), DATA, &data);
        write(
            dir.path(),
            ITEMS,
            "[[item]]\nitem = \"high::Top\"\nclass = \"invert\"\n",
        );
        let (report, passed) = run(dir.path()).unwrap();
        assert!(
            !passed && report.contains("is invert but its fields say move-down"),
            "{report}"
        );
        write(
            dir.path(),
            ITEMS,
            "[[item]]\nitem = \"high::Top\"\nclass = \"move-down\"\n",
        );
        let (report, passed) = run(dir.path()).unwrap();
        assert!(passed, "{report}");
    }

    #[test]
    fn an_item_count_above_the_item_ratchet_fails_the_run() {
        let dir = fixture(&[("low.rs", "use crate::high::Top;\npub struct Item;\n")]);
        let mut data = fs::read_to_string(dir.path().join(DATA)).unwrap();
        data = data.replace("upward = 0", "upward = 1\nitems_upward = 0");
        write(dir.path(), DATA, &data);
        write(
            dir.path(),
            ITEMS,
            "[[item]]\nitem = \"high::Top\"\nclass = \"move-down\"\n",
        );
        let (report, passed) = run(dir.path()).unwrap();
        assert!(
            !passed && report.contains("FAIL item upward: 1 above ratchet 0"),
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
    #[trace("FR-059-AC-19")]
    fn cycle_membership_rejects_a_same_size_replacement() {
        let dir = fixture(&[
            ("low.rs", "use crate::side::Side;\npub struct Item;\n"),
            ("side.rs", "use crate::low::Item;\npub struct Side;\n"),
        ]);
        set_cycle_members(&dir, 2, &["low", "high"]);

        let (report, passed) = run(dir.path()).unwrap();
        assert!(!passed, "{report}");
        assert!(report.contains("largest cycle: 2 modules"), "{report}");
        assert!(
            report.contains(
                "FAIL cycle membership: component [low, side] contains unlisted module(s) [side]"
            ),
            "{report}"
        );
    }

    #[test]
    #[trace("FR-059-AC-19")]
    fn cycle_membership_rejects_a_smaller_new_component_with_an_outsider() {
        let dir = fixture(&[
            ("side.rs", "use crate::top::Peak;\npub struct Side(Peak);\n"),
            ("top.rs", "use crate::side::Side;\npub struct Peak(Side);\n"),
        ]);
        set_cycle_members(&dir, 4, &["low", "high", "split", "top"]);

        let (report, passed) = run(dir.path()).unwrap();
        assert!(!passed, "{report}");
        assert!(report.contains("largest cycle: 2 modules"), "{report}");
        assert!(
            report.contains(
                "FAIL cycle membership: component [side, top] contains unlisted module(s) [side]"
            ),
            "{report}"
        );
    }

    #[test]
    #[trace("FR-059-AC-19")]
    fn cycle_membership_allows_a_shrunk_subset() {
        let dir = fixture(&[
            ("low.rs", "use crate::high::Top;\npub struct Item;\n"),
            ("high.rs", "use crate::low::Item;\npub struct Top;\n"),
        ]);
        set_cycle_members(&dir, 3, &["low", "high", "side"]);
        write(
            dir.path(),
            ITEMS,
            "[[item]]\nitem = \"high::Top\"\nclass = \"move-down\"\n",
        );

        let (report, passed) = run(dir.path()).unwrap();
        assert!(passed, "{report}");
        assert!(report.contains("largest cycle: 2 modules"), "{report}");
        assert!(
            report.contains("cycle modules: 2 is below ratchet 3"),
            "{report}"
        );
    }

    #[test]
    #[trace("FR-059-AC-19")]
    fn cycle_membership_fails_closed_without_a_member_table() {
        let dir = fixture(&[
            ("low.rs", "use crate::high::Top;\npub struct Item;\n"),
            ("high.rs", "use crate::low::Item;\npub struct Top;\n"),
        ]);
        let policy = fs::read_to_string(dir.path().join(DATA)).unwrap();
        write(
            dir.path(),
            DATA,
            &policy.replace("scc_members = [\"low\", \"high\"]\n", ""),
        );

        let (report, passed) = run(dir.path()).unwrap();
        assert!(!passed, "{report}");
        assert!(
            report.contains("FAIL cycle membership: component [high, low] contains unlisted module(s) [high, low]"),
            "{report}"
        );
    }

    #[test]
    #[trace("FR-059-AC-19")]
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
    #[trace("FR-059-AC-24")]
    fn a_mirrored_module_in_a_planned_owner_root_is_allowed() {
        let dir = fixture(&[]);
        write(dir.path(), "fsl-engine-explicit/src/split.rs", "");
        write(dir.path(), "fsl-eval/src/split.rs", "");
        let data = format!(
            "{POLICY}\n[[crates]]\nname = \"fsl-engine-explicit\"\nrank = 1\npaths = []\n\
             \n[[mirrored_modules]]\nname = \"split\"\nowners = [\n\
             {{ crate = \"low\", role = \"engine\" }},\n\
             {{ crate = \"high\", role = \"adapter\" }},\n\
             {{ crate = \"fsl-engine-explicit\", role = \"engine\" }},\n]\n"
        );
        write(dir.path(), DATA, &data);
        let policy: Policy = toml::from_str(&data).expect("plan parses");
        let problems = mirrored_problems(dir.path(), &policy).expect("mirror scan runs");
        assert_eq!(
            problems,
            [
                "fsl-eval/src holds a module split; owners: low (engine), high (adapter), fsl-engine-explicit (engine)"
            ],
            "the planned package root is accepted while the unlisted root remains visible"
        );
    }

    #[test]
    #[trace("FR-059-AC-19")]
    fn a_lib_only_source_root_is_not_an_empty_file_set() {
        let root = tempfile::tempdir().unwrap();
        let source = root.path().join("fsl-package/src/lib.rs");
        fs::create_dir_all(source.parent().unwrap()).unwrap();
        fs::write(&source, "pub mod base;\n").unwrap();

        let sources = read_sources(&root.path().join("fsl-package/src")).unwrap();
        assert_eq!(sources.len(), 1);
        assert!(sources[0].module.is_empty());
    }

    #[test]
    fn an_upward_reference_above_the_ratchet_fails_the_run() {
        let dir = fixture(&[("low.rs", "use crate::high::Top;\npub struct Item;\n")]);
        let (report, passed) = run(dir.path()).unwrap();
        assert!(!passed, "{report}");
        assert!(
            report.contains("FAIL upward: 1 above ratchet 0"),
            "{report}"
        );
    }

    #[trace("FR-059-AC-19")]
    #[test]
    fn consumer_inventories_check_the_crate_named_by_the_plan() {
        let dir = fixture(&[]);
        write(dir.path(), "Cargo.toml", "members = [\"fsl-semantics\"]\n");
        write(dir.path(), CONSUMERS, "Cargo.toml\n");
        assert!(consumer_problems(dir.path(), CONSUMERS, "fsl-semantics")
            .unwrap()
            .is_empty());
    }

    #[test]
    fn a_stale_or_empty_consumer_inventory_fails_the_run() {
        let dir = fixture(&[]);
        write(dir.path(), "Cargo.toml", "members = []\n");
        let problems = consumer_problems(dir.path(), CONSUMERS, "fsl-replay").unwrap();
        assert_eq!(problems, vec!["Cargo.toml no longer names fsl-replay"]);
        write(dir.path(), CONSUMERS, "# only a comment\ngone.rs\n");
        assert_eq!(
            consumer_problems(dir.path(), CONSUMERS, "fsl-replay").unwrap(),
            vec!["gone.rs is missing"]
        );
        write(dir.path(), CONSUMERS, "# only a comment\n");
        assert_eq!(
            consumer_problems(dir.path(), CONSUMERS, "fsl-replay").unwrap(),
            vec!["the inventory lists no file"]
        );
    }
}
