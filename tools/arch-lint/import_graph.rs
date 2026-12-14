// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-068 TC-176/TC-262: resolve `model`'s real `use` edges
//! against `value`'s own re-export table, instead of trusting a textual scan
//! of `use` lines alone.
//!
//! TC-172's scan of `check` for edges into `value::expression` or
//! `checking` is retired: both modules are in the root crate,
//! which depends on `fsl-semantics`, so Cargo refuses either edge from
//! `check` and the scan could never fire.
//!
//! FR-068-CON-4 lets `value::mod.rs` go on re-exporting `check`'s
//! relocated types through its own flat aggregate (`pub use
//! crate::check::{...}`). That aggregate is exactly what makes a flat
//! `crate::value::X` import's *true* defining module invisible to a plain
//! grep for `crate::check` -- the coordinator's own framing in the PR #282
//! review that asked for this tool. A `use crate::value::DispatchTable;`
//! inside `model` never contains the substring `check` anywhere in its own
//! text, and it is exactly the hidden edge TC-176 step 5 requires catching
//! at the *resolved* level.
//!
//! This module closes that gap by reading
//! `fsl-semantics-value/src/value/mod.rs`'s own aggregate `use` block (`pub use
//! crate::check::{...}`) to build the name set that matters, then resolving
//! every `use` edge found under `fsl-semantics-model/src/model/` against it: a flat
//! `crate::value::Name` import whose `Name` is in that set resolves into
//! `crate::check` exactly as surely as a direct `crate::check::Name` import
//! would.
//!
//! **Scope of what this resolves.** This is a two-hop resolution (`use`
//! edge -> `value::mod.rs`'s own aggregate lines), matched to the one
//! concrete mechanism FR-068-CON-4 names, not a general name-resolution
//! engine: it does not follow a re-export chain through a third module.
//!
//! **`#[cfg(test)]` handling differs by which criterion is being checked
//! (owner ruling, PR #282 review, post-rebase).**
//! `model_check_edges` (TC-176/TC-262) does not evaluate `#[cfg]`
//! attributes at all: a `#[cfg(test)]`-gated `use` is scanned the same as an
//! unconditional one, which only ever makes the scan *stricter* than a build
//! would be, and is deliberate. `check_layer_edges` (TC-175/AC-6), by contrast,
//! excludes `#[cfg(test)]`-gated imports and items on purpose: AC-6's bound
//! constrains `check`'s *shipped* dependency graph, and a test-only import is
//! not part of it.
//!
//! **FR-068-AC-6's layer rule (`check_layer_edges`).** `check`'s shipped
//! imports are bounded by module and layer, not by item: any item of a
//! permitted module is allowed, and the number imported is never checked.
//! This covers every shipped `use` item at any depth, every inline
//! `crate::`/`super::`/`self::` path (including one inside a macro's
//! arguments), and every later path through a module a `use` binds, under
//! `fsl-semantics-check/src/check/`. A flat `crate::value::Name` aggregate import resolves to its
//! real submodule (failing regardless, since the rule requires the qualified
//! form), and a `super::`/`self::` path resolves relative to its own file.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::ops::ControlFlow;
use std::path::{Path, PathBuf};

use crate::walk::{self, Kind, UseLeafKind};
use ix_trace_rs::implements;
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::walk::has_cfg_test;

/// An I/O or parse error that prevented the source graph scan.
#[derive(Debug, thiserror::Error)]
pub enum ScanError {
    /// Reading or traversing a source file failed.
    #[error("io: {source} ({path})")]
    Io {
        /// The affected filesystem path.
        path: PathBuf,
        /// The underlying filesystem error.
        source: std::io::Error,
    },
    /// A source file was not valid Rust.
    #[error("source-parse-failed: {source} ({path})")]
    Parse {
        /// The malformed source path.
        path: PathBuf,
        /// The Rust parser error.
        source: syn::Error,
    },
}

type Result<T> = std::result::Result<T, ScanError>;

impl ScanError {
    fn io(path: &Path, source: std::io::Error) -> Self {
        Self::Io {
            path: path.to_path_buf(),
            source,
        }
    }
}

fn parse_file(workspace_root: &Path, relative: &str) -> Result<std::sync::Arc<syn::File>> {
    let path = workspace_root.join(relative);
    if let Some(parsed) = crate::workspace::shared_syntax_path(&path) {
        return parsed.map_err(|error| ScanError::Parse {
            path,
            source: syn::Error::new(proc_macro2::Span::call_site(), error.to_string()),
        });
    }
    let source = fs::read_to_string(&path).map_err(|source| ScanError::io(&path, source))?;
    syn::parse_file(&source)
        .map(std::sync::Arc::new)
        .map_err(|source| ScanError::Parse { path, source })
}

/// One resolved `use` edge found in a source file: the crate-absolute path
/// (segments, `crate` first when the source wrote it `crate`-rooted; kept
/// exactly as written otherwise) and the leaf name it binds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UseEdge {
    /// The file this edge was found in, relative to the workspace root.
    pub file: String,
    /// The full path's segments, in source order (e.g. `["crate", "value",
    /// "unit"]` for `use crate::value::unit::Dimension;`).
    pub path: Vec<String>,
    /// The bound name -- the imported item's own name, not a local rename
    /// (a `use a::b::C as D;` records `leaf: "C"`, the name that matters for
    /// resolving *what* it points at, not what it is called locally).
    pub leaf: String,
    /// Whether this edge came from a glob import (`use a::b::*;`), which
    /// binds no single named leaf; `leaf` is empty for a glob edge.
    pub is_glob: bool,
    /// Whether this edge is a `self` import (`use a::b::{self};`), which
    /// binds module `b` itself: `path` ends with `b` and `leaf` is `b`.
    pub is_self: bool,
    /// The local name this edge binds in its scope: the `as` rename if
    /// any, otherwise `leaf`. Empty for a glob edge.
    pub binding: String,
    /// 1-based source line the bound leaf (or the `*` token, for a glob)
    /// starts on -- FR-068-AC-6's layer rule names a failing edge's file,
    /// line and resolved module, so this edge type needs its own line, not
    /// only the enclosing `use` item's.
    pub line: usize,
}

impl UseEdge {
    /// The written path of what this edge binds: `path` followed by `leaf`
    /// for a named import, `path` alone for a glob or a `self` import (whose
    /// last `path` segment is already the bound module).
    fn bound_path(&self) -> Vec<String> {
        let mut bound = self.path.clone();
        if !self.is_glob && !self.is_self {
            bound.push(self.leaf.clone());
        }
        bound
    }
}

/// Flatten one `syn::UseTree` into zero or more [`UseEdge`]s, each with the
/// path segments above its leaf, reporting `leaf` as each branch's own
/// terminal name (its original ident, not its rename).
#[ix_trace_rs::string_edge]
#[implements("FR-356-AC-10")]
fn flatten_use_tree(tree: &syn::UseTree, file: &str, out: &mut Vec<UseEdge>) {
    for use_leaf in walk::use_leaves(tree) {
        let prefix: Vec<String> = use_leaf.prefix.iter().map(ToString::to_string).collect();
        let named = |ident: &syn::Ident, rename: Option<&syn::Ident>| {
            let written = ident.to_string();
            // `use a::b::self;` binds `b` itself under prefix `a`; the leaf
            // is the last prefix segment, not the literal "self".
            let is_self = written == "self";
            let leaf = if is_self {
                prefix.last().cloned().unwrap_or_default()
            } else {
                written
            };
            let binding = rename.map_or_else(|| leaf.clone(), ToString::to_string);
            UseEdge {
                file: file.to_owned(),
                path: prefix.clone(),
                leaf,
                is_glob: false,
                is_self,
                binding,
                line: ident.span().start().line,
            }
        };
        let edge = match use_leaf.kind {
            UseLeafKind::Name(use_name) => named(&use_name.ident, None),
            UseLeafKind::Rename(use_rename) => named(&use_rename.ident, Some(&use_rename.rename)),
            UseLeafKind::Glob(use_glob) => UseEdge {
                file: file.to_owned(),
                path: prefix.clone(),
                leaf: String::new(),
                is_glob: true,
                is_self: false,
                binding: String::new(),
                line: use_glob.star_token.span().start().line,
            },
        };
        out.push(edge);
    }
}

/// Every `use` edge declared at module (non-test, non-function-body) scope
/// in one already-parsed file. `#[cfg(test)]`-gated `use` items are
/// included deliberately (see this module's own doc, "Scope of what this
/// resolves"): excluding them would only ever make the scan more permissive
/// than the real risk, never less.
fn use_edges_in_file(parsed: &syn::File, file: &str) -> Vec<UseEdge> {
    let mut out = Vec::new();
    collect_use_edges(&parsed.items, file, &mut out);
    out
}

#[implements("FR-356-AC-10")]
fn collect_use_edges(items: &[syn::Item], file: &str, out: &mut Vec<UseEdge>) {
    struct Edges<'f, 'o> {
        file: &'f str,
        out: &'o mut Vec<UseEdge>,
    }
    impl<'a> walk::ModuleItems<'a> for Edges<'_, '_> {
        fn item(&mut self, item: &'a syn::Item) {
            if let syn::Item::Use(item_use) = item {
                flatten_use_tree(&item_use.tree, self.file, self.out);
            }
        }

        fn module(&mut self, module: &'a syn::ItemMod) -> bool {
            module.content.is_some()
        }

        fn exit_module(&mut self, _: &'a syn::ItemMod) {}
    }
    walk::module_items(items, &mut Edges { file, out });
}

/// The name set `fsl-semantics-value/src/value/mod.rs`'s own aggregate `use`
/// block establishes (see this module's own doc): every name a flat
/// `crate::value::Name` import can reach that really resolves into
/// `crate::check`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ValueReexports {
    /// Names `value::mod.rs`'s `pub use crate::check::{...};` block re-exports.
    pub check: BTreeSet<String>,
}

/// Read `fsl-semantics-value/src/value/mod.rs` and extract [`ValueReexports`] by
/// finding the one `use` item whose path starts `crate::check`.
#[ix_trace_rs::string_edge]
pub fn value_reexports(workspace_root: &Path) -> Result<ValueReexports> {
    let value_mod = format!("{VALUE_DIR}/mod.rs");
    let parsed = parse_file(workspace_root, &value_mod)?;
    let edges = use_edges_in_file(&parsed, &value_mod);
    let mut reexports = ValueReexports::default();
    for edge in &edges {
        if edge.is_glob {
            continue;
        }
        if let [first, second] = edge.path.as_slice() {
            if first == "crate" && second == "check" {
                reexports.check.insert(edge.leaf.clone());
            }
        }
    }
    Ok(reexports)
}

/// Every `.rs` file directly under `dir` (non-recursive: `check`'s and
/// `model`'s own submodule layouts are both flat, one file per module, so a
/// recursive walk is not needed and would only pick up unrelated sibling
/// trees if either module ever grew a nested one).
#[ix_trace_rs::string_edge]
fn files_in(workspace_root: &Path, dir: &str) -> Result<Vec<String>> {
    let full = workspace_root.join(dir);
    let mut files = Vec::new();
    let entries = fs::read_dir(&full).map_err(|source| ScanError::io(&full, source))?;
    for entry in entries {
        let entry = entry.map_err(|source| ScanError::io(&full, source))?;
        let path = entry.path();
        if path.extension().is_some_and(|extension| extension == "rs") {
            let relative = path.strip_prefix(workspace_root).unwrap_or(&path);
            files.push(relative.to_string_lossy().replace('\\', "/"));
        }
    }
    files.sort();
    Ok(files)
}

/// Whether `path` resolves, directly or through `value`'s flat aggregate,
/// into `crate::check`.
#[ix_trace_rs::string_edge]
fn resolves_into_check(path: &[String], leaf: &str, reexports: &ValueReexports) -> bool {
    let normalized = strip_leading_crate(path);
    match normalized {
        [first, ..] if first == "check" => true,
        [first] if first == "value" => reexports.check.contains(leaf),
        _ => false,
    }
}

#[ix_trace_rs::string_edge]
fn strip_leading_crate(path: &[String]) -> &[String] {
    match path.first().map(String::as_str) {
        Some(root) if root == "crate" || LAYER3_CRATES.contains(&root) => &path[1..],
        _ => path,
    }
}

// TC-172 (FR-068-AC-3) used to scan `check` here for an edge into
// `value::expression` or `checking`. Both are in the root crate, and Cargo
// gates crate direction: the root crate depends on `fsl-semantics`, so
// neither edge compiles from `check` (the scan is retired).

/// One resolved `model` -> `check` edge (TC-262/FR-074-AC-3, inverted from
/// TC-176/FR-068-AC-9, which this retires): which file it was found in, the
/// name it binds (`"*"` for a glob import whose own path resolves into
/// `check` -- a glob binds no single leaf, see [`UseEdge::is_glob`]), and
/// whether it was written directly against `crate::check` or reached
/// indirectly through `value`'s flat aggregate. After M-2 this edge set
/// SHALL be empty everywhere under `fsl-semantics-model/src/model/`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelCheckEdge {
    /// The file the edge was found in, relative to the workspace root.
    pub file: String,
    /// The bound leaf name, or `"*"` for a glob edge.
    pub leaf: String,
    /// `true` when the edge is a direct `crate::check::...` import; `false`
    /// when it is a flat `crate::value::Name` import that resolves into
    /// `check` only through `value`'s own aggregate re-export.
    pub direct: bool,
}

/// TC-262: every `use` edge under `fsl-semantics-model/src/model/` that resolves, directly or
/// through `value`'s flat aggregate, into `crate::check` -- including a
/// glob (`use crate::check::*;`) whose own path resolves into `check`.
/// `resolves_into_check` doesn't need `leaf` for that branch (it only
/// consults `leaf` for a flat `crate::value::Name` import), so a glob's
/// empty leaf resolves correctly without special-casing; only the *skip*
/// used to be the bug (PR #291 review finding 1: an earlier revision
/// skipped every glob edge outright before ever calling
/// `resolves_into_check`, so a `use crate::check::*;` planted under
/// `fsl-semantics-model/src/model/` passed `real_model_check_edge_is_empty` completely
/// undetected -- a genuine gate hole, not a false alarm; confirmed live
/// against the real tree and reverted, see
/// `glob_import_into_check_is_recorded_not_skipped` below for the pinned
/// fixture).
pub fn model_check_edges(workspace_root: &Path) -> Result<Vec<ModelCheckEdge>> {
    let reexports = value_reexports(workspace_root)?;
    let mut edges_found = Vec::new();
    for file in files_in(workspace_root, MODEL_DIR)? {
        let parsed = parse_file(workspace_root, &file)?;
        for edge in use_edges_in_file(&parsed, &file) {
            if resolves_into_check(&edge.path, &edge.leaf, &reexports) {
                let direct =
                    strip_leading_crate(&edge.path).first().map(String::as_str) == Some("check");
                let leaf = if edge.is_glob {
                    "*".to_string()
                } else {
                    edge.leaf.clone()
                };
                edges_found.push(ModelCheckEdge {
                    file: edge.file.clone(),
                    leaf,
                    direct,
                });
            }
        }
    }
    Ok(edges_found)
}

/// Every name `value::mod.rs` re-exports from one of its own *sibling*
/// submodules via a bare (non-`crate`-rooted) `pub use <submodule>::{...}`
/// line -- `crate::check`'s cross-module re-exports have a two-segment path
/// (`crate::X`) and are excluded by construction, since TC-175 cares which
/// `value::` submodule an item belongs to, not `check`'s own re-exports.
fn value_submodule_reexports(workspace_root: &Path) -> Result<BTreeMap<String, String>> {
    let value_mod = format!("{VALUE_DIR}/mod.rs");
    let parsed = parse_file(workspace_root, &value_mod)?;
    let edges = use_edges_in_file(&parsed, &value_mod);
    let mut map = BTreeMap::new();
    for edge in &edges {
        if edge.is_glob {
            continue;
        }
        if let [module] = edge.path.as_slice() {
            map.insert(edge.leaf.clone(), module.clone());
        }
    }
    Ok(map)
}

/// The source tree the layer scan reads: the `fsl-semantics-check` crate's
/// `src/`, where `check`, `family` and `source` live (ADR-041). Every scanned
/// path is relative to this crate; `model`, `library` and `value` are the
/// member crates below it, imported at its root.
const LAYER3_SRC: &str = "fsl-semantics-check/src";

/// The member modules `check` imports from the crates below it.
const MEMBER_MODULES: [&str; 3] = ["model", "library", "value"];

/// The `model` module's own directory, in its member crate.
const MODEL_DIR: &str = "fsl-semantics-model/src/model";

/// The `value` module's own directory, in its member crate.
const VALUE_DIR: &str = "fsl-semantics-value/src/value";

/// The names a path may root the checker at: its own crate (a doctest) and
/// the facade (an `extern crate self` alias in test builds). A path rooted at
/// either is the same crate-relative path as `crate::..`: every scan here
/// treats it as a crate root: [`strip_leading_crate`] (TC-262),
/// [`resolve_relative_path`] and inline-path resolution (TC-175).
const LAYER3_CRATES: [&str; 2] = ["fsl_semantics_check", "fsl_semantics"];

// ---------------------------------------------------------------------
// FR-068-AC-6: `check`'s imports are bounded by module and layer, not by
// item. The number of items imported from a permitted module is not checked.
//
// Cargo is the gate for crate direction: every later-layer module
// (`checked_package`, `package`, `value::expression`, `route`, `replay`, the SEAM
// modules) is in a crate that depends on
// `fsl-semantics`, so an import of one from here does not compile. This scan
// checks what Cargo cannot see: the module order inside `fsl-semantics`.
// ---------------------------------------------------------------------

/// FR-068-AC-6's permitted-module list (closed): any item of a listed
/// module is allowed. A `value::<submodule>` entry names one specific
/// submodule; every other entry is matched by its own name and all of its
/// descendants (`check` and its descendants; `library` and its
/// descendants; and so on) -- see [`module_or_descendant`]. The K, F and
/// layer-2 entries are workspace crates, named by their Rust crate name;
/// [`in_layer_rule_scope`] reads them from here.
const LAYER_PERMITTED_MODULES: &[&str] = &[
    // K, SV, F.
    "filament_exact",
    "filament_semantic_value",
    "fsl_foundation",
    // Layer 2: the `fsl-forms` crate (ADR-011 §7.3 X-5).
    "fsl_forms",
    // Layer 3, before `check` core (ADR-011 §6.1: `semantic_value < model <
    // library < check core`).
    "value::definition",
    // FR-110 header layers and their admitted-form sets.
    "value::layer",
    "value::enumeration",
    "value::unit",
    "value::semantic_node",
    // ADR-013 O-06's structured member identity, which the FR-093
    // lowering's operation members name (ADR-011 §6.2: 3 `semantic_value`).
    "value::member",
    // Nominal declaration payloads (FR-322 "Nominal nodes"): plain data over
    // the permitted `enumeration`, `semantic_node` and `unit` modules and K.
    "value::nominal_payload",
    // The rank-0 identity and limit vocabulary ADR-041 moved down from
    // `check` into `fsl-semantics-value`: the node identity types
    // (`identity`), the one definition of each form's node path
    // (`node_path`) and the unlimited scalar-limit constant (`limits`).
    "value::identity",
    "value::node_path",
    "value::limits",
    "model",
    // The type environment's stage-limit mapping (F and SV imports only).
    "value::environment_stage",
    "library",
    // Layer 3, `check` core itself and its borrowed source identity helpers.
    "check",
    "source",
    "family",
    // The crate-private fault leaf (QSL-4377): fault identities and generic
    // stage failures. It imports nothing from `check` or `model`.
    "fault",
];

/// Whether `module` is exactly `entry` or a `::`-segment descendant of it
/// (`model_query` is not a descendant of `model` by this rule -- only a
/// `::` boundary counts, the same segment-matching FR-060 T12-B/T12-C use).
fn module_or_descendant(module: &str, entry: &str) -> bool {
    module == entry || module.starts_with(&format!("{entry}::"))
}

/// FR-068-AC-6's layer classification of one resolved module.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LayerClass {
    /// On the permitted list (or a descendant of a permitted entry).
    Permitted,
    /// A module of this crate that is not on the permitted list.
    Unlisted,
}

fn classify_layer_module(module: &str) -> LayerClass {
    if LAYER_PERMITTED_MODULES
        .iter()
        .any(|entry| module_or_descendant(module, entry))
    {
        LayerClass::Permitted
    } else {
        LayerClass::Unlisted
    }
}

/// Whether `name` is a real top-level module of this crate -- a file or
/// directory directly under `src/` -- as opposed to `std` or a third-party
/// crate, which FR-068-AC-6 does not classify at all.
fn is_real_crate_module(workspace_root: &Path, name: &str) -> bool {
    let src = workspace_root.join(LAYER3_SRC);
    MEMBER_MODULES.contains(&name)
        || src.join(format!("{name}.rs")).is_file()
        || src.join(name).is_dir()
}

/// Whether `name` is a real submodule of `value` -- a file or directory
/// directly under `fsl-semantics-value/src/value/` -- used to tell a genuinely nested
/// `crate::value::<submodule>::Name` path apart from a flat
/// `crate::value::Name` one at the inline-path level, where (unlike a `use`
/// line) source syntax alone does not separate a path's module prefix from
/// its bound item.
fn is_real_value_submodule(workspace_root: &Path, name: &str) -> bool {
    let value_dir = workspace_root.join(VALUE_DIR);
    value_dir.join(format!("{name}.rs")).is_file() || value_dir.join(name).is_dir()
}

/// Whether `top` (a resolved path's first segment) is in FR-068-AC-6's
/// scope at all: a crate named on [`LAYER_PERMITTED_MODULES`] (`filament_exact`,
/// `fsl_foundation`, `fsl_forms`), or any real module of this crate. `std`
/// and every other crate are out of scope and return `false`.
fn in_layer_rule_scope(workspace_root: &Path, top: &str) -> bool {
    LAYER_PERMITTED_MODULES.contains(&top) || is_real_crate_module(workspace_root, top)
}

/// Resolve `top` (a resolved path's first segment) and `next` (its second,
/// if any) into FR-068-AC-6's module label and whether the edge names its
/// submodule. Only `value` needs `next` resolved further: every other
/// permitted entry is matched on `top` alone (`module_or_descendant`
/// covers the rest of the path).
///
/// `next_is_module_by_syntax` is `true` when the caller already knows `next`
/// is a real module segment because the source syntax itself guarantees it
/// (a `use` edge's own path, where every segment but the bound leaf is a
/// module by construction); it is `false` for an inline path, where syntax
/// alone cannot tell a submodule segment (`unit` in
/// `crate::value::unit::UnitTable`) apart from a flat aggregate item
/// (`UnitTable` in `crate::value::UnitTable`) -- that case falls
/// back to a filesystem check and then `value::mod.rs`'s own re-export
/// table, the same two-step resolution the flat-`use` case already needed.
#[ix_trace_rs::string_edge]
fn resolve_layer_module(
    workspace_root: &Path,
    submodule_reexports: &BTreeMap<String, String>,
    top: &str,
    next: Option<&str>,
    next_is_module_by_syntax: bool,
) -> (String, bool) {
    if top != "value" {
        return (top.to_owned(), true);
    }
    let Some(next) = next else {
        return ("value".to_owned(), false);
    };
    if next_is_module_by_syntax || is_real_value_submodule(workspace_root, next) {
        return (format!("value::{next}"), true);
    }
    match submodule_reexports.get(next) {
        Some(target) => (format!("value::{target}"), false),
        None => ("value".to_owned(), false),
    }
}

/// Resolve a `use` edge's or inline path's own written segments against
/// `current_module` (the scanning file's own crate-relative module path),
/// stripping a leading `crate` and resolving a leading `super`/`self`
/// relative to the file (FR-068-AC-6: "A `super::` or `self::` path is
/// resolved relative to its file"). `self` may be followed by `super`s
/// (`self::super::x`). A path rooted at anything else (an extern crate name,
/// the crates on [`LAYER_PERMITTED_MODULES`] included) is returned unchanged -- it
/// needs no crate-relative substitution.
#[ix_trace_rs::string_edge]
fn resolve_relative_path(raw: &[String], current_module: &[String]) -> Vec<String> {
    let (mut base, mut rest) = match raw.split_first() {
        Some((first, rest)) if first == "crate" || LAYER3_CRATES.contains(&first.as_str()) => {
            (Vec::new(), rest)
        }
        Some((first, rest)) if first == "self" => (current_module.to_vec(), rest),
        Some((first, _)) if first == "super" => (current_module.to_vec(), raw),
        _ => return raw.to_vec(),
    };
    while let Some((first, tail)) = rest.split_first() {
        if first != "super" {
            break;
        }
        base.pop();
        rest = tail;
    }
    base.extend(rest.iter().cloned());
    base
}

/// One FR-068-AC-6 layer-rule edge: a `use` line or inline
/// `crate::`/`super::`/`self::` path under `fsl-semantics-check/src/check/`, resolved and
/// classified (TC-175).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LayerEdge {
    /// The file this edge was found in.
    pub file: String,
    /// 1-based source line.
    pub line: usize,
    /// The resolved module label (e.g. `"value::unit"`, `"model"`).
    pub module: String,
    /// Permitted or unlisted.
    pub class: LayerClass,
    /// Whether a `value` edge names its submodule (`crate::value::
    /// <submodule>::Name`) rather than reaching it through `value`'s flat
    /// aggregate (`crate::value::Name`). Always `true` for a non-`value`
    /// edge, where the rule does not apply.
    pub submodule_qualified: bool,
}

impl LayerEdge {
    /// Whether this edge violates FR-068-AC-6: its module is not permitted,
    /// or it is a `value` edge that does not name its submodule. The flat
    /// form fails even when the submodule it actually reaches is itself
    /// permitted (TC-175: `crate::value::UnitTable` still fails, though
    /// `value::unit` is a permitted `semantic_value` module).
    pub fn is_violation(&self) -> bool {
        self.class != LayerClass::Permitted || !self.submodule_qualified
    }
}

/// Classify one already-resolved path (crate-relative, `crate`/`super`/`self`
/// substituted) found at `file:line` under `fsl-semantics-check/src/check/`. `None` when the
/// path's root is `std` or a crate not on [`LAYER_PERMITTED_MODULES`] -- out
/// of FR-068-AC-6's scope entirely, not
/// a finding. `next_is_module_by_syntax`: see [`resolve_layer_module`].
fn classify_resolved(
    workspace_root: &Path,
    submodule_reexports: &BTreeMap<String, String>,
    file: &str,
    line: usize,
    resolved: &[String],
    next_is_module_by_syntax: bool,
) -> Option<LayerEdge> {
    let top = resolved.first()?;
    if !in_layer_rule_scope(workspace_root, top) {
        return None;
    }
    let (module, submodule_qualified) = resolve_layer_module(
        workspace_root,
        submodule_reexports,
        top,
        resolved.get(1).map(String::as_str),
        next_is_module_by_syntax,
    );
    let class = classify_layer_module(&module);
    Some(LayerEdge {
        file: file.to_owned(),
        line,
        module,
        class,
        submodule_qualified,
    })
}

/// Classify one `use` edge found under `fsl-semantics-check/src/check/`, on the resolved path of
/// what it binds -- so `use crate::complete;`, `use
/// crate::{complete, model};` and `use super::super::complete;`, which bind a
/// module by name, are classified on that module. Every resolved segment but
/// a named leaf is a module by syntax; a named leaf may itself be a module
/// (`use crate::value::unit;`), which [`resolve_layer_module`] tells
/// apart from a flat aggregate item.
fn classify_use_edge(
    workspace_root: &Path,
    submodule_reexports: &BTreeMap<String, String>,
    current_module: &[String],
    edge: &UseEdge,
) -> Option<LayerEdge> {
    let resolved = resolve_relative_path(&edge.bound_path(), current_module);
    let module_segments = if edge.is_glob || edge.is_self {
        resolved.len()
    } else {
        resolved.len().saturating_sub(1)
    };
    classify_resolved(
        workspace_root,
        submodule_reexports,
        &edge.file,
        edge.line,
        &resolved,
        module_segments >= 2,
    )
}

/// The crate-relative module path segments for a `.rs` file given relative
/// to the workspace root, dropping everything up to and including its
/// crate's `src` directory (`fsl-semantics-check/src/check/check.rs` -> `["check", "check"]`;
/// `src/check/mod.rs` -> `["check"]`; `src/lib.rs` -> `[]`) -- Rust's own
/// `mod.rs`/`foo.rs` file-to-module convention, needed to resolve a
/// `super::`/`self::` path relative to its file.
#[ix_trace_rs::string_edge]
fn module_segments_of(relative_file: &str) -> Vec<String> {
    let mut segments: Vec<String> = Path::new(relative_file)
        .with_extension("")
        .components()
        .map(|component| component.as_os_str().to_string_lossy().into_owned())
        .collect();
    if let Some(src) = segments.iter().position(|segment| segment == "src") {
        segments.drain(..=src);
    }
    if segments.last().map(String::as_str) == Some("mod") {
        segments.pop();
    }
    if segments.len() == 1 && matches!(segments[0].as_str(), "lib" | "main") {
        segments.clear();
    }
    segments
}

/// Every `.rs` file under `dir`, recursive -- unlike [`files_in`], which is
/// non-recursive because `check`'s and `model`'s layouts happen to be flat
/// today. FR-068-AC-6's layer rule explicitly covers "`check` and its
/// descendants," so this scan must not stop at the first level if `check`
/// ever grows a nested submodule directory.
fn files_in_recursive(workspace_root: &Path, dir: &str) -> Result<Vec<String>> {
    let mut files = Vec::new();
    walk_rs_files_recursive(&workspace_root.join(dir), workspace_root, &mut files)?;
    files.sort();
    Ok(files)
}

/// Append every `.rs` file or symbolic link under `dir` to `out`, relative
/// to `workspace_root`; a symbolic link to a directory is not followed.
#[implements("FR-356-AC-10")]
fn walk_rs_files_recursive(dir: &Path, workspace_root: &Path, out: &mut Vec<String>) -> Result<()> {
    let files = if let Some(files) = crate::workspace::shared_paths_under(dir) {
        files
    } else {
        walk::rs_files(dir, |path, kind| kind == Kind::Dir || walk::is_rs(path))
            .map_err(|error| ScanError::io(&error.path, error.source))?
    };
    for path in files {
        let relative = path.strip_prefix(workspace_root).unwrap_or(&path);
        out.push(relative.to_string_lossy().replace('\\', "/"));
    }
    Ok(())
}

/// One inline path found in shipped (non-`#[cfg(test)]`) code: either rooted
/// at `crate`, `super` or `self`, or of two or more segments (whose first
/// segment may be a `use`-bound alias, resolved in `check_layer_edges`).
struct InlinePath {
    line: usize,
    segments: Vec<String>,
}

impl InlinePath {
    fn is_relevant(segments: &[String]) -> bool {
        segments.len() >= 2
            || segments
                .first()
                .is_some_and(|first| matches!(first.as_str(), "crate" | "super" | "self"))
    }
}

/// Every path-shaped run `ident (:: ident)*` in a macro invocation's
/// arguments, at any group depth: `syn` does not parse a macro's arguments,
/// so `vec![crate::package::X]` is only visible as tokens.
#[implements("FR-356-AC-10")]
fn macro_token_paths(stream: proc_macro2::TokenStream, out: &mut Vec<InlinePath>) {
    struct Paths<'o>(&'o mut Vec<InlinePath>);
    impl walk::TokenLevels for Paths<'_> {
        type Mode = ();
        type Stop = std::convert::Infallible;

        fn visit(
            &mut self,
            trees: &[proc_macro2::TokenTree],
            from: usize,
            (): &(),
        ) -> ControlFlow<Self::Stop, walk::Next<()>> {
            let is_colon = |index: usize| matches!(trees.get(index), Some(proc_macro2::TokenTree::Punct(punct)) if punct.as_char() == ':');
            let mut index = from;
            while let Some(tree) = trees.get(index) {
                match tree {
                    proc_macro2::TokenTree::Group(_) => {
                        return ControlFlow::Continue(walk::Next::Descend {
                            index,
                            mode: (),
                            resume: index + 1,
                        });
                    }
                    proc_macro2::TokenTree::Ident(first) => {
                        let mut segments = vec![first.to_string()];
                        index += 1;
                        while is_colon(index) && is_colon(index + 1) {
                            let Some(proc_macro2::TokenTree::Ident(next)) = trees.get(index + 2)
                            else {
                                break;
                            };
                            segments.push(next.to_string());
                            index += 3;
                        }
                        if InlinePath::is_relevant(&segments) {
                            self.0.push(InlinePath {
                                line: first.span().start().line,
                                segments,
                            });
                        }
                    }
                    _ => index += 1,
                }
            }
            ControlFlow::Continue(walk::Next::Done)
        }

        fn after(
            &mut self,
            _: &[proc_macro2::TokenTree],
            _: usize,
            (): &(),
        ) -> ControlFlow<Self::Stop> {
            ControlFlow::Continue(())
        }
    }
    let ControlFlow::Continue(()) = walk::token_levels(stream, (), &mut Paths(out));
}

/// Walks a parsed file collecting, outside any item gated `#[cfg(test)]`:
/// every `use` edge at any depth (module scope, nested `mod`, and a
/// function body's own block-level `use`), every inline path
/// [`InlinePath::is_relevant`] keeps, and every such path written inside a
/// macro invocation's arguments.
struct ShippedEdgeVisitor<'f> {
    file: &'f str,
    uses: Vec<UseEdge>,
    paths: Vec<InlinePath>,
}

impl<'ast> Visit<'ast> for ShippedEdgeVisitor<'_> {
    fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
        if !has_cfg_test(&node.attrs) {
            flatten_use_tree(&node.tree, self.file, &mut self.uses);
        }
    }

    fn visit_path(&mut self, node: &'ast syn::Path) {
        let segments: Vec<String> = node
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect();
        if let (Some(first), true) = (node.segments.first(), InlinePath::is_relevant(&segments)) {
            self.paths.push(InlinePath {
                line: first.ident.span().start().line,
                segments,
            });
        }
        syn::visit::visit_path(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        macro_token_paths(node.tokens.clone(), &mut self.paths);
        syn::visit::visit_macro(self, node);
    }

    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_item_mod(self, node);
        }
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_item_fn(self, node);
        }
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_item_impl(self, node);
        }
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_impl_item_fn(self, node);
        }
    }

    fn visit_item_struct(&mut self, node: &'ast syn::ItemStruct) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_item_struct(self, node);
        }
    }

    fn visit_item_enum(&mut self, node: &'ast syn::ItemEnum) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_item_enum(self, node);
        }
    }

    fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_item_trait(self, node);
        }
    }

    fn visit_item_static(&mut self, node: &'ast syn::ItemStatic) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_item_static(self, node);
        }
    }

    fn visit_item_const(&mut self, node: &'ast syn::ItemConst) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_item_const(self, node);
        }
    }
}

/// One file's shipped `use` edges and inline paths, each inline path
/// resolved to zero or more crate-relative paths.
///
/// An inline path is resolved when it is rooted at `crate`, `super` or
/// `self`, or when its first segment is a name some shipped `use` in the
/// same file binds: `use crate::value;` followed by `value::Presence` is
/// resolved as `crate::value::Presence`. A binding is tracked file-wide,
/// whatever block its `use` sits in, and a name bound more than once is
/// resolved against every binding -- both over-approximate, never hide.
struct FileEdges {
    current_module: Vec<String>,
    uses: Vec<UseEdge>,
    inline: Vec<(usize, Vec<String>)>,
}

/// Whether a path's leading segment resolves inline, without a `use`
/// binding lookup: a path-relative keyword or the layer-3 crate name this
/// scanner's own graph names directly.
#[ix_trace_rs::string_edge]
fn is_inline_resolvable_root(first: &str) -> bool {
    matches!(first, "crate" | "super" | "self") || LAYER3_CRATES.contains(&first)
}

fn file_edges(workspace_root: &Path, file: &str) -> Result<FileEdges> {
    let parsed = parse_file(workspace_root, file)?;
    let current_module = module_segments_of(file);
    let mut visitor = ShippedEdgeVisitor {
        file,
        uses: Vec::new(),
        paths: Vec::new(),
    };
    visitor.visit_file(&parsed);
    let mut bindings: BTreeMap<&str, Vec<Vec<String>>> = BTreeMap::new();
    for edge in &visitor.uses {
        if !edge.is_glob {
            bindings
                .entry(edge.binding.as_str())
                .or_default()
                .push(resolve_relative_path(&edge.bound_path(), &current_module));
        }
    }
    let mut inline = Vec::new();
    for path in &visitor.paths {
        let Some((first, rest)) = path.segments.split_first() else {
            continue;
        };
        if is_inline_resolvable_root(first) {
            inline.push((
                path.line,
                resolve_relative_path(&path.segments, &current_module),
            ));
        } else {
            for bound in bindings.get(first.as_str()).into_iter().flatten() {
                inline.push((path.line, bound.iter().chain(rest).cloned().collect()));
            }
        }
    }
    let uses = visitor.uses;
    Ok(FileEdges {
        current_module,
        uses,
        inline,
    })
}

/// FR-068-AC-6/TC-175: every shipped `use` edge and inline path under
/// `fsl-semantics-check/src/check/`, classified against the module-level layer
/// rule: each resolves into a permitted module of this crate, names its
/// `value` submodule, or is a violation. Inline paths resolve as
/// `file_edges` describes. The crate-private `fault` module (`fault.rs`, a
/// permitted core-layer leaf that `check` imports) is scanned with `check/`,
/// so its own imports are held to the same rule.
pub fn check_layer_edges(workspace_root: &Path) -> Result<Vec<LayerEdge>> {
    let submodule_reexports = value_submodule_reexports(workspace_root)?;
    let mut edges = Vec::new();
    let mut files = files_in_recursive(workspace_root, &format!("{LAYER3_SRC}/check"))?;
    let fault = format!("{LAYER3_SRC}/fault.rs");
    if workspace_root.join(&fault).is_file() {
        files.push(fault);
    }
    for file in files {
        let file_edges = file_edges(workspace_root, &file)?;
        for edge in &file_edges.uses {
            edges.extend(classify_use_edge(
                workspace_root,
                &submodule_reexports,
                &file_edges.current_module,
                edge,
            ));
        }
        for (line, resolved) in &file_edges.inline {
            edges.extend(classify_resolved(
                workspace_root,
                &submodule_reexports,
                &file,
                *line,
                resolved,
                false,
            ));
        }
    }
    edges.sort_by(|a, b| (&a.file, a.line).cmp(&(&b.file, b.line)));
    Ok(edges)
}

/// One resolved path from a shipped `use` edge or inline path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolvedPath {
    /// The file the path was found in, relative to the workspace root.
    pub file: String,
    /// 1-based source line.
    pub line: usize,
    /// The resolved segments: crate-relative for a `crate`/`super`/`self`
    /// root, as written otherwise. A `use` edge's segments end with the
    /// name it binds; a glob's end with the module it globs.
    pub segments: Vec<String>,
    /// Whether the path came from a glob `use`.
    pub is_glob: bool,
}

/// FR-090-AC-9/TC-390: every shipped `use` edge and inline path in each of
/// `roots` (a `.rs` file or a directory, scanned recursively, relative to
/// `workspace_root`), resolved as `file_edges` describes.
pub fn resolved_paths(workspace_root: &Path, roots: &[&str]) -> Result<Vec<ResolvedPath>> {
    let mut paths = Vec::new();
    for root in roots {
        let files = if workspace_root.join(root).is_dir() {
            files_in_recursive(workspace_root, root)?
        } else {
            vec![(*root).to_owned()]
        };
        for file in files {
            let file_edges = file_edges(workspace_root, &file)?;
            for edge in &file_edges.uses {
                paths.push(ResolvedPath {
                    file: file.clone(),
                    line: edge.line,
                    segments: resolve_relative_path(&edge.bound_path(), &file_edges.current_module),
                    is_glob: edge.is_glob,
                });
            }
            for (line, segments) in file_edges.inline {
                paths.push(ResolvedPath {
                    file: file.clone(),
                    line,
                    segments,
                    is_glob: false,
                });
            }
        }
    }
    Ok(paths)
}

/// Run the import graph checks that were previously exercised only by xtask tests.
#[implements("FR-074-AC-3", "FR-068-AC-6")]
pub fn run(workspace_root: &Path) -> Result<(String, bool)> {
    let model_edges = model_check_edges(workspace_root)?;
    let value_reexports = value_reexports(workspace_root)?;
    let layer_edges = check_layer_edges(workspace_root)?;
    let layer_violations = layer_edges
        .iter()
        .filter(|edge| edge.is_violation())
        .collect::<Vec<_>>();
    let mut report = String::from("FR-068 import graph checks\n");
    report.push_str(&format!(
        "  model -> check: {}\n",
        if model_edges.is_empty() {
            "PASS"
        } else {
            "FAIL"
        }
    ));
    report.push_str(&format!(
        "  value re-exports from check: {}\n",
        if value_reexports.check.is_empty() {
            "PASS"
        } else {
            "FAIL"
        }
    ));
    report.push_str(&format!(
        "  check layer edges: {}\n",
        if layer_violations.is_empty() {
            "PASS"
        } else {
            "FAIL"
        }
    ));
    for edge in &model_edges {
        report.push_str(&format!("    {} -> check::{}\n", edge.file, edge.leaf));
    }
    for item in &value_reexports.check {
        report.push_str(&format!("    value re-exports check::{item}\n"));
    }
    for edge in &layer_violations {
        report.push_str(&format!(
            "    {}:{} -> {}\n",
            edge.file, edge.line, edge.module
        ));
    }
    let passed = model_edges.is_empty()
        && value_reexports.check.is_empty()
        && layer_edges.iter().all(|edge| !edge.is_violation());
    Ok((report, passed))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::path::PathBuf;

    /// The CLI guard covers the three real-tree invariants formerly asserted
    /// only by test functions.
    #[trace("TC-262", "FR-074-AC-3", "FR-068-AC-6")]
    #[test]
    fn current_workspace_passes_the_import_graph_guard() {
        let (report, passed) = run(&workspace_root()).expect("source scan completes");
        assert!(passed, "{report}");
        assert!(report.contains("model -> check: PASS"));
        assert!(report.contains("value re-exports from check: PASS"));
        assert!(report.contains("check layer edges: PASS"));
    }

    fn workspace_root() -> PathBuf {
        // `arch-lint`'s manifest dir is `<workspace_root>/tools/arch-lint`.
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("arch-lint has a workspace root parent")
            .to_path_buf()
    }

    /// The resolution mechanism `real_model_check_edge_is_empty` (TC-262)
    /// relies on: a flat `use crate::value::DispatchTable;` inside `model`
    /// would resolve into `check` if `value::mod.rs` re-exported it from
    /// there (the fixture below supplies that re-export; the real
    /// `value::mod.rs` has none since X-6a), and is recorded indirect (`direct: false`). Retagged
    /// from TC-176/FR-068-AC-9 (retired by FR-074): the assertion this test
    /// backs -- that such a form must be absent from `model` -- moved to
    /// TC-262's empty-set requirement, but the resolution logic itself is
    /// unchanged and still needs its own unit coverage.
    #[trace("TC-262", "FR-074-AC-3")]
    #[test]
    fn flat_value_import_of_a_check_reexport_resolves_into_check_indirectly() {
        let reexports = ValueReexports {
            check: ["DispatchTable".to_owned()].into_iter().collect(),
        };
        let path = vec!["crate".to_owned(), "value".to_owned()];
        assert!(resolves_into_check(&path, "DispatchTable", &reexports));
        let edge = ModelCheckEdge {
            file: "src/model/checked_dispatch.rs".to_owned(),
            leaf: "DispatchTable".to_owned(),
            direct: strip_leading_crate(&path).first().map(String::as_str) == Some("check"),
        };
        assert!(!edge.direct, "a flat value import must record as indirect");
    }

    /// The other half of the resolution mechanism `real_model_check_edge_is_empty`
    /// (TC-262) relies on: a direct `use filament_checked::model::dispatch::DispatchTable;` is
    /// recorded `direct: true`. Retagged from TC-176/FR-068-AC-9 (retired
    /// by FR-074) for the same reason as the test above.
    #[trace("TC-262", "FR-074-AC-3")]
    #[test]
    fn direct_check_import_is_recorded_as_direct() {
        let path = vec![
            "crate".to_owned(),
            "check".to_owned(),
            "DispatchTable".to_owned(),
        ];
        let reexports = ValueReexports::default();
        assert!(resolves_into_check(&path, "DispatchTable", &reexports));
        let direct = strip_leading_crate(&path).first().map(String::as_str) == Some("check");
        assert!(direct);
    }

    /// Against the real, current tree: `model_check_edges` is empty -- M-2
    /// moved `model::checked_dispatch` and
    /// `model::conformance::check_field_refinement_obligation`, the only
    /// code that made `model` depend on `check`, into `check` itself, so
    /// the interim edge FR-068-AC-9/FR-068-CON-5 bounded to two files and
    /// thirteen names is now bounded to zero files and zero names -- TC-262
    /// steps 1-2 run against the real crate, not a fixture. Inverted from
    /// FR-068-AC-9's pre-M-2 bounded-but-nonempty assertion. `model_check_edges`
    /// no longer skips glob edges (see its own doc and the fixture
    /// immediately below), so this assertion covers a glob import under
    /// `src/model/` too, not only named-leaf ones.
    #[trace("TC-262", "FR-074-AC-3")]
    #[test]
    fn real_model_check_edge_is_empty() {
        let edges = model_check_edges(&workspace_root()).expect("scan runs");
        assert!(
            edges.is_empty(),
            "model -> check edge must be fully closed after M-2: {edges:?}"
        );
    }

    /// TC-262 steps 3-4/FR-074-AC-3: `model_check_edges` must not silently
    /// skip a glob edge. PR #291 review finding 1 planted `use
    /// crate::check::*;` under `src/model/` against the real tree and
    /// confirmed `real_model_check_edge_is_empty` stayed green -- a genuine
    /// gate hole, since the pre-fix loop skipped every glob edge before
    /// ever calling `resolves_into_check`. Reverted once the fix (removing
    /// that early skip, above) turned the same planted glob red. This
    /// fixture pins the fix permanently, at the level `model_check_edges`
    /// itself relies on: a glob whose own path resolves into `check`
    /// resolves the same as a named import would, with no special-casing
    /// needed for its empty leaf.
    #[trace("TC-262", "FR-074-AC-3")]
    #[test]
    fn glob_import_into_check_is_recorded_not_skipped() {
        let source = r#"
            use crate::check::*;
        "#;
        let parsed = syn::parse_file(source).expect("fixture parses");
        let edges = use_edges_in_file(&parsed, "src/model/fixture.rs");
        assert_eq!(edges.len(), 1);
        assert!(edges[0].is_glob);
        let reexports = ValueReexports::default();
        assert!(
            resolves_into_check(&edges[0].path, &edges[0].leaf, &reexports),
            "a glob import whose own path resolves into `check` must not be skipped"
        );
    }

    /// `value_reexports` against the real tree: layer-3 `value`
    /// (`fsl-semantics-value/src/value/mod.rs`) re-exports nothing from `check`
    /// (X-6a: `semantic_value` sits before `check` in ADR-011 §6.1's
    /// order). Its own submodule re-exports are non-empty, so the resolver
    /// is reading the real file. This fails if a `check` re-export comes
    /// back.
    #[test]
    fn real_value_reexports_nothing_from_check() {
        let reexports = value_reexports(&workspace_root()).expect("scan runs");
        assert!(reexports.check.is_empty(), "{:?}", reexports.check);
        let submodules = value_submodule_reexports(&workspace_root()).expect("scan runs");
        assert_eq!(
            submodules.get("DefinitionRole").map(String::as_str),
            Some("definition")
        );
    }

    // -------------------------------------------------------------------
    // FR-068-AC-6 (TC-175): the module-level layer rule.
    // -------------------------------------------------------------------

    fn write(root: &Path, relative: &str, contents: &str) {
        let path = root.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    /// A minimal `fsl-semantics`-shaped fixture tree: a bare marker file for
    /// each of its real top-level modules (so [`is_real_crate_module`] can
    /// tell each apart from an external crate) and each of its real `value`
    /// submodules. `complete` and `value::stop` are real modules of the
    /// crate that the permitted list leaves off, so an import of either is
    /// unlisted. Later-layer modules are not faked: they are in other
    /// crates, and Cargo refuses an import of them.
    fn layer_fixture_root() -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        for module in ["model", "library", "family", "complete"] {
            write(dir.path(), &format!("{LAYER3_SRC}/{module}.rs"), "");
        }
        for submodule in [
            "definition",
            "enumeration",
            "unit",
            "containment",
            "semantic_node",
            "model_query",
            "member",
            "identity",
            "node_path",
            "limits",
            "diagnostics_catalog",
            "stop",
        ] {
            write(dir.path(), &format!("{VALUE_DIR}/{submodule}.rs"), "");
        }
        write(dir.path(), "fsl-semantics-value/src/value/mod.rs", "");
        dir
    }

    /// Against the real, current tree: every shipped edge under
    /// `fsl-semantics-check/src/check/` -- `use` line and inline path alike -- is permitted,
    /// and every `value` edge names its submodule. This is TC-175 steps 1-2
    /// against the module-level layer rule.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn real_check_layer_edges_have_no_violation() {
        let edges = check_layer_edges(&workspace_root()).expect("scan runs");
        assert!(
            !edges.is_empty(),
            "fixture sanity: check must import something real"
        );
        let flat_value_edges: Vec<_> = edges
            .iter()
            .filter(|edge| edge.module.starts_with("value::") && !edge.submodule_qualified)
            .collect();
        assert!(
            flat_value_edges.is_empty(),
            "check modules must name each value submodule directly instead of using the value aggregate: {flat_value_edges:?}"
        );
        for edge in &edges {
            assert!(!edge.is_violation(), "layer violation found: {edge:?}");
        }
    }

    /// TC-175 step 6: a shipped `use crate::complete::ReaderAuthority;`
    /// under `check/` fails, naming the file, line and resolved module:
    /// `complete` is a module of the crate that is not on the permitted list.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn unlisted_use_edge_is_a_violation() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "use crate::complete::ReaderAuthority;\n",
        );
        let edges = check_layer_edges(dir.path()).expect("scan runs");
        assert_eq!(edges.len(), 1);
        assert_eq!(edges[0].module, "complete");
        assert_eq!(edges[0].class, LayerClass::Unlisted);
        assert_eq!(edges[0].line, 1);
        assert!(edges[0].is_violation());
    }

    /// TC-175: layer 2 is the `fsl-forms` crate, so a shipped
    /// `use fsl_forms::Expression;` under `src/check/` is classified, and
    /// permitted, as the `fsl_forms` module rather than skipped as an
    /// external crate.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn fsl_forms_use_edge_is_permitted() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "use fsl_forms::Expression;\n",
        );
        let edges = check_layer_edges(dir.path()).expect("scan runs");
        assert_eq!(edges.len(), 1);
        assert_eq!(edges[0].module, "fsl_forms");
        assert_eq!(edges[0].class, LayerClass::Permitted);
        assert!(!edges[0].is_violation());
    }

    /// TC-175: the scanned crate is `fsl-semantics`, so a path
    /// rooted at its own name is classified exactly as a `crate::` one would
    /// be, not skipped as an external crate: `fsl_semantics::value::stop`
    /// is unlisted, a flat `fsl_semantics::value::UnitTable` names no
    /// submodule, `fsl_semantics::value::unit` is permitted, and an
    /// inline `fsl_semantics::complete::..` path is unlisted.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn fsl_semantics_rooted_paths_are_classified_like_crate_paths() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-value/src/value/mod.rs",
            "pub use unit::UnitTable;\n",
        );
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "use fsl_semantics::value::stop::SomeThing;\n\
             use fsl_semantics::value::UnitTable;\n\
             use fsl_semantics::value::unit::QuantityUnit;\n\
             pub fn f(_: fsl_semantics::complete::ReaderAuthority) {}\n",
        );
        let edges = check_layer_edges(dir.path()).expect("scan runs");
        let summary: Vec<(usize, &str, bool)> = edges
            .iter()
            .map(|edge| (edge.line, edge.module.as_str(), edge.is_violation()))
            .collect();
        assert_eq!(
            summary,
            vec![
                (1, "value::stop", true),
                (2, "value::unit", true),
                (3, "value::unit", false),
                (4, "complete", true),
            ]
        );
        // TC-262 resolves through `strip_leading_crate`, which strips
        // the crate's own name the same way.
        let path = vec!["fsl_semantics".to_owned(), "check".to_owned()];
        assert!(resolves_into_check(&path, "X", &ValueReexports::default()));
    }

    /// TC-175 step 6: a shipped `use crate::complete::*;` glob fails the
    /// same way a named import would -- a glob binds no leaf to check, so
    /// it must still be caught on its module.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn unlisted_glob_use_edge_is_a_violation() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "use crate::complete::*;\n",
        );
        let edges = check_layer_edges(dir.path()).expect("scan runs");
        assert_eq!(edges.len(), 1);
        assert_eq!(edges[0].module, "complete");
        assert!(edges[0].is_violation());
    }

    /// TC-175 step 6: a shipped inline path `crate::value::stop::Stop`
    /// with no `use` line fails -- an inline path into an unlisted module
    /// is the same edge a `use` line would be.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn unlisted_inline_path_is_a_violation() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "pub fn f() -> crate::value::stop::Stop {\n    todo!()\n}\n",
        );
        let edges = check_layer_edges(dir.path()).expect("scan runs");
        assert_eq!(edges.len(), 1);
        assert_eq!(edges[0].module, "value::stop");
        assert_eq!(edges[0].class, LayerClass::Unlisted);
        assert!(edges[0].is_violation());
    }

    /// TC-175 step 6: a shipped `use crate::value::UnitTable;` (the flat
    /// aggregate) fails even though `value::unit` -- the submodule it
    /// actually reaches -- is itself a permitted `semantic_value` module.
    /// The flat form itself is what FR-068-AC-6 forbids, independent of the
    /// target.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn flat_value_use_import_is_a_violation_even_when_the_target_is_permitted() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-value/src/value/mod.rs",
            "pub use unit::UnitTable;\n",
        );
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "use crate::value::UnitTable;\n",
        );
        let edges = check_layer_edges(dir.path()).expect("scan runs");
        assert_eq!(edges.len(), 1);
        assert_eq!(edges[0].module, "value::unit");
        assert_eq!(edges[0].class, LayerClass::Permitted);
        assert!(!edges[0].submodule_qualified);
        assert!(edges[0].is_violation());
    }

    /// TC-175's own flat-inline-path fixture: a shipped inline flat path
    /// `crate::value::UnitTable` fails, resolved to `value::unit` (the
    /// module `UnitTable` actually belongs to) through `value::mod.rs`'s own
    /// re-export table.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn flat_inline_value_path_is_a_violation() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-value/src/value/mod.rs",
            "pub use unit::UnitTable;\n",
        );
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "pub fn f(_: &crate::value::UnitTable) {}\n",
        );
        let edges = check_layer_edges(dir.path()).expect("scan runs");
        assert_eq!(edges.len(), 1);
        assert_eq!(edges[0].module, "value::unit");
        assert!(!edges[0].submodule_qualified);
        assert!(edges[0].is_violation());
    }

    /// TC-175 step 6 / Behavior ("A `value` submodule this section does not
    /// name (today `value::stop`) is unlisted"): a shipped
    /// `use crate::value::stop::SomeThing;` fails as unlisted, even
    /// though `value::stop` is a real, submodule-qualified import (not a
    /// flat one) -- being on neither list is its own failure.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn unlisted_value_submodule_is_a_violation() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "use crate::value::stop::SomeThing;\n",
        );
        let edges = check_layer_edges(dir.path()).expect("scan runs");
        assert_eq!(edges.len(), 1);
        assert_eq!(edges[0].module, "value::stop");
        assert_eq!(edges[0].class, LayerClass::Unlisted);
        assert!(edges[0].submodule_qualified);
        assert!(edges[0].is_violation());
    }

    /// FR-068-AC-6: the rank-0 identity and limit vocabulary ADR-041 moved
    /// from `check` into `fsl-semantics-value` (`value::identity`,
    /// `value::node_path`, `value::limits`) is permitted, by `use` line and
    /// by inline path alike, and each edge still names its submodule.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn rank_zero_identity_and_limit_modules_are_permitted() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "use crate::value::identity::SourceOwner;\n\
             use crate::value::node_path::node_key;\n\
             pub fn f() -> u64 {\n    crate::value::limits::SCALAR_LIMITS_UNLIMITED.work_units\n}\n",
        );
        let edges = check_layer_edges(dir.path()).expect("scan runs");
        let modules: Vec<&str> = edges.iter().map(|edge| edge.module.as_str()).collect();
        assert_eq!(
            modules,
            ["value::identity", "value::node_path", "value::limits"]
        );
        for edge in &edges {
            assert_eq!(edge.class, LayerClass::Permitted, "{edge:?}");
            assert!(edge.submodule_qualified, "{edge:?}");
            assert!(!edge.is_violation(), "{edge:?}");
        }
    }

    /// FR-068-AC-6 adverse control: permitting the rank-0 identity and
    /// limit modules does not open `value` as a whole. A real
    /// `fsl-semantics-value` submodule the list leaves off
    /// (`value::diagnostics_catalog`) is still unlisted and fails, and a
    /// name that only shares a prefix with a permitted entry
    /// (`value::limits_extra`) is not its descendant.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn value_module_beside_the_rank_zero_entries_is_still_a_violation() {
        let dir = layer_fixture_root();
        write(dir.path(), &format!("{VALUE_DIR}/limits_extra.rs"), "");
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "use crate::value::diagnostics_catalog::Entry;\n\
             use crate::value::limits_extra::LIMIT;\n",
        );
        let edges = check_layer_edges(dir.path()).expect("scan runs");
        let modules: Vec<&str> = edges.iter().map(|edge| edge.module.as_str()).collect();
        assert_eq!(
            modules,
            ["value::diagnostics_catalog", "value::limits_extra"]
        );
        for edge in &edges {
            assert_eq!(edge.class, LayerClass::Unlisted, "{edge:?}");
            assert!(edge.submodule_qualified, "{edge:?}");
            assert!(edge.is_violation(), "{edge:?}");
        }
    }

    /// TC-175 step 6: the same unlisted import inside a `#[cfg(test)]`
    /// item does not fail -- shipped-only scope.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn cfg_test_unlisted_import_is_not_reported() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "#[cfg(all(feature = \"fixture\", test))]\nmod tests {\n    use crate::complete::ReaderAuthority;\n}\n",
        );
        let edges = check_layer_edges(dir.path()).expect("scan runs");
        assert!(edges.is_empty(), "{edges:?}");
    }

    /// A test alternative does not make an `any`-gated item test-only; the
    /// shipped-code scan must remain fail-closed for that predicate.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn cfg_any_test_and_feature_import_is_still_scanned() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "#[cfg(any(test, feature = \"fixture\"))]\nmod tests {\n    use crate::complete::ReaderAuthority;\n}\n",
        );
        let edges = check_layer_edges(dir.path()).expect("scan runs");
        assert_eq!(edges.len(), 1, "{edges:?}");
        assert!(edges[0].is_violation(), "{edges:?}");
    }

    /// TC-175 step 6: an additional item from a permitted module (a new
    /// name from `crate::value::unit`) does not fail -- the number of
    /// items imported from a permitted module is not checked.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn extra_item_from_a_permitted_module_is_not_a_violation() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "use crate::value::unit::BrandNewUnitItem;\n",
        );
        let edges = check_layer_edges(dir.path()).expect("scan runs");
        assert_eq!(edges.len(), 1);
        assert_eq!(edges[0].module, "value::unit");
        assert_eq!(edges[0].class, LayerClass::Permitted);
        assert!(edges[0].submodule_qualified);
        assert!(!edges[0].is_violation());
    }

    /// `std` and third-party crates are out of FR-068-AC-6's scope entirely
    /// -- not classified, and never reported, even though they are on
    /// neither list.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn external_crate_use_is_out_of_scope() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "use std::collections::BTreeMap;\nuse serde_json::Value;\n",
        );
        let edges = check_layer_edges(dir.path()).expect("scan runs");
        assert!(edges.is_empty(), "{edges:?}");
    }

    /// FR-068-AC-6: "A `super::` or `self::` path is resolved relative to
    /// its file." `super::` climbs one module level from the file's own
    /// crate-relative module path; `self::` stays at it; `crate::` strips
    /// to the crate root regardless of the current file.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn resolve_relative_path_resolves_super_self_and_crate() {
        let current = vec!["check".to_owned(), "check".to_owned()];
        assert_eq!(
            resolve_relative_path(&["super".to_owned(), "family".to_owned()], &current),
            vec!["check", "family"]
        );
        assert_eq!(
            resolve_relative_path(&["self".to_owned(), "Foo".to_owned()], &current),
            vec!["check", "check", "Foo"]
        );
        assert_eq!(
            resolve_relative_path(&["crate".to_owned(), "value".to_owned()], &current),
            vec!["value"]
        );
    }

    /// `module_segments_of` mirrors Rust's own `mod.rs`/`foo.rs`
    /// file-to-module convention, the basis [`resolve_relative_path`] needs
    /// to resolve a `super::`/`self::` path relative to its file.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn module_segments_of_matches_the_mod_rs_convention() {
        assert_eq!(
            module_segments_of("fsl-semantics-check/src/check/check.rs"),
            vec!["check", "check"]
        );
        assert_eq!(module_segments_of("src/check/mod.rs"), vec!["check"]);
        assert_eq!(module_segments_of("src/lib.rs"), Vec::<String>::new());
    }

    /// Every violation's `(module, line)` in a fixture file, for the
    /// module-binding and macro fixtures below.
    fn violations_of(dir: &Path) -> Vec<(String, usize)> {
        check_layer_edges(dir)
            .expect("scan runs")
            .into_iter()
            .filter(LayerEdge::is_violation)
            .map(|edge| (edge.module, edge.line))
            .collect()
    }

    /// TC-175 step 6: a `use` that binds an unlisted module by name --
    /// `use crate::complete;`, `use crate::{value::stop, complete as c};`,
    /// `use super::super::complete as d;` -- fails on that module.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn use_binding_an_unlisted_module_is_a_violation() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "use crate::complete;\nuse crate::{value::stop, complete as c};\nuse super::super::complete as d;\n",
        );
        assert_eq!(
            violations_of(dir.path()),
            vec![
                ("complete".to_owned(), 1),
                ("value::stop".to_owned(), 2),
                ("complete".to_owned(), 2),
                ("complete".to_owned(), 3),
            ]
        );
    }

    /// TC-175 step 6: `{self}` imports bind the module they name.
    /// `use crate::complete::{self};` fails; `use crate::value::unit::
    /// {self};` names a permitted `semantic_value` submodule and passes.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn self_import_binds_the_named_module() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "use crate::complete::{self};\nuse crate::value::unit::{self as q};\n",
        );
        let edges = check_layer_edges(dir.path()).expect("scan runs");
        assert_eq!(edges.len(), 2, "{edges:?}");
        assert_eq!(edges[0].module, "complete");
        assert!(edges[0].is_violation());
        assert_eq!(edges[1].module, "value::unit");
        assert!(!edges[1].is_violation());
    }

    /// TC-175 step 6: `use crate::value;` binds `value`'s flat aggregate. The
    /// `use` fails (it names no submodule), and so does a later
    /// `value::UnitTable::foo`, resolved through the tracked binding to
    /// `value::unit` without naming it.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn use_binding_value_and_later_flat_paths_are_violations() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-value/src/value/mod.rs",
            "pub use unit::UnitTable;\n",
        );
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "use crate::value;\npub fn f() -> bool {\n    matches!(g(), value::UnitTable::Foo)\n}\n",
        );
        assert_eq!(
            violations_of(dir.path()),
            vec![("value".to_owned(), 1), ("value::unit".to_owned(), 3)]
        );
    }

    /// TC-175 step 6: a module bound by a `use`, renamed or not, is tracked:
    /// `use crate::complete as cp;` then `cp::ReaderAuthority::new()` fails
    /// on both lines, while `use crate::value::unit;` then
    /// `unit::UnitTable` resolves to the permitted, named submodule.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn later_paths_through_a_bound_module_are_classified() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "use crate::complete as cp;\nuse crate::value::unit;\n\
             pub fn f() {\n    let _ = cp::ReaderAuthority::new();\n    let _ = unit::UnitTable::default();\n}\n",
        );
        let edges = check_layer_edges(dir.path()).expect("scan runs");
        let lines = |module: &str| -> Vec<(usize, bool)> {
            edges
                .iter()
                .filter(|edge| edge.module == module)
                .map(|edge| (edge.line, edge.is_violation()))
                .collect()
        };
        assert_eq!(lines("complete"), vec![(1, true), (4, true)]);
        assert_eq!(lines("value::unit"), vec![(2, false), (5, false)]);
    }

    /// TC-175 step 6: a `use` inside a function body is shipped code and is
    /// scanned; one inside a `#[cfg(test)]` function is not.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn function_body_use_is_scanned() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "pub fn f() {\n    use crate::complete::ReaderAuthority;\n}\n\
             #[cfg(test)]\nfn t() {\n    use crate::value::stop::Stop;\n}\n",
        );
        assert_eq!(violations_of(dir.path()), vec![("complete".to_owned(), 2)]);
    }

    /// TC-175 step 6: a `crate::` path inside a macro invocation's arguments
    /// (`vec![crate::complete::X]`, `format!("{}", crate::value::stop::M)`) is
    /// scanned from the macro's tokens.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn crate_path_inside_macro_arguments_is_a_violation() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "pub fn f() {\n    let _ = vec![crate::complete::X];\n    let _ = format!(\"{}\", crate::value::stop::M);\n}\n",
        );
        assert_eq!(
            violations_of(dir.path()),
            vec![("complete".to_owned(), 2), ("value::stop".to_owned(), 3)]
        );
    }

    /// TC-175 step 6 / FR-068-AC-6 ("A `super::` or `self::` path is
    /// resolved relative to its file"): `self::super::super::complete::C`
    /// from `check/fixture.rs` resolves to `complete` and fails.
    #[trace("TC-175", "FR-068-AC-6")]
    #[test]
    fn self_then_super_path_resolves_relative_to_its_file() {
        let dir = layer_fixture_root();
        write(
            dir.path(),
            "fsl-semantics-check/src/check/fixture.rs",
            "pub fn f() -> self::super::super::complete::C {\n    todo!()\n}\n",
        );
        assert_eq!(violations_of(dir.path()), vec![("complete".to_owned(), 1)]);
        let current = vec!["check".to_owned(), "fixture".to_owned()];
        let raw: Vec<String> = ["self", "super", "family"]
            .into_iter()
            .map(str::to_owned)
            .collect();
        assert_eq!(
            resolve_relative_path(&raw, &current),
            vec!["check", "family"]
        );
    }
}
