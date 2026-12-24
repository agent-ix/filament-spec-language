// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-271 and FR-272 (ADR-032 DT-1 to DT-6): `arch-lint canonical-types`,
//! the gate that keeps one definition per canonical public type.
//!
//! **The canonical set (FR-271).** A canonical type carries, in its outer doc
//! comment, a line that reads exactly `filament:canonical` once the `///` marker
//! and surrounding whitespace are taken off. The set is exactly the tagged
//! definitions found in the scanned crates; no list of names is kept. A tag on
//! anything but a `pub` `struct`, `enum`, `union`, `trait` or `type` alias,
//! and a second tagged definition of one identifier, are `tag` findings.
//!
//! **Scanned set (DT-4).** From `cargo metadata`: the source root (the
//! directory of the target's `src_path`) of every library, binary and
//! proc-macro target of every workspace member, and the same for every
//! resolved package that FR-059's `graph::classify` assigns to an ecosystem
//! repository, and the shared leaves `filament-exact`, `filament-semantic-value`,
//! `filament-checked` and `filament-eval`
//! wherever they come from, each as its own ecosystem repository. Test, bench, example and
//! build-script targets are test or
//! build code, and test code under a root is excluded as `typestate_scan`
//! excludes it.
//!
//! **Rules.**
//! - `identifier` (DT-2): inside the workspace, a module-level `struct`,
//!   `enum`, `union`, `trait` or `type` alias with a canonical type's
//!   identifier, other than its tagged definition, whatever its visibility or
//!   shape, when the canonical definition is in a workspace member, or is
//!   the shared evaluation interface's `filament_eval::Evaluation`.
//! - `re-export` (DT-2): in a workspace member other than the owner crate,
//!   for a canonical type a workspace member owns, a `pub use` of its
//!   identifier rooted at another scanned crate, or that renames it with
//!   `as`, and a `pub use v::*` from another workspace crate that defines or
//!   re-exports the identifier. A path rooted at anything but a scanned
//!   crate is the crate's own, and its item is a namesake.
//! - `copy` (DT-3): across a repository boundary (the workspace and an
//!   ecosystem repository, or two ecosystem repositories), a definition with
//!   the canonical identifier, the same item kind and the same member names
//!   in the same order (field names, positions of tuple fields, variant names,
//!   trait method names). Documentation, attributes, visibility and member
//!   types are ignored.
//! - `checked-type` (FR-272-AC-10): a second FSL definition or export of a
//!   `filament-checked` type, with no tag needed (the `checked` module).

mod checked;
mod wire;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::io;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::str::FromStr;

use ix_trace_rs::implements;
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::graph;
use crate::walk::UseLeafKind;

use crate::error::Code;
use crate::typestate_scan::shipped_files;

/// A canonical-types metadata, wire-owner, or findings error.
#[derive(Debug, thiserror::Error)]
pub enum Error {
    /// Cargo metadata could not be spawned.
    #[error("canonical-types: cannot spawn cargo metadata: {source}")]
    CanonicalTypesSpawn {
        /// The process-spawn failure.
        #[source]
        source: io::Error,
    },
    /// Cargo metadata exited unsuccessfully.
    #[error("canonical-types: cargo metadata failed. stderr:\n{stderr}")]
    CanonicalTypesCargoMetadata {
        /// Captured standard error.
        stderr: String,
    },
    /// Cargo metadata output was not valid JSON.
    #[error("canonical-types: cargo metadata output is not JSON: {source}")]
    CanonicalTypesMetadataJson {
        /// The JSON parse failure.
        #[source]
        source: serde_json::Error,
    },
    /// Cargo metadata omitted a required field.
    #[error("canonical-types: cargo metadata output has no {what}")]
    CanonicalTypesMetadata {
        /// The missing metadata field.
        what: &'static str,
    },
    /// A wire owner did not resolve to exactly one source file.
    #[error("canonical-types: the owner of `{owner}` (module `{module}` of crate `{krate}`) resolves to {found} scanned files, not one")]
    CanonicalTypesWireOwner {
        /// The wire type whose owner is sought.
        owner: String,
        /// The owning crate name.
        krate: String,
        /// The owner module path.
        module: String,
        /// The number of matching files.
        found: usize,
    },
    /// The scan found canonical-type violations.
    #[error("{summary}")]
    CanonicalTypesFound {
        /// The findings, one per line.
        summary: String,
    },
    /// A shared Rust source walk could not complete.
    #[error(transparent)]
    SourceScan {
        /// The source-walk failure.
        #[from]
        source: crate::error::Error,
    },
}

type Result<T> = std::result::Result<T, Error>;

impl Error {
    /// The stable failure category.
    pub fn code(&self) -> Code {
        match self {
            Self::CanonicalTypesFound { .. } => Code::CanonicalTypes,
            Self::SourceScan { source } => source.code,
            _ => Code::InvalidMetadata,
        }
    }

    /// Content findings exit one; metadata and scan failures exit three.
    pub fn exit_code(&self) -> u8 {
        match self.code() {
            Code::CanonicalTypes => 1,
            _ => 3,
        }
    }
}

/// The fewest members a wire type or a strict struct has for `wire-mirror`
/// to compare them: a one-member set such as State's `{key}` names too many
/// unrelated structs. Tag a struct canonical to give it an owner instead.
const MIN_MIRROR_MEMBERS: usize = 2;

/// The doc line that marks a canonical type.
const TAG: &str = "filament:canonical";

/// The shared `no_std` leaf crates, each its own ecosystem repository,
/// named by the crate. They hold canonical types of the FSL core, so the gate
/// scans them wherever they are sourced from, as it scans IR's types. The
/// `copy` rule holds them against the code that runs the gate; their own
/// one-definition checks belong to their repositories.
const SHARED_LEAVES: [&str; 4] = [
    "filament-exact",
    "filament-semantic-value",
    "filament-checked",
    "filament-eval",
];

/// Target kinds whose sources are shipped code.
const SHIPPED_KINDS: [&str; 7] = [
    "lib",
    "rlib",
    "dylib",
    "cdylib",
    "staticlib",
    "proc-macro",
    "bin",
];

/// Which repository a scanned package belongs to.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Repository {
    /// A member of the workspace the gate runs in.
    Workspace,
    /// An ecosystem dependency, by the repository `graph::classify` gives.
    Ecosystem(&'static str),
}

/// One scanned package.
#[derive(Clone, Debug)]
pub struct Package {
    /// The package name.
    pub name: String,
    /// The crate name a path names it by (its library target's name).
    pub crate_name: String,
    /// Which repository it belongs to.
    pub repository: Repository,
    /// The source root of each shipped target.
    pub roots: Vec<PathBuf>,
}

/// The scanned packages, read from `cargo metadata --format-version 1`
/// output: the workspace members and the ecosystem dependencies.
#[ix_trace_rs::string_edge]
pub fn packages(metadata: &serde_json::Value) -> Result<Vec<Package>> {
    let malformed = |what: &'static str| Error::CanonicalTypesMetadata { what };
    let members: BTreeSet<&str> = metadata["workspace_members"]
        .as_array()
        .ok_or(malformed("workspace_members"))?
        .iter()
        .filter_map(serde_json::Value::as_str)
        .collect();
    let mut packages = Vec::new();
    for package in metadata["packages"]
        .as_array()
        .ok_or(malformed("packages"))?
    {
        let name = package["name"].as_str().ok_or(malformed("package name"))?;
        let id = package["id"].as_str().ok_or(malformed("package id"))?;
        let repository = if members.contains(id) {
            Repository::Workspace
        } else if let Some(leaf) = SHARED_LEAVES.iter().find(|leaf| **leaf == name) {
            Repository::Ecosystem(leaf)
        } else {
            match graph::classify(name, package["source"].as_str()) {
                Some(repo) => Repository::Ecosystem(repo.as_str()),
                None => continue,
            }
        };
        let mut roots = Vec::new();
        let mut crate_name = name.replace('-', "_");
        for target in package["targets"]
            .as_array()
            .ok_or(malformed("package targets"))?
        {
            let kinds: Vec<&str> = target["kind"]
                .as_array()
                .ok_or(malformed("target kind"))?
                .iter()
                .filter_map(serde_json::Value::as_str)
                .collect();
            if !kinds.iter().any(|kind| SHIPPED_KINDS.contains(kind)) {
                continue;
            }
            if kinds.iter().any(|kind| *kind != "bin") {
                if let Some(target_name) = target["name"].as_str() {
                    crate_name = target_name.replace('-', "_");
                }
            }
            let src_path = target["src_path"]
                .as_str()
                .ok_or(malformed("target src_path"))?;
            if let Some(root) = Path::new(src_path).parent() {
                roots.push(root.to_path_buf());
            }
        }
        roots.sort();
        roots.dedup();
        // A root under another root of the same package is scanned with it.
        let nested: Vec<PathBuf> = roots
            .iter()
            .filter(|root| {
                roots
                    .iter()
                    .any(|other| other != *root && root.starts_with(other))
            })
            .cloned()
            .collect();
        roots.retain(|root| !nested.contains(root));
        packages.push(Package {
            name: name.to_owned(),
            crate_name,
            repository,
            roots,
        });
    }
    Ok(packages)
}

/// `cargo metadata` for the workspace at `workspace_root`.
pub fn cargo_metadata(workspace_root: &Path) -> Result<serde_json::Value> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let output = Command::new(cargo)
        .args(["metadata", "--format-version", "1"])
        .current_dir(workspace_root)
        .output()
        .map_err(|source| Error::CanonicalTypesSpawn { source })?;
    if !output.status.success() {
        return Err(Error::CanonicalTypesCargoMetadata {
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        });
    }
    serde_json::from_slice(&output.stdout)
        .map_err(|source| Error::CanonicalTypesMetadataJson { source })
}

/// The kind of a type definition.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Kind {
    /// A `struct`.
    Struct,
    /// An `enum`.
    Enum,
    /// A `union`.
    Union,
    /// A `trait`.
    Trait,
    /// A `type` alias.
    Alias,
}

/// A source location.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Site {
    /// The file: relative to the workspace root when under it, else absolute.
    pub file: String,
    /// The 1-based line.
    pub line: usize,
}

impl fmt::Display for Site {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.file, self.line)
    }
}

/// One module-level type definition.
#[derive(Clone, Debug)]
struct Definition {
    ident: String,
    kind: Kind,
    members: Vec<String>,
    module: Vec<String>,
    public: bool,
    tagged: bool,
    site: Site,
    package: usize,
}

/// One `pub use` leaf.
#[derive(Clone, Debug)]
struct Reexport {
    /// The original identifier; empty for a glob.
    ident: String,
    /// Whether it is a glob (`pub use v::*`).
    glob: bool,
    /// The path's first segment.
    root: String,
    /// Module containing the public use item.
    module: Vec<String>,
    /// Module selected by a glob after its crate root.
    target_module: Vec<String>,
    renamed: bool,
    site: Site,
    package: usize,
}

/// Resolve globs to a fixed point over the selected modules. A cycle adds
/// no names of its own, and a sibling module never contributes by accident.
#[implements("FR-272-AC-1")]
fn exported_names(
    definitions: &[Definition],
    uses: &[Reexport],
    crates: &BTreeMap<&str, usize>,
) -> BTreeMap<(usize, Vec<String>), BTreeSet<String>> {
    let mut names = BTreeMap::<_, BTreeSet<String>>::new();
    let mut edges = Vec::new();
    for d in definitions.iter().filter(|d| d.public) {
        names
            .entry((d.package, d.module.clone()))
            .or_default()
            .insert(d.ident.clone());
    }
    for export in uses {
        let dest = (export.package, export.module.clone());
        if !export.glob {
            if !export.renamed {
                names.entry(dest).or_default().insert(export.ident.clone());
            }
            continue;
        }
        let mut package = export.package;
        let mut path = export.module.clone();
        match export.root.as_str() {
            "crate" => path.clear(),
            "self" => {}
            "super" => {
                path.pop();
            }
            root => {
                if let Some(index) = crates.get(root) {
                    package = *index;
                    path.clear();
                } else {
                    path.push(root.to_owned());
                }
            }
        }
        for part in &export.target_module {
            if part == "super" {
                path.pop();
            } else {
                path.push(part.clone());
            }
        }
        edges.push((dest, (package, path)));
    }
    loop {
        let mut changed = false;
        for (dest, source) in &edges {
            let Some(imported) = names.get(source).cloned() else {
                continue;
            };
            let local = names.entry(dest.clone()).or_default();
            let before = local.len();
            local.extend(imported);
            changed |= local.len() != before;
        }
        if !changed {
            return names;
        }
    }
}

/// Which rule a finding breaks.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Rule {
    /// FR-271: a misplaced or duplicated tag.
    Tag,
    /// DT-2: a second definition inside the workspace.
    Identifier,
    /// DT-2: a re-export not through the owner crate.
    Reexport,
    /// DT-3: a same-shaped copy across a repository boundary.
    Copy,
    /// FR-272-AC-6: a native format label written as a string literal
    /// outside the label catalog's file.
    WireLabel,
    /// FR-272-AC-7: a `json!` object that writes a transition identity.
    WireTransition,
    /// FR-272-AC-7: a `json!` object that writes a State locus.
    WireState,
    /// FR-272-AC-8: a strict struct whose member set is a canonical wire
    /// type's.
    WireMirror,
    /// FR-272-AC-10: a second FSL definition or export of a checked type.
    CheckedType,
    /// A `checked-type` allowance that has expired or matches nothing.
    CheckedAllowance,
}

impl fmt::Display for Rule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Tag => "tag",
            Self::Identifier => "identifier",
            Self::Reexport => "re-export",
            Self::Copy => "copy",
            Self::WireLabel => "wire-label",
            Self::WireTransition => "wire-transition",
            Self::WireState => "wire-state",
            Self::WireMirror => "wire-mirror",
            Self::CheckedType | Self::CheckedAllowance => "checked-type",
        })
    }
}

/// One violation.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Finding {
    /// The rule broken.
    pub rule: Rule,
    /// The canonical identifier, or for a misplaced tag the tagged item.
    pub ident: String,
    /// The canonical definition (the first tagged one for a duplicate tag);
    /// `None` for a misplaced tag.
    pub canonical: Option<Site>,
    /// The second item.
    pub other: Site,
}

impl fmt::Display for Finding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.rule == Rule::CheckedAllowance {
            return write!(
                f,
                "{}: {}: the allowance for `{}` has expired or matches nothing; remove it",
                self.other.file, self.rule, self.ident
            );
        }
        match &self.canonical {
            None if self.rule == Rule::CheckedType => write!(
                f,
                "{}: {}: `{}` is a retired checked-type name or a glob export of filament_checked",
                self.other, self.rule, self.ident
            ),
            Some(canonical) => write!(
                f,
                "{}: {}: `{}` defined at {canonical}, again at {}",
                self.other, self.rule, self.ident, self.other
            ),
            None => write!(
                f,
                "{}: {}: `{TAG}` on `{}`, which is not a pub struct, enum, union, trait or type alias",
                self.other, self.rule, self.ident
            ),
        }
    }
}

/// Whether `attrs` hold the tag as an outer doc line.
#[ix_trace_rs::string_edge]
fn tagged(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| {
        if !matches!(attr.style, syn::AttrStyle::Outer) || !attr.path().is_ident("doc") {
            return false;
        }
        let syn::Meta::NameValue(meta) = &attr.meta else {
            return false;
        };
        let syn::Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Str(text),
            ..
        }) = &meta.value
        else {
            return false;
        };
        text.value().lines().any(|line| line.trim() == TAG)
    })
}

fn field_names(fields: &syn::Fields) -> Vec<String> {
    fields
        .iter()
        .enumerate()
        .map(|(position, field)| {
            field
                .ident
                .as_ref()
                .map_or_else(|| position.to_string(), ToString::to_string)
        })
        .collect()
}

/// One file's definitions, re-exports and misplaced tags.
struct FileScan<'a> {
    file: &'a str,
    package: usize,
    module: Vec<String>,
    definitions: Vec<Definition>,
    reexports: Vec<Reexport>,
    misplaced: Vec<(String, Site)>,
}

impl FileScan<'_> {
    fn site(&self, node: &impl Spanned) -> Site {
        Site {
            file: self.file.to_owned(),
            line: node.span().start().line,
        }
    }

    fn define(
        &mut self,
        ident: &syn::Ident,
        kind: Kind,
        members: Vec<String>,
        vis: &syn::Visibility,
        attrs: &[syn::Attribute],
    ) {
        let public = matches!(vis, syn::Visibility::Public(_));
        let is_tagged = tagged(attrs);
        if is_tagged && !public {
            self.misplaced.push((ident.to_string(), self.site(ident)));
        }
        self.definitions.push(Definition {
            ident: ident.to_string(),
            kind,
            members,
            module: self.module.clone(),
            public,
            tagged: is_tagged,
            site: self.site(ident),
            package: self.package,
        });
    }

    /// A tag on an item that can never carry one.
    fn misplaced_tag(&mut self, attrs: &[syn::Attribute], name: String, node: &impl Spanned) {
        if tagged(attrs) {
            let site = self.site(node);
            self.misplaced.push((name, site));
        }
    }

    #[ix_trace_rs::string_edge]
    #[implements("FR-356-AC-10")]
    fn use_tree(&mut self, tree: &syn::UseTree) {
        for leaf in crate::walk::use_leaves(tree) {
            let prefix: Vec<String> = leaf.prefix.iter().map(ToString::to_string).collect();
            match leaf.kind {
                UseLeafKind::Name(name) => {
                    let ident = name.ident.to_string();
                    if ident != "self" {
                        self.reexport(ident, &prefix, false, &name.ident);
                    }
                }
                UseLeafKind::Rename(rename) => {
                    let ident = rename.ident.to_string();
                    if ident != "self" {
                        self.reexport(ident, &prefix, true, &rename.ident);
                    }
                }
                UseLeafKind::Glob(glob) => {
                    let site = self.site(glob);
                    self.reexports.push(Reexport {
                        ident: String::new(),
                        glob: true,
                        root: prefix.first().cloned().unwrap_or_default(),
                        module: self.module.clone(),
                        target_module: prefix.iter().skip(1).cloned().collect(),
                        renamed: false,
                        site,
                        package: self.package,
                    });
                }
            }
        }
    }

    fn reexport(&mut self, ident: String, prefix: &[String], renamed: bool, at: &syn::Ident) {
        let root = prefix.first().cloned().unwrap_or_default();
        let site = self.site(at);
        self.reexports.push(Reexport {
            ident,
            glob: false,
            root,
            module: self.module.clone(),
            target_module: Vec::new(),
            renamed,
            site,
            package: self.package,
        });
    }
}

impl<'ast> Visit<'ast> for FileScan<'_> {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if crate::walk::has_cfg_test(&node.attrs) {
            return;
        }
        self.misplaced_tag(&node.attrs, node.ident.to_string(), &node.ident);
        if node.content.is_some() {
            self.module.push(node.ident.to_string());
            syn::visit::visit_item_mod(self, node);
            self.module.pop();
        } else {
            syn::visit::visit_item_mod(self, node);
        }
    }

    fn visit_item(&mut self, node: &'ast syn::Item) {
        let skip = match node {
            syn::Item::Mod(item) => crate::walk::has_cfg_test(&item.attrs),
            syn::Item::Impl(item) => crate::walk::has_cfg_test(&item.attrs),
            syn::Item::Fn(item) => crate::walk::has_cfg_test(&item.attrs),
            _ => false,
        };
        if !skip {
            syn::visit::visit_item(self, node);
        }
    }

    fn visit_item_struct(&mut self, node: &'ast syn::ItemStruct) {
        if crate::walk::has_cfg_test(&node.attrs) {
            return;
        }
        self.define(
            &node.ident,
            Kind::Struct,
            field_names(&node.fields),
            &node.vis,
            &node.attrs,
        );
        syn::visit::visit_item_struct(self, node);
    }

    fn visit_item_enum(&mut self, node: &'ast syn::ItemEnum) {
        if crate::walk::has_cfg_test(&node.attrs) {
            return;
        }
        let members = node.variants.iter().map(|v| v.ident.to_string()).collect();
        self.define(&node.ident, Kind::Enum, members, &node.vis, &node.attrs);
        syn::visit::visit_item_enum(self, node);
    }

    fn visit_item_union(&mut self, node: &'ast syn::ItemUnion) {
        if crate::walk::has_cfg_test(&node.attrs) {
            return;
        }
        let members = node
            .fields
            .named
            .iter()
            .filter_map(|field| field.ident.as_ref().map(ToString::to_string))
            .collect();
        self.define(&node.ident, Kind::Union, members, &node.vis, &node.attrs);
        syn::visit::visit_item_union(self, node);
    }

    fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
        if crate::walk::has_cfg_test(&node.attrs) {
            return;
        }
        let members = node
            .items
            .iter()
            .filter_map(|item| match item {
                syn::TraitItem::Fn(method) => Some(method.sig.ident.to_string()),
                _ => None,
            })
            .collect();
        self.define(&node.ident, Kind::Trait, members, &node.vis, &node.attrs);
        syn::visit::visit_item_trait(self, node);
    }

    fn visit_item_type(&mut self, node: &'ast syn::ItemType) {
        if crate::walk::has_cfg_test(&node.attrs) {
            return;
        }
        self.define(&node.ident, Kind::Alias, Vec::new(), &node.vis, &node.attrs);
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        self.misplaced_tag(&node.attrs, node.sig.ident.to_string(), &node.sig.ident);
        // Items inside a body are not module-level: only tags are read there.
        let mut inner = FileScan {
            file: self.file,
            package: self.package,
            module: self.module.clone(),
            definitions: Vec::new(),
            reexports: Vec::new(),
            misplaced: Vec::new(),
        };
        syn::visit::visit_item_fn(&mut inner, node);
        self.misplaced.extend(inner.misplaced);
        self.misplaced.extend(
            inner
                .definitions
                .into_iter()
                .filter(|definition| definition.tagged && definition.public)
                .map(|definition| (definition.ident, definition.site)),
        );
    }

    fn visit_item_const(&mut self, node: &'ast syn::ItemConst) {
        self.misplaced_tag(&node.attrs, node.ident.to_string(), &node.ident);
        syn::visit::visit_item_const(self, node);
    }

    fn visit_item_static(&mut self, node: &'ast syn::ItemStatic) {
        self.misplaced_tag(&node.attrs, node.ident.to_string(), &node.ident);
        syn::visit::visit_item_static(self, node);
    }

    fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
        if crate::walk::has_cfg_test(&node.attrs) {
            return;
        }
        if matches!(node.vis, syn::Visibility::Public(_)) {
            self.use_tree(&node.tree);
        }
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        // Items in an `impl` are associated, not module-level: only tags are
        // read there.
        for item in &node.items {
            match item {
                syn::ImplItem::Fn(method) => {
                    self.misplaced_tag(
                        &method.attrs,
                        method.sig.ident.to_string(),
                        &method.sig.ident,
                    );
                }
                syn::ImplItem::Type(ty) => {
                    self.misplaced_tag(&ty.attrs, ty.ident.to_string(), &ty.ident);
                }
                syn::ImplItem::Const(constant) => {
                    self.misplaced_tag(
                        &constant.attrs,
                        constant.ident.to_string(),
                        &constant.ident,
                    );
                }
                _ => {}
            }
        }
    }

    fn visit_field(&mut self, node: &'ast syn::Field) {
        let name = node
            .ident
            .as_ref()
            .map_or_else(|| "<tuple field>".to_owned(), ToString::to_string);
        self.misplaced_tag(&node.attrs, name, node);
        syn::visit::visit_field(self, node);
    }

    fn visit_variant(&mut self, node: &'ast syn::Variant) {
        self.misplaced_tag(&node.attrs, node.ident.to_string(), &node.ident);
        syn::visit::visit_variant(self, node);
    }

    fn visit_trait_item(&mut self, node: &'ast syn::TraitItem) {
        match node {
            syn::TraitItem::Fn(method) => {
                self.misplaced_tag(
                    &method.attrs,
                    method.sig.ident.to_string(),
                    &method.sig.ident,
                );
            }
            syn::TraitItem::Type(ty) => {
                self.misplaced_tag(&ty.attrs, ty.ident.to_string(), &ty.ident);
            }
            syn::TraitItem::Const(constant) => {
                self.misplaced_tag(&constant.attrs, constant.ident.to_string(), &constant.ident);
            }
            _ => {}
        }
    }
}

/// A wire type's owner: the type's crate and module path, read from
/// `std::any::type_name`, and the type's name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WireOwner {
    name: String,
    krate: String,
    module: Vec<String>,
}

impl WireOwner {
    /// The owner of the type named `name` in `module` of `krate`.
    pub fn new(krate: &str, module: &[&str], name: &str) -> Self {
        Self {
            name: name.to_owned(),
            krate: krate.to_owned(),
            module: module.iter().map(|part| (*part).to_owned()).collect(),
        }
    }
}

/// The owners the wire rules (FR-272-AC-6 to AC-9) hold every other file to.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WireOwners {
    labels: Vec<String>,
    label: WireOwner,
    transition: WireOwner,
    state: WireOwner,
}

impl WireOwners {
    /// Owners for `labels`, whose literals only `label`'s file may write, and
    /// the transition and State types whose objects only their files may
    /// write.
    pub fn new(labels: &[&str], label: WireOwner, transition: WireOwner, state: WireOwner) -> Self {
        Self {
            labels: labels.iter().map(|label| (*label).to_owned()).collect(),
            label,
            transition,
            state,
        }
    }

    /// The owners the repository declares: every label of the catalog, and
    /// the files of the types that own the catalog, the transition identity
    /// and the State locus, read from the types' own paths.
    #[implements("FR-272-AC-9")]
    pub fn declared() -> Self {
        Self {
            labels: declared_wire_labels(),
            label: WireOwner::new("fsl_foundation", &["wire_format"], "WireFormat"),
            transition: WireOwner::new(
                "fsl_replay_base",
                &["shared_wire", "transition"],
                "TransitionIdentity",
            ),
            state: WireOwner::new("fsl_replay_base", &["shared_wire", "state"], "StateLocus"),
        }
    }
}

// Read FR-272's declared catalog without linking arch-lint to a product crate.
const WIRE_FORMAT_SOURCE: &str = include_str!("../../fsl-foundation/src/wire_format.rs");

fn declared_wire_labels() -> Vec<String> {
    let source = proc_macro2::TokenStream::from_str(WIRE_FORMAT_SOURCE)
        .expect("wire-format source parses as tokens");
    let tokens: Vec<_> = source.into_iter().collect();
    let catalog = tokens.windows(3).find_map(|window| match window {
        [proc_macro2::TokenTree::Ident(name), proc_macro2::TokenTree::Punct(bang), proc_macro2::TokenTree::Group(body)]
            if name == "formats" && bang.as_char() == '!' && body.delimiter() == proc_macro2::Delimiter::Brace =>
        {
            Some(body.stream())
        }
        _ => None,
    }).expect("wire-format source declares formats! catalog");
    let tokens: Vec<_> = catalog.into_iter().collect();
    tokens
        .windows(3)
        .filter_map(|window| match window {
            [proc_macro2::TokenTree::Punct(eq), proc_macro2::TokenTree::Punct(gt), literal]
                if eq.as_char() == '=' && gt.as_char() == '>' =>
            {
                wire::string_of(literal)
            }
            _ => None,
        })
        .collect()
}

/// Everything one run finds, with the packages it scanned.
#[derive(Debug)]
pub struct Report {
    /// The scanned packages.
    pub packages: Vec<Package>,
    /// The canonical set: each tagged identifier and its definition.
    pub canonical: BTreeMap<String, Site>,
    /// Every finding, sorted.
    pub findings: Vec<Finding>,
}

/// FR-271 and FR-272 over `packages`; files under `workspace_root` are named
/// relative to it.
#[ix_trace_rs::string_edge]
pub fn scan(workspace_root: &Path, packages: Vec<Package>) -> Result<Report> {
    scan_with(workspace_root, packages, Some(&WireOwners::declared()))
}

/// The module path represented by a physical Rust source file below a target
/// root. Inline modules are added by `FileScan` while it visits the file.
#[implements("FR-272-AC-1")]
fn source_module_path(root: &str, file: &str) -> Vec<String> {
    let file = Path::new(file);
    let relative = file.strip_prefix(root).unwrap_or(file);
    let mut module: Vec<String> = relative
        .parent()
        .into_iter()
        .flat_map(Path::components)
        .filter_map(|component| component.as_os_str().to_str().map(str::to_owned))
        .collect();
    if !matches!(
        relative.file_stem().and_then(|stem| stem.to_str()),
        Some("lib" | "main" | "mod") | None
    ) {
        if let Some(stem) = relative.file_stem().and_then(|stem| stem.to_str()) {
            module.push(stem.to_owned());
        }
    }
    module
}

/// Retain the logical namespace of each declaration, including inline modules
/// and files mounted by `#[path]`. A shared file may have multiple mounts.
#[implements("FR-272-AC-1")]
fn source_module_paths(
    workspace: &Path,
    root: &str,
    files: &[(String, syn::File)],
) -> BTreeMap<String, BTreeSet<Vec<String>>> {
    use crate::walk::ModuleLocation;
    let sources: BTreeMap<_, _> = files
        .iter()
        .map(|(name, ast)| (workspace.join(name), (name, ast.items.as_slice())))
        .collect();
    let mut paths = BTreeMap::<String, BTreeSet<Vec<String>>>::new();
    let mut pending = Vec::new();
    let dir = workspace.join(root);
    for (file, (name, items)) in &sources {
        if file.parent() == Some(dir.as_path())
            && matches!(
                file.file_name().and_then(|s| s.to_str()),
                Some("lib.rs" | "main.rs")
            )
        {
            paths.entry((*name).clone()).or_default().insert(Vec::new());
            pending.push((
                ModuleLocation::root(file),
                Vec::new(),
                *items,
                vec![file.clone()],
            ));
        }
    }
    while let Some((location, module, items, ancestors)) = pending.pop() {
        for item in items {
            let syn::Item::Mod(child) = item else {
                continue;
            };
            if crate::walk::has_cfg_test(&child.attrs) {
                continue;
            }
            let mut logical = module.clone();
            logical.push(child.ident.to_string());
            if let Some((_, body)) = &child.content {
                pending.push((location.inline(child), logical, body, ancestors.clone()));
                continue;
            }
            let Ok(next) = location.file(child) else {
                continue;
            };
            let mut file = PathBuf::new();
            for part in next.source.components() {
                if part == Component::ParentDir {
                    file.pop();
                } else {
                    file.push(part);
                }
            }
            let Some((name, items)) = sources.get(&file) else {
                continue;
            };
            if ancestors.contains(&file) {
                continue;
            }
            if paths
                .entry((*name).clone())
                .or_default()
                .insert(logical.clone())
            {
                let mut parents = ancestors.clone();
                parents.push(file);
                pending.push((next, logical, *items, parents));
            }
        }
    }
    paths
}

/// [`scan`] with the wire rules' owners given; `None` runs the older rules
/// alone, for a tree that holds no wire owners.
#[ix_trace_rs::string_edge]
#[implements("FR-272-AC-1")]
pub fn scan_with(
    workspace_root: &Path,
    packages: Vec<Package>,
    wire: Option<&WireOwners>,
) -> Result<Report> {
    let mut definitions = Vec::new();
    let mut reexports = Vec::new();
    let mut misplaced = Vec::new();
    let mut files = Vec::new();
    for (index, package) in packages.iter().enumerate() {
        for root in &package.roots {
            let relative = root.strip_prefix(workspace_root).unwrap_or(root);
            let dir = relative.to_string_lossy().into_owned();
            let source_files = shipped_files(workspace_root, &[dir.as_str()])?;
            let module_paths = source_module_paths(workspace_root, &dir, &source_files);
            for (file, ast) in source_files {
                let modules = module_paths
                    .get(&file)
                    .cloned()
                    .unwrap_or_else(|| BTreeSet::from([source_module_path(&dir, &file)]));
                for module in modules {
                    let mut scan = FileScan {
                        file: &file,
                        package: index,
                        module,
                        definitions: Vec::new(),
                        reexports: Vec::new(),
                        misplaced: Vec::new(),
                    };
                    scan.visit_file(&ast);
                    definitions.extend(scan.definitions);
                    reexports.extend(scan.reexports);
                    misplaced.extend(scan.misplaced);
                }
                files.push((index, dir.clone(), file, ast));
            }
        }
    }
    let mut findings: BTreeSet<Finding> = misplaced
        .into_iter()
        .map(|(ident, other)| Finding {
            rule: Rule::Tag,
            ident,
            canonical: None,
            other,
        })
        .collect();

    // The canonical set: the first tagged public definition of each
    // identifier; each further one is a duplicate tag.
    let mut canonical: BTreeMap<&str, &Definition> = BTreeMap::new();
    for definition in definitions.iter().filter(|d| d.tagged && d.public) {
        match canonical.get(definition.ident.as_str()) {
            Some(first) => {
                findings.insert(Finding {
                    rule: Rule::Tag,
                    ident: definition.ident.clone(),
                    canonical: Some(first.site.clone()),
                    other: definition.site.clone(),
                });
            }
            None => {
                canonical.insert(&definition.ident, definition);
            }
        }
    }

    for definition in &definitions {
        let Some(owner) = canonical.get(definition.ident.as_str()) else {
            continue;
        };
        if definition.tagged {
            continue;
        }
        let home = packages[owner.package].repository;
        let here = packages[definition.package].repository;
        // FR-272 also reserves the shared evaluation interface's name in
        // FSL; other shared-leaf boundary types retain the copy rule.
        let evaluation_interface =
            packages[owner.package].name == "filament-eval" && owner.ident == "Evaluation";
        let rule = if here == Repository::Workspace
            && (home == Repository::Workspace || evaluation_interface)
        {
            Some(Rule::Identifier)
        } else if home != here
            && definition.kind == owner.kind
            && definition.members == owner.members
        {
            Some(Rule::Copy)
        } else {
            None
        };
        if let Some(rule) = rule {
            findings.insert(Finding {
                rule,
                ident: definition.ident.clone(),
                canonical: Some(owner.site.clone()),
                other: definition.site.clone(),
            });
        }
    }

    // A re-export's root is a crate only when it names a scanned package;
    // any other root (`crate`, `self`, `super`, a child module) is local, so
    // the item is the crate's own namesake, which the `identifier` rule
    // reports at its definition. DT-2 applies inside the owning repository
    // only: a canonical type owned by an ecosystem crate is reached through
    // that repository's facade, never reported here (DT-5).
    let crates: BTreeMap<&str, usize> = packages
        .iter()
        .enumerate()
        .map(|(index, package)| (package.crate_name.as_str(), index))
        .collect();
    let exported = exported_names(&definitions, &reexports, &crates);
    let in_workspace = |package: usize| packages[package].repository == Repository::Workspace;
    for reexport in &reexports {
        let Some(&root) = crates.get(reexport.root.as_str()) else {
            continue;
        };
        if !in_workspace(reexport.package) {
            continue;
        }
        if reexport.glob {
            // `pub use v::*`: every canonical identifier `v` defines or
            // re-exports by name comes through it.
            for (ident, owner) in &canonical {
                if !in_workspace(owner.package)
                    || owner.package == reexport.package
                    || owner.package == root
                {
                    continue;
                }
                let carried = exported
                    .get(&(root, reexport.target_module.clone()))
                    .is_some_and(|names| names.contains(*ident));
                if carried {
                    findings.insert(Finding {
                        rule: Rule::Reexport,
                        ident: (*ident).to_owned(),
                        canonical: Some(owner.site.clone()),
                        other: reexport.site.clone(),
                    });
                }
            }
            continue;
        }
        let Some(owner) = canonical.get(reexport.ident.as_str()) else {
            continue;
        };
        if !in_workspace(owner.package) || reexport.package == owner.package {
            continue;
        }
        if reexport.renamed || root != owner.package {
            findings.insert(Finding {
                rule: Rule::Reexport,
                ident: reexport.ident.clone(),
                canonical: Some(owner.site.clone()),
                other: reexport.site.clone(),
            });
        }
    }

    checked::check(workspace_root, &packages, &files, &mut findings);

    if let Some(owners) = wire {
        wire_findings(&packages, &files, &canonical, owners, &mut findings)?;
    }

    let canonical = canonical
        .into_iter()
        .map(|(ident, definition)| (ident.to_owned(), definition.site.clone()))
        .collect();
    Ok(Report {
        packages,
        canonical,
        findings: findings.into_iter().collect(),
    })
}

/// The one scanned file `owner`'s path names: `<root>/<module>.rs` or
/// `<root>/<module>/mod.rs` of the crate (`lib.rs` or `main.rs` for the
/// crate root).
#[implements("FR-272-AC-9")]
fn owner_file(
    owner: &WireOwner,
    packages: &[Package],
    files: &[(usize, String, String, syn::File)],
) -> Result<Option<Site>> {
    // A workspace that does not declare the owner's crate cannot hold the
    // type, so the rule that crate owns has nothing to hold there.
    if !packages
        .iter()
        .any(|package| package.crate_name == owner.krate)
    {
        return Ok(None);
    }
    let mut found = Vec::new();
    for (index, dir, file, _) in files {
        if packages[*index].crate_name != owner.krate {
            continue;
        }
        let mut base = PathBuf::from(dir);
        base.extend(&owner.module);
        let candidates = if owner.module.is_empty() {
            vec![base.join("lib.rs"), base.join("main.rs")]
        } else {
            vec![base.with_extension("rs"), base.join("mod.rs")]
        };
        if candidates
            .iter()
            .any(|candidate| Path::new(file) == candidate)
        {
            found.push(file.clone());
        }
    }
    match found.as_slice() {
        [file] => Ok(Some(Site {
            file: file.clone(),
            line: 1,
        })),
        _ => Err(Error::CanonicalTypesWireOwner {
            owner: owner.name.clone(),
            krate: owner.krate.clone(),
            module: owner.module.join("::"),
            found: found.len(),
        }),
    }
}

/// FR-272-AC-6 to AC-9 over the files of workspace members.
#[implements("FR-272-AC-6", "FR-272-AC-7", "FR-272-AC-8", "FR-272-AC-9")]
fn wire_findings(
    packages: &[Package],
    files: &[(usize, String, String, syn::File)],
    canonical: &BTreeMap<&str, &Definition>,
    owners: &WireOwners,
    findings: &mut BTreeSet<Finding>,
) -> Result<()> {
    let label = owner_file(&owners.label, packages, files)?;
    let transition = owner_file(&owners.transition, packages, files)?;
    let state = owner_file(&owners.state, packages, files)?;
    let labels: BTreeSet<&str> = owners.labels.iter().map(String::as_str).collect();
    let mut shapes = Vec::new();
    let mut consts = Vec::new();
    for (index, _, file, ast) in files {
        if packages[*index].repository != Repository::Workspace {
            continue;
        }
        let owned = (
            label.as_ref().is_none_or(|owner| *file == owner.file),
            transition.as_ref().is_none_or(|owner| *file == owner.file),
            state.as_ref().is_none_or(|owner| *file == owner.file),
        );
        let mut visit = wire::WireVisit::new(file, &labels, owned);
        visit.visit_file(ast);
        for hit in visit.hits {
            let owner = match hit.rule {
                Rule::WireLabel => &label,
                Rule::WireTransition => &transition,
                _ => &state,
            };
            findings.insert(Finding {
                rule: hit.rule,
                ident: hit.written,
                canonical: owner.clone(),
                other: hit.site,
            });
        }
        shapes.extend(visit.shapes);
        consts.extend(visit.consts);
    }
    // A canonical wire type's members: its serde names when it derives
    // `Deserialize`, else its `MEMBERS` const.
    let mut wire_types = Vec::new();
    for (ident, definition) in canonical {
        let names = shapes
            .iter()
            .find(|shape| shape.tagged && shape.ident == *ident && !shape.flattened)
            .map(|shape| shape.names.clone())
            .or_else(|| {
                consts
                    .iter()
                    .find(|constant| constant.ident == *ident)
                    .map(|constant| constant.names.clone())
            });
        if let Some(names) = names.filter(|names| names.len() >= MIN_MIRROR_MEMBERS) {
            wire_types.push((*ident, names, &definition.site));
        }
    }
    for shape in shapes.iter().filter(|shape| {
        !shape.tagged && shape.strict && !shape.flattened && shape.names.len() >= MIN_MIRROR_MEMBERS
    }) {
        for (ident, names, site) in &wire_types {
            if *names == shape.names {
                findings.insert(Finding {
                    rule: Rule::WireMirror,
                    ident: (*ident).to_owned(),
                    canonical: Some((*site).clone()),
                    other: shape.site.clone(),
                });
            }
        }
    }
    Ok(())
}

/// `arch-lint canonical-types --fsl <workspace>`: every finding over the
/// workspace at `workspace_root`, or a one-line summary.
pub fn run(workspace_root: &Path) -> Result<String> {
    let metadata = cargo_metadata(workspace_root)?;
    summarize(workspace_root, packages(&metadata)?)
}

/// [`scan`], as the command reports it: every finding as an error, or a
/// one-line summary.
pub fn summarize(workspace_root: &Path, packages: Vec<Package>) -> Result<String> {
    summarize_with(workspace_root, packages, Some(&WireOwners::declared()))
}

/// [`summarize`] with the wire rules' owners given.
pub fn summarize_with(
    workspace_root: &Path,
    packages: Vec<Package>,
    wire: Option<&WireOwners>,
) -> Result<String> {
    let report = scan_with(workspace_root, packages, wire)?;
    if report.findings.is_empty() {
        return Ok(format!(
            "canonical-types: {} packages scanned; every canonical type has one definition.\n",
            report.packages.len()
        ));
    }
    Err(Error::CanonicalTypesFound {
        summary: report
            .findings
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("\n"),
    })
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::sync::OnceLock;

    use ix_trace_rs::trace;
    use serde_json::json;

    use super::*;

    const IR_SOURCE: &str =
        "git+https://github.com/agent-ix/filament-contract-ir?branch=main#ea63488";
    const FSL_SOURCE: &str =
        "git+https://github.com/agent-ix/filament-spec-language?branch=main#e3fef8d";
    const EXACT_SOURCE: &str = "git+https://github.com/agent-ix/filament-exact?branch=main#1098e44";

    /// A fixture workspace: source files in a temporary directory and the
    /// `cargo metadata` output that describes them.
    struct Fixture {
        dir: tempfile::TempDir,
        members: Vec<String>,
        packages: Vec<serde_json::Value>,
    }

    impl Fixture {
        fn new() -> Self {
            Self {
                dir: tempfile::tempdir().expect("temporary directory"),
                members: Vec::new(),
                packages: Vec::new(),
            }
        }

        fn file(&mut self, path: &str, source: &str) -> &mut Self {
            let path = self.dir.path().join(path);
            fs::create_dir_all(path.parent().expect("a parent directory")).expect("create");
            fs::write(path, source).expect("write");
            self
        }

        fn package(&mut self, name: &str, source: Option<&str>, kind: &str, src_path: &str) {
            let id = format!("{name} 0.1.0");
            self.packages.push(json!({
                "name": name,
                "id": id,
                "source": source,
                "targets": [{
                    "name": name,
                    "kind": [kind],
                    "src_path": self.dir.path().join(src_path),
                }],
            }));
            if source.is_none() {
                self.members.push(id);
            }
        }

        /// A workspace member with a library target at `<name>/src/lib.rs`.
        fn member(&mut self, name: &str, lib: &str) -> &mut Self {
            let src_path = format!("{name}/src/lib.rs");
            self.file(&src_path, lib);
            self.package(name, None, "lib", &src_path);
            self
        }

        /// A resolved dependency with a library at `<name>/src/lib.rs`.
        fn dependency(&mut self, name: &str, source: &str, lib: &str) -> &mut Self {
            let src_path = format!("{name}/src/lib.rs");
            self.file(&src_path, lib);
            self.package(name, Some(source), "lib", &src_path);
            self
        }

        fn metadata(&self) -> serde_json::Value {
            json!({"workspace_members": self.members, "packages": self.packages})
        }

        fn packages(&self) -> Vec<Package> {
            packages(&self.metadata()).expect("metadata reads")
        }

        fn findings(&self) -> Vec<Finding> {
            scan_with(self.dir.path(), self.packages(), None)
                .expect("scan runs")
                .findings
        }
    }

    fn site(file: &str, line: usize) -> Site {
        Site {
            file: file.to_owned(),
            line,
        }
    }

    fn finding(rule: Rule, ident: &str, canonical: Option<Site>, other: Site) -> Finding {
        Finding {
            rule,
            ident: ident.to_owned(),
            canonical,
            other,
        }
    }

    fn current_workspace_findings() -> &'static [Finding] {
        static FINDINGS: OnceLock<Vec<Finding>> = OnceLock::new();
        FINDINGS.get_or_init(|| {
            let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .and_then(Path::parent)
                .expect("arch-lint has a workspace root parent");
            let metadata = cargo_metadata(workspace_root).expect("workspace metadata");
            scan(
                workspace_root,
                packages(&metadata).expect("workspace packages"),
            )
            .expect("canonical type scan")
            .findings
        })
    }

    fn renamed_namesake_is_reported_then_cleared(
        ident: &str,
        replacement: &str,
        production_file: &str,
    ) {
        let canonical = format!("/// filament:canonical\npub struct {ident} {{ pub value: u8 }}\n");
        let mut fixture = Fixture::new();
        fixture
            .member("filament-exact", &canonical)
            .member("fsl-namesake", &format!("pub struct {ident};\n"));
        assert_eq!(
            fixture.findings(),
            vec![finding(
                Rule::Identifier,
                ident,
                Some(site("filament-exact/src/lib.rs", 2)),
                site("fsl-namesake/src/lib.rs", 1),
            )],
            "the old identifier {ident} must be reported at its independent source locus",
        );
        fixture.file(
            "fsl-namesake/src/lib.rs",
            &format!("pub struct {replacement};\n"),
        );
        assert_eq!(fixture.findings(), vec![], "renamed {ident}");
        let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("arch-lint has a workspace root parent");
        let production_source = fs::read_to_string(workspace_root.join(production_file))
            .expect("production source file exists");
        assert!(
            production_source.contains(&format!("pub enum {replacement}"))
                || production_source.contains(&format!("pub struct {replacement}")),
            "production definition {replacement} must exist in {production_file}",
        );
        assert!(
            !current_workspace_findings().iter().any(|found| {
                found.rule == Rule::Identifier
                    && found.ident == ident
                    && Path::new(&found.other.file).ends_with(production_file)
            }),
            "the production {production_file} must not retain identifier {ident}",
        );
    }

    fn assert_no_reexport_finding(ident: &str) {
        assert!(
            !current_workspace_findings().iter().any(|found| {
                found.rule == Rule::Reexport
                    && found.ident == ident
                    && Path::new(&found.other.file).ends_with("fsl-replay/src/lib.rs")
            }),
            "the gate must report no re-export finding for {ident} in fsl-replay/src/lib.rs",
        );
    }

    /// Whether a top-level `pub use <owner>::…` in `source` takes `name`
    /// from that crate's root under its own name, alone or in a group.
    fn reexports_from_root(source: &str, owner: &str, name: &str) -> bool {
        let named =
            |tree: &syn::UseTree| matches!(tree, syn::UseTree::Name(leaf) if leaf.ident == name);
        syn::parse_file(source)
            .expect("the source parses")
            .items
            .iter()
            .any(|item| {
                let syn::Item::Use(item) = item else {
                    return false;
                };
                let syn::UseTree::Path(path) = &item.tree else {
                    return false;
                };
                matches!(item.vis, syn::Visibility::Public(_))
                    && path.ident == owner
                    && match &*path.tree {
                        syn::UseTree::Group(group) => group.items.iter().any(named),
                        leaf => named(leaf),
                    }
            })
    }

    const TAGGED_METER: &str =
        "/// A meter.\n/// filament:canonical\n/// Counts work.\npub struct Meter {\n    pub used: u64,\n}\n";

    /// TC-746 steps 1 and 2: the tag line anywhere in the doc comment puts
    /// a type in the set; a removed, plain-comment or longer tag line does
    /// not.
    #[test]
    #[trace("TC-746", "FR-271-AC-1")]
    fn tc_746_the_tag_line_defines_the_canonical_set() {
        let mut fixture = Fixture::new();
        fixture
            .member("a", TAGGED_METER)
            .member("b", "struct Meter;\n");
        assert_eq!(
            fixture.findings(),
            vec![finding(
                Rule::Identifier,
                "Meter",
                Some(site("a/src/lib.rs", 4)),
                site("b/src/lib.rs", 1)
            )]
        );
        for untagged in [
            "/// A meter.\npub struct Meter {\n    pub used: u64,\n}\n",
            "// filament:canonical\npub struct Meter {\n    pub used: u64,\n}\n",
            "/// filament:canonical type\npub struct Meter {\n    pub used: u64,\n}\n",
        ] {
            let mut fixture = Fixture::new();
            fixture.member("a", untagged).member("b", "struct Meter;\n");
            assert_eq!(fixture.findings(), vec![], "{untagged}");
        }
    }

    /// TC-746 steps 3 and 4: a tag on a `pub fn`, a private struct or a
    /// field is a `tag` finding; two tagged definitions are one.
    #[test]
    #[trace("TC-746", "FR-271-AC-2")]
    fn tc_746_misplaced_and_duplicate_tags_are_findings() {
        for (source, item, line) in [
            ("/// filament:canonical\npub fn plant() {}\n", "plant", 2),
            ("/// filament:canonical\nstruct Hidden;\n", "Hidden", 2),
            (
                "pub struct Holder {\n    /// filament:canonical\n    pub field: u8,\n}\n",
                "field",
                2,
            ),
        ] {
            let mut fixture = Fixture::new();
            fixture.member("a", source);
            assert_eq!(
                fixture.findings(),
                vec![finding(Rule::Tag, item, None, site("a/src/lib.rs", line))],
                "{source}"
            );
        }
        let mut fixture = Fixture::new();
        fixture.member("a", TAGGED_METER).member("b", TAGGED_METER);
        assert_eq!(
            fixture.findings(),
            vec![finding(
                Rule::Tag,
                "Meter",
                Some(site("a/src/lib.rs", 4)),
                site("b/src/lib.rs", 4)
            )]
        );
    }

    /// A fixture whose crate K tags `pub enum Value` in a private module
    /// and re-exports it at its root, and tags `pub struct Outcome`.
    fn k_fixture() -> Fixture {
        let mut fixture = Fixture::new();
        fixture
            .member("k", "mod value;\npub use self::value::{Outcome, Value};\n")
            .file(
                "k/src/value.rs",
                "/// filament:canonical\npub enum Value {\n    A,\n    B,\n}\n\
                 /// filament:canonical\npub struct Outcome {\n    pub done: bool,\n}\n",
            );
        fixture
    }

    fn k_value() -> Option<Site> {
        Some(site("k/src/value.rs", 2))
    }

    /// TC-747 step 1: namesakes at any visibility and depth, re-exports
    /// through another crate or under another name, and a `[[bin]]`
    /// member's namesake are findings; an associated type, test code and a
    /// re-export through the owner are not.
    #[test]
    #[trace("TC-747", "FR-272-AC-1")]
    fn tc_747_identifier_and_reexport_rules() {
        let w = "w/src/lib.rs";
        for (source, expected) in [
            (
                "struct Value;\n",
                vec![finding(Rule::Identifier, "Value", k_value(), site(w, 1))],
            ),
            (
                "mod nested {\n    pub(crate) enum Value {\n        X,\n    }\n}\n",
                vec![finding(Rule::Identifier, "Value", k_value(), site(w, 2))],
            ),
            (
                "struct V;\nimpl<'de> Visitor<'de> for V {\n    type Value = T;\n}\n",
                vec![],
            ),
            ("#[cfg(test)]\nmod tests {\n    struct Value;\n}\n", vec![]),
            (
                "pub use v::Value;\n",
                vec![finding(Rule::Reexport, "Value", k_value(), site(w, 1))],
            ),
            (
                "pub use k::Value as Datum;\n",
                vec![finding(Rule::Reexport, "Value", k_value(), site(w, 1))],
            ),
            ("pub use k::Value;\n", vec![]),
            (
                "pub use v::*;\n",
                vec![finding(Rule::Reexport, "Value", k_value(), site(w, 1))],
            ),
        ] {
            let mut fixture = k_fixture();
            fixture
                .member("v", "pub use k::Value;\n")
                .member("w", source);
            assert_eq!(fixture.findings(), expected, "{source}");
        }
        // A crate re-exporting its own namesake from a child module: the
        // namesake is the finding, not the re-export.
        let mut fixture = k_fixture();
        fixture
            .member("w", "mod m;\npub use m::Value;\n")
            .file("w/src/m.rs", "pub struct Value;\n");
        assert_eq!(
            fixture.findings(),
            vec![finding(
                Rule::Identifier,
                "Value",
                k_value(),
                site("w/src/m.rs", 1)
            )]
        );
        let mut fixture = k_fixture();
        fixture.file("tool/main.rs", "struct Outcome;\nfn main() {}\n");
        fixture.package("tool", None, "bin", "tool/main.rs");
        assert_eq!(
            fixture.findings(),
            vec![finding(
                Rule::Identifier,
                "Outcome",
                Some(site("k/src/value.rs", 7)),
                site("tool/main.rs", 1)
            )]
        );
    }

    const TAGGED_OPERATOR: &str =
        "/// filament:canonical\npub enum ComparisonOperator {\n    Less,\n    LessOrEqual,\n    Equal,\n}\n";

    /// TC-747 step 2: a same-shaped copy in an ecosystem package is a
    /// `copy` finding whatever its docs, attributes, visibility and member
    /// types; a different name, order or kind is not, and a package outside
    /// the ecosystem is not scanned.
    #[test]
    #[trace("TC-747", "FR-272-AC-2")]
    fn tc_747_copy_rule_across_the_ecosystem() {
        let e = "filament-contract-model/src/lib.rs";
        let copy = |line| {
            vec![finding(
                Rule::Copy,
                "ComparisonOperator",
                Some(site("k/src/lib.rs", 2)),
                site(e, line),
            )]
        };
        for (source, expected) in [
            (
                "pub enum ComparisonOperator { Less, LessOrEqual, Equal }\n",
                copy(1),
            ),
            (
                "/// Other docs.\n#[derive(Debug)]\nenum ComparisonOperator {\n    \
                 Less(x::Y),\n    LessOrEqual { bound: u8 },\n    Equal,\n}\n",
                copy(3),
            ),
            (
                "pub enum ComparisonOperator { Less, LessEqual, Equal }\n",
                vec![],
            ),
            (
                "pub enum ComparisonOperator { LessOrEqual, Less, Equal }\n",
                vec![],
            ),
            (
                "pub struct ComparisonOperator { Less: u8, LessOrEqual: u8, Equal: u8 }\n",
                vec![],
            ),
        ] {
            let mut fixture = Fixture::new();
            fixture.member("k", TAGGED_OPERATOR).dependency(
                "filament-contract-model",
                IR_SOURCE,
                source,
            );
            assert_eq!(fixture.findings(), expected, "{source}");
        }
        let mut fixture = Fixture::new();
        fixture.member("k", TAGGED_OPERATOR).dependency(
            "unrelated",
            "registry+https://github.com/rust-lang/crates.io-index",
            "pub enum ComparisonOperator { Less, LessOrEqual, Equal }\n",
        );
        assert_eq!(fixture.findings(), vec![]);
    }

    /// TC-747 steps 2 and 3: each shared leaf is its own ecosystem
    /// repository, wherever it is sourced from. An FSL workspace member with
    /// the same-named type but other members gives no finding (the
    /// `identifier` rule applies inside the workspace only), and one with the
    /// same members gives a `copy` finding naming the leaf's definition.
    #[test]
    #[trace("TC-747", "FR-272-AC-2")]
    fn tc_747_shared_leaves_are_their_own_ecosystem_repositories() {
        let mut fixture = Fixture::new();
        fixture
            .dependency("filament-exact", EXACT_SOURCE, TAGGED_OPERATOR)
            .dependency(
                "filament-semantic-value",
                "path+file:///elsewhere",
                "pub struct Other;\n",
            );
        let repositories: Vec<(String, Repository)> = fixture
            .packages()
            .into_iter()
            .map(|package| (package.name, package.repository))
            .collect();
        assert_eq!(
            repositories,
            [
                (
                    "filament-exact".to_owned(),
                    Repository::Ecosystem("filament-exact")
                ),
                (
                    "filament-semantic-value".to_owned(),
                    Repository::Ecosystem("filament-semantic-value")
                ),
            ]
        );

        for (member, expected) in [
            (
                "pub enum ComparisonOperator { Less, LessOrEqual, Equal }\n",
                vec![finding(
                    Rule::Copy,
                    "ComparisonOperator",
                    Some(site("filament-exact/src/lib.rs", 2)),
                    site("w/src/lib.rs", 1),
                )],
            ),
            ("pub enum ComparisonOperator { Less, Greater }\n", vec![]),
        ] {
            let mut fixture = Fixture::new();
            fixture
                .dependency("filament-exact", EXACT_SOURCE, TAGGED_OPERATOR)
                .member("w", member);
            assert_eq!(fixture.findings(), expected, "{member}");
        }
    }

    /// FR-400: `filament-checked` is a shared leaf, so its `DeclarationKey` is a
    /// canonical type of its own repository and an FSL crate that re-adds a
    /// same-shaped copy is a `copy` finding.
    #[test]
    #[trace("TC-747", "FR-272-AC-2")]
    fn tc_747_filament_checked_declaration_key_copy_is_flagged() {
        let leaf = "/// The key.\n/// filament:canonical\npub struct DeclarationKey {\n    pub package: String,\n    pub node: String,\n}\n";
        let mut fixture = Fixture::new();
        fixture.dependency("filament-checked", "path+file:///elsewhere", leaf);
        assert_eq!(
            fixture
                .packages()
                .into_iter()
                .map(|package| package.repository)
                .collect::<Vec<_>>(),
            [Repository::Ecosystem("filament-checked")]
        );
        let mut fixture = Fixture::new();
        fixture
            .dependency("filament-checked", "path+file:///elsewhere", leaf)
            .member(
                "w",
                "pub struct DeclarationKey {\n    pub package: String,\n    pub node: String,\n}\n",
            );
        assert_eq!(
            fixture.findings(),
            vec![finding(
                Rule::Copy,
                "DeclarationKey",
                Some(site("filament-checked/src/lib.rs", 3)),
                site("w/src/lib.rs", 1),
            )]
        );
    }

    /// FR-272-AC-5: the two shared leaves are scanned by package identity even
    /// when Cargo resolves them from a git source outside the repositories
    /// recognized by `graph::classify`.
    #[test]
    #[trace("TC-747", "FR-272-AC-5")]
    fn tc_747_shared_leaf_sources_outside_the_ecosystem_are_still_scanned() {
        const OUTSIDE_SOURCE: &str =
            "git+https://github.com/third-party/filament-leaves?branch=main#deadbeef";

        let mut fixture = Fixture::new();
        fixture
            .dependency(
                "filament-eval",
                OUTSIDE_SOURCE,
                "/// filament:canonical\npub struct Evaluation { pub value: u64 }\n\
                 pub struct Evaluation { pub value: u64 }\n",
            )
            .dependency(
                "filament-checked",
                OUTSIDE_SOURCE,
                "pub struct WorkspaceShape { pub value: u8 }\n",
            )
            .dependency(
                "filament-contract-ir",
                IR_SOURCE,
                "pub struct Evaluation { pub value: u64 }\n",
            )
            .member(
                "fsl-workspace",
                "/// filament:canonical\npub struct WorkspaceShape { pub value: u8 }\n\
                 pub struct Evaluation { pub value: u64 }\n",
            );

        let packages = fixture.packages();
        for name in ["filament-eval", "filament-checked"] {
            let package = packages
                .iter()
                .find(|package| package.name == name)
                .unwrap_or_else(|| panic!("{name} from an unknown git source was not scanned"));
            assert_eq!(package.repository, Repository::Ecosystem(name));
        }
        let report = scan_with(fixture.dir.path(), packages, None).expect("fixture scan");
        assert_eq!(
            report.findings,
            vec![
                finding(
                    Rule::Identifier,
                    "Evaluation",
                    Some(site("filament-eval/src/lib.rs", 2)),
                    site("fsl-workspace/src/lib.rs", 3),
                ),
                finding(
                    Rule::Copy,
                    "Evaluation",
                    Some(site("filament-eval/src/lib.rs", 2)),
                    site("filament-contract-ir/src/lib.rs", 1),
                ),
                finding(
                    Rule::Copy,
                    "WorkspaceShape",
                    Some(site("fsl-workspace/src/lib.rs", 2)),
                    site("filament-checked/src/lib.rs", 1),
                ),
                finding(
                    Rule::CheckedType,
                    "WorkspaceShape",
                    Some(site("filament-checked/src/lib.rs", 1)),
                    site("fsl-workspace/src/lib.rs", 2),
                ),
            ],
            "shared-leaf tags, workspace namesakes, and ecosystem copies are all reported; the second Evaluation in its owner is not"
        );

        let mut absent = Fixture::new();
        absent.member(
            "fsl-workspace",
            "pub struct Evaluation { pub value: u64 }\n\
             pub struct WorkspaceShape { pub value: u8 }\n",
        );
        let packages = absent.packages();
        assert!(packages
            .iter()
            .all(|package| package.name != "filament-eval" && package.name != "filament-checked"));
        assert!(absent.findings().is_empty());
    }

    /// TC-747 step 3: a backend run finds the backend's copy of an FSL
    /// canonical type and not its re-export through the FSL facade; over the
    /// FSL workspace, IR's wire `ValueType` is not a copy.
    #[test]
    #[trace("TC-747", "FR-272-AC-3")]
    fn tc_747_backend_run_and_ir_boundary_types() {
        let mut fixture = Fixture::new();
        fixture
            .dependency(
                "filament-exact",
                EXACT_SOURCE,
                "/// filament:canonical\npub enum Value {\n    A,\n    B,\n}\n",
            )
            // FSL's facade re-exports it; the backend reaches it there.
            .dependency("fsl-replay", FSL_SOURCE, "pub use filament_exact::Value;\n")
            .member(
                "backend",
                "pub enum Value {\n    A(u8),\n    B,\n}\npub use fsl_replay::Value as Kernel;\n",
            );
        assert_eq!(
            fixture.findings(),
            vec![finding(
                Rule::Copy,
                "Value",
                Some(site("filament-exact/src/lib.rs", 2)),
                site("backend/src/lib.rs", 1)
            )]
        );

        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("arch-lint has a workspace root parent");
        let metadata = cargo_metadata(root).expect("cargo metadata runs");
        let report =
            scan_with(root, packages(&metadata).expect("metadata reads"), None).expect("scan runs");
        assert!(report.packages.iter().any(|package| {
            package.name == "filament-contract-model"
                && package.repository == Repository::Ecosystem("filament-contract-ir")
        }));
        // IR's wire `ValueType` is a boundary type: same name as the tagged
        // kernel `ValueType`, different members.
        assert!(report.canonical.contains_key("ValueType"));
        let copies: Vec<&Finding> = report
            .findings
            .iter()
            .filter(|f| f.rule == Rule::Copy && f.ident == "ValueType")
            .collect();
        assert_eq!(copies, Vec::<&Finding>::new());
    }

    #[test]
    #[trace("TC-747", "FR-272-AC-1")]
    fn tc_747_glob_follows_local_reexports_through_a_cycle() {
        let mut fixture = Fixture::new();
        fixture
            .member("fsl-k", "/// filament:canonical\npub struct Value;\n")
            .member(
                "fsl-v",
                "mod api { pub use fsl_k::Value; pub use super::bridge::*; }\n\
                mod bridge { pub use crate::api::*; }\n\
                pub use self::bridge::*;\n",
            )
            .member("fsl-w", "pub use fsl_v::*;\n");
        assert_eq!(
            fixture.findings(),
            vec![finding(
                Rule::Reexport,
                "Value",
                Some(site("fsl-k/src/lib.rs", 2)),
                site("fsl-w/src/lib.rs", 1),
            )]
        );
    }

    /// A public glob carries only items exported by its selected module. A
    /// test-support glob with no canonical type stays clear while the normal
    /// module's canonical re-export is reported.
    #[test]
    #[trace("TC-747", "FR-272-AC-1")]
    fn tc_747_glob_checks_the_selected_module_and_ignores_empty_target() {
        let mut fixture = Fixture::new();
        fixture
            .member(
                "fsl-package-base",
                "/// filament:canonical\npub struct CheckedPackage { pub id: u8 }\n\
                 /// filament:canonical\npub struct EmittedPackage { pub id: u8 }\n",
            )
            .member(
                "fsl-package-write",
                "#[path = \"support/normal.rs\"] pub mod normal;\n\
                 #[path = \"support/test_support.rs\"] pub mod test_support;\n",
            )
            .file(
                "fsl-package-write/src/support/normal.rs",
                "pub use fsl_package_base::CheckedPackage;\n",
            )
            .file(
                "fsl-package-write/src/support/test_support.rs",
                "pub fn helper() {}\n",
            )
            .member(
                "fsl-package",
                "pub use fsl_package_write::test_support::*;\n\
                 pub use fsl_package_write::normal::*;\n",
            );

        assert_eq!(
            fixture.findings(),
            vec![finding(
                Rule::Reexport,
                "CheckedPackage",
                Some(site("fsl-package-base/src/lib.rs", 2)),
                site("fsl-package/src/lib.rs", 2),
            )],
            "the test-support glob exports neither canonical type; the normal glob exports CheckedPackage only",
        );
    }

    /// TC-747 step 4: two namesakes give two findings and a failing exit;
    /// a clean fixture passes.
    #[test]
    #[trace("TC-747", "FR-272-AC-4")]
    fn tc_747_every_finding_is_reported_and_exits() {
        let mut fixture = k_fixture();
        fixture.member(
            "w",
            "struct Value;\nmod nested {\n    pub(crate) enum Value {\n        X,\n    }\n}\n",
        );
        assert_eq!(
            fixture.findings(),
            vec![
                finding(
                    Rule::Identifier,
                    "Value",
                    k_value(),
                    site("w/src/lib.rs", 1)
                ),
                finding(
                    Rule::Identifier,
                    "Value",
                    k_value(),
                    site("w/src/lib.rs", 3)
                ),
            ]
        );
        let error = summarize_with(fixture.dir.path(), fixture.packages(), None)
            .expect_err("two namesakes fail the gate");
        assert_eq!(error.exit_code(), 1);
        assert_eq!(error.to_string().lines().count(), 2);

        let mut clean = k_fixture();
        clean.member("w", "pub use k::Value;\n");
        assert!(summarize_with(clean.dir.path(), clean.packages(), None).is_ok());
    }

    /// The shared evaluation interface's canonical tag reserves Evaluation
    /// in FSL, regardless of the namesake's kind, shape or visibility.
    #[test]
    #[trace("TC-748", "FR-273-AC-1")]
    fn shared_leaf_evaluation_namesakes_fail_until_renamed() {
        for (source, line) in [
            ("struct Evaluation;\n", 1),
            (
                "mod output {\n    pub(crate) enum Evaluation { Pending }\n}\n",
                2,
            ),
            ("pub type Evaluation = u8;\n", 1),
        ] {
            let mut fixture = Fixture::new();
            fixture
                .dependency(
                    "filament-eval",
                    "git+https://github.com/agent-ix/filament-eval?branch=main#2184793",
                    "/// filament:canonical\npub struct Evaluation { pub value: u64 }\n",
                )
                .member("fsl-command", source);
            assert_eq!(
                fixture.findings(),
                vec![finding(
                    Rule::Identifier,
                    "Evaluation",
                    Some(site("filament-eval/src/lib.rs", 2)),
                    site("fsl-command/src/lib.rs", line),
                )],
                "shared-leaf namesake: {source}",
            );
            let error = summarize_with(fixture.dir.path(), fixture.packages(), None)
                .expect_err("a shared-leaf namesake must fail the gate");
            assert_eq!(error.code(), crate::error::Code::CanonicalTypes);
            assert_eq!(error.exit_code(), 1);

            // The same item with a meaning-specific name is admitted; the
            // canonical type can still be imported from its owning leaf.
            fixture.file(
                "fsl-command/src/lib.rs",
                &format!(
                    "{}pub use filament_eval::Evaluation;\n",
                    source.replace("Evaluation", "CommandEvaluation"),
                ),
            );
            assert_eq!(fixture.findings(), vec![]);
            assert!(summarize_with(fixture.dir.path(), fixture.packages(), None).is_ok());
        }
    }

    #[test]
    #[trace("TC-748", "FR-273-AC-2")]
    /// TC-748: a namesake's literal old identifier is a typed gate finding at
    /// its source locus; replacing it with its meaning-specific name clears it.
    fn model_limit_kind_is_reported_until_normalization_name_is_used() {
        renamed_namesake_is_reported_then_cleared(
            "LimitKind",
            "NormalizationLimitKind",
            "fsl-semantics-model/src/model/accounting.rs",
        );
    }

    #[test]
    #[trace("TC-748", "FR-273-AC-5")]
    fn normalization_step_stage_is_reported_until_renamed() {
        renamed_namesake_is_reported_then_cleared(
            "StepStage",
            "NormalizationStage",
            "fsl-semantics-model/src/model/accounting.rs",
        );
    }

    #[test]
    #[trace("TC-748", "FR-273-AC-6")]
    fn normalization_incomplete_is_reported_and_absent() {
        let mut fixture = Fixture::new();
        fixture
            .member(
                "filament-exact",
                "/// filament:canonical\npub struct Incomplete { pub value: u8 }\n",
            )
            .member("fsl-namesake", "pub struct Incomplete;\n");
        assert_eq!(
            fixture.findings(),
            vec![finding(
                Rule::Identifier,
                "Incomplete",
                Some(site("filament-exact/src/lib.rs", 2)),
                site("fsl-namesake/src/lib.rs", 1),
            )],
        );
        let production = include_str!("../../fsl-semantics-model/src/model/accounting.rs");
        for item in ["struct Incomplete", "enum Incomplete", "type Incomplete"] {
            assert!(!production.contains(item), "{item}");
        }
    }

    #[test]
    #[trace("TC-748", "FR-273-AC-8")]
    fn normalization_meter_is_reported_until_renamed() {
        renamed_namesake_is_reported_then_cleared(
            "Meter",
            "NormalizationSteps",
            "fsl-semantics-model/src/model/accounting.rs",
        );
    }

    #[test]
    #[trace("TC-748", "FR-273-AC-45")]
    fn replay_occurrence_key_reexport_names_semantic_value_owner_path() {
        let source = include_str!("../../fsl-replay/src/lib.rs");
        assert!(source.contains("pub use filament_semantic_value::provenance::OccurrenceKey;"));
        assert!(!source.contains("OccurrenceKey as"));
        assert_no_reexport_finding("OccurrenceKey");
    }

    #[test]
    #[trace("TC-748", "FR-273-AC-46")]
    fn replay_origin_reexport_names_exact_owner_path() {
        let source = include_str!("../../fsl-replay/src/lib.rs");
        assert!(reexports_from_root(source, "filament_exact", "Origin"));
        assert!(!source.contains("Origin as"));
        assert_no_reexport_finding("Origin");
    }

    #[test]
    #[trace("TC-748", "FR-273-AC-47")]
    fn replay_integer_reexport_names_exact_owner_path() {
        let source = include_str!("../../fsl-replay/src/lib.rs");
        assert!(
            source.contains("pub use filament_exact::{EmptyInterval, Integer, IntegerInterval};")
        );
        assert!(!source.contains("Integer as"));
        assert_no_reexport_finding("Integer");
    }

    #[test]
    #[trace("TC-748", "FR-273-AC-48")]
    fn replay_declaration_key_reexport_names_checked_owner_path() {
        let source = include_str!("../../fsl-replay/src/lib.rs");
        assert!(source.contains("pub use filament_checked::key::DeclarationKey;"));
        assert!(!source.contains("DeclarationKey as"));
        assert_no_reexport_finding("DeclarationKey");
    }

    /// FR-273-AC-52 through AC-55 (TC-748): workspace namesakes use names
    /// that distinguish their meaning from the canonical type.
    #[trace(
        "TC-748",
        "FR-273-AC-52",
        "FR-273-AC-53",
        "FR-273-AC-54",
        "FR-273-AC-55"
    )]
    #[test]
    fn remaining_workspace_namesakes_use_meaning_specific_names() {
        let namesakes = [
            (
                "Member",
                "ClosedOrderMember",
                "fsl-engine-explicit/src/model_check/hyper/closed/reduction.rs",
            ),
            (
                "Member",
                "CompositionSourceMember",
                "fsl-replay-planner/src/planner/from_admitted.rs",
            ),
            ("ParsedSource", "FormsSource", "fsl-forms/src/cst.rs"),
            (
                "CheckRefusal",
                "SemanticCheckRefusal",
                "fsl-semantics-check/src/check/refusal.rs",
            ),
        ];
        let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("arch-lint has a workspace root parent");
        let findings = current_workspace_findings();
        for (former_name, replacement, production_file) in namesakes {
            let source = fs::read_to_string(workspace_root.join(production_file))
                .expect("production source exists");
            assert!(
                source.contains(replacement),
                "{production_file} defines the meaning-specific name {replacement}"
            );
            assert!(
                !findings.iter().any(|found| {
                    found.rule == Rule::Identifier
                        && found.ident == former_name
                        && Path::new(&found.other.file).ends_with(production_file)
                }),
                "{production_file} no longer defines the namesake {former_name}"
            );
        }
        let semantic_refusal =
            fs::read_to_string(workspace_root.join("fsl-semantics-check/src/check/refusal.rs"))
                .expect("semantic refusal source exists");
        assert!(
            semantic_refusal
                .contains("/// filament:canonical\n#[derive(Debug, thiserror::Error)]\n#[error(\"",)
                && semantic_refusal.contains("pub struct SemanticCheckRefusal"),
            "the meaning-specific semantic refusal type retains its canonical marker"
        );
    }

    /// The owners a wire fixture declares: three files of the `wirelib`
    /// member, one per owner, and two labels.
    fn wire_owners() -> WireOwners {
        WireOwners::new(
            &["native-run/1", "native-analyze/1"],
            WireOwner::new("wirelib", &["labels"], "WireFormat"),
            WireOwner::new("wirelib", &["transition"], "TransitionIdentity"),
            WireOwner::new("wirelib", &["state"], "StateLocus"),
        )
    }

    /// A workspace whose owner files hold the very forms the rules flag
    /// elsewhere, plus the member `app` with `source` as its library.
    fn wire_fixture(source: &str) -> Fixture {
        let mut fixture = Fixture::new();
        fixture.member("wirelib", "");
        fixture.file(
            "wirelib/src/labels.rs",
            "pub fn owner() -> &'static str { \"native-run/1\" }\n",
        );
        fixture.file(
            "wirelib/src/transition.rs",
            "/// filament:canonical\n\
             pub struct TransitionIdentity;\n\
             impl TransitionIdentity {\n\
             \x20   pub const MEMBERS: [&'static str; 4] = [\"type\", \"operation\", \"receiver\", \"arguments\"];\n\
             }\n\
             pub fn owner() -> serde_json::Value { json!({\"type\": \"transition\"}) }\n",
        );
        fixture.file(
            "wirelib/src/state.rs",
            "/// filament:canonical\n\
             #[derive(Deserialize)]\n\
             pub struct StateLocus { key: String }\n\
             pub fn owner(k: &str) -> serde_json::Value { json!({\"key\": k}) }\n",
        );
        fixture.file(
            "wirelib/src/window.rs",
            "/// filament:canonical\n\
             #[derive(Deserialize)]\n\
             pub struct Window { low: u8, high: u8 }\n",
        );
        fixture.member("app", source);
        fixture
    }

    fn wire_findings(source: &str) -> Vec<Finding> {
        let fixture = wire_fixture(source);
        scan_with(fixture.dir.path(), fixture.packages(), Some(&wire_owners()))
            .expect("the wire scan runs")
            .findings
    }

    /// FR-272-AC-6: a label's string literal outside the catalog's file is a
    /// finding in an expression, a `match` pattern, an `if let` pattern and
    /// a `json!` object; a substring, another label version, the catalog's
    /// own `as_str`, a macro body, a `#[cfg(test)]` module and the owner file
    /// are not.
    #[test]
    #[trace("TC-747", "FR-272-AC-6")]
    fn tc_747_a_label_literal_outside_its_owner_is_a_finding() {
        let source = "\
pub fn a() -> &'static str { \"native-run/1\" }
pub fn b(x: &str) -> bool { match x { \"native-analyze/1\" => true, _ => false } }
pub fn c(x: &str) -> bool { if let \"native-run/1\" = x { true } else { false } }
pub fn d() -> serde_json::Value { json!({\"format\": \"native-run/1\"}) }
pub fn e() -> &'static str { \"see native-run/1 here\" }
pub fn f() -> &'static str { \"native-run/9\" }
pub fn g() -> &'static str { WireFormat::RunRequest.as_str() }
macro_rules! m { () => { \"native-run/1\" } }
#[cfg(test)]
mod tests { fn t() -> &'static str { \"native-run/1\" } }
";
        let owner = Some(site("wirelib/src/labels.rs", 1));
        let found = |label: &str, line: usize| {
            finding(
                Rule::WireLabel,
                label,
                owner.clone(),
                site("app/src/lib.rs", line),
            )
        };
        assert_eq!(
            wire_findings(source),
            vec![
                found("native-analyze/1", 2),
                found("native-run/1", 1),
                found("native-run/1", 3),
                found("native-run/1", 4),
            ]
        );
    }

    /// FR-272-AC-7: a `json!` object that holds `"type": "transition"` is a
    /// finding at any depth, and one whose only member is `"key"` is a State
    /// finding; `"kind": "transition"`, `"type": "transitions"` and an object
    /// with `key` and another member are not, nor are the owners' files.
    #[test]
    #[trace("TC-747", "FR-272-AC-7")]
    fn tc_747_a_hand_written_transition_or_state_object_is_a_finding() {
        let source = "\
pub fn a() -> Value { json!({\"type\": \"transition\", \"operation\": op}) }
pub fn b() -> Value { json!({\"steps\": [{\"type\": \"transition\"}]}) }
pub fn c() -> Value { json!({\"kind\": \"transition\"}) }
pub fn d() -> Value { json!({\"type\": \"transitions\"}) }
pub fn e(k: &str) -> Value { json!({\"key\": k}) }
pub fn f(k: &str) -> Value { json!({\"key\": k, \"type\": \"x\"}) }
pub fn g(k: &str) -> Value { json!({\"outer\": {\"key\": k}}) }
";
        assert_eq!(
            wire_findings(source),
            vec![
                finding(
                    Rule::WireTransition,
                    "transition",
                    Some(site("wirelib/src/transition.rs", 1)),
                    site("app/src/lib.rs", 1),
                ),
                finding(
                    Rule::WireTransition,
                    "transition",
                    Some(site("wirelib/src/transition.rs", 1)),
                    site("app/src/lib.rs", 2),
                ),
                finding(
                    Rule::WireState,
                    "key",
                    Some(site("wirelib/src/state.rs", 1)),
                    site("app/src/lib.rs", 5),
                ),
                finding(
                    Rule::WireState,
                    "key",
                    Some(site("wirelib/src/state.rs", 1)),
                    site("app/src/lib.rs", 7),
                ),
            ]
        );
    }

    /// FR-272-AC-8: an untagged strict `Deserialize` struct, also one that
    /// derives it through `cfg_attr`, whose serde member names equal a
    /// canonical wire type's of two or more members is a finding whatever
    /// its identifier, member order or `rename`s; a one-member struct, a
    /// lenient struct, a struct with an extra member and a struct with
    /// `flatten` are not. A canonical type given by a `MEMBERS` const is
    /// matched as well as a derived one.
    #[test]
    #[trace("TC-747", "FR-272-AC-8")]
    fn tc_747_a_strict_duplicate_of_a_wire_type_is_a_finding() {
        let source = "\
use serde::Deserialize;
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct One { key: String }
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Span { #[serde(rename = \"low\")] a: u8, high: u8 }
#[derive(Deserialize)]
pub struct Lenient { low: u8, high: u8 }
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Extra { low: u8, high: u8, more: u8 }
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Flat { #[serde(flatten)] inner: Inner, low: u8, high: u8 }
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Dup { arguments: Vec<u8>, receiver: u8, operation: String, #[serde(rename = \"type\")] kind: String }
#[cfg_attr(feature = \"x\", derive(Deserialize))]
#[cfg_attr(feature = \"x\", serde(deny_unknown_fields))]
pub struct Gated { low: u8, high: u8 }
";
        let window = Some(site("wirelib/src/window.rs", 3));
        assert_eq!(
            wire_findings(source),
            vec![
                finding(
                    Rule::WireMirror,
                    "TransitionIdentity",
                    Some(site("wirelib/src/transition.rs", 2)),
                    site("app/src/lib.rs", 18),
                ),
                finding(
                    Rule::WireMirror,
                    "Window",
                    window.clone(),
                    site("app/src/lib.rs", 7)
                ),
                finding(
                    Rule::WireMirror,
                    "Window",
                    window,
                    site("app/src/lib.rs", 21)
                ),
            ]
        );
    }

    /// FR-272-AC-6 and AC-7: a label or a transition object inside any
    /// macro's tokens is a finding, a `json!` inside `vec!` included; a
    /// `macro_rules!` body is not.
    #[test]
    #[trace("TC-747", "FR-272-AC-6", "FR-272-AC-7")]
    fn tc_747_a_wire_form_inside_any_macro_is_a_finding() {
        let source = "\
pub fn a(x: &str) -> bool { matches!(x, \"native-run/1\") }
pub fn b() -> Vec<&'static str> { vec![\"native-run/1\"] }
pub fn c(x: &str) { assert_eq!(x, \"native-run/1\"); }
pub fn d() -> Vec<Value> { vec![json!({\"type\": \"transition\"})] }
macro_rules! m { () => { vec![\"native-run/1\"] } }
";
        let label = |line| {
            finding(
                Rule::WireLabel,
                "native-run/1",
                Some(site("wirelib/src/labels.rs", 1)),
                site("app/src/lib.rs", line),
            )
        };
        assert_eq!(
            wire_findings(source),
            vec![
                label(1),
                label(2),
                label(3),
                finding(
                    Rule::WireTransition,
                    "transition",
                    Some(site("wirelib/src/transition.rs", 1)),
                    site("app/src/lib.rs", 4),
                ),
            ]
        );
    }

    /// FR-272-AC-6: every `#[cfg(test)]` item, `#[test]` function and
    /// `cfg(test)` associated function is exempt, whatever the item kind or
    /// the `cfg` expression around `test`; a plain function is not.
    #[test]
    #[trace("TC-747", "FR-272-AC-6")]
    fn tc_747_test_only_items_of_every_kind_are_exempt() {
        let source = "\
#[cfg(test)]
const C: &str = \"native-run/1\";
pub struct S;
impl S {
    #[cfg(test)]
    fn t() -> &'static str { \"native-run/1\" }
}
#[test]
fn plain() { let _ = \"native-run/1\"; }
#[cfg(all(test, feature = \"x\"))]
fn gated() -> &'static str { \"native-run/1\" }
pub fn real() -> &'static str { \"native-run/1\" }
";
        assert_eq!(
            wire_findings(source),
            vec![finding(
                Rule::WireLabel,
                "native-run/1",
                Some(site("wirelib/src/labels.rs", 1)),
                site("app/src/lib.rs", 12),
            )]
        );
    }

    /// FR-272-AC-9: an owner whose path does not resolve to exactly one
    /// scanned file fails the gate; no rule is skipped.
    #[test]
    #[trace("TC-747", "FR-272-AC-9")]
    fn tc_747_an_owner_that_does_not_resolve_fails_the_gate() {
        let fixture = wire_fixture("");
        let run =
            |owners: &WireOwners| scan_with(fixture.dir.path(), fixture.packages(), Some(owners));
        let missing_module = WireOwners::new(
            &["native-run/1"],
            WireOwner::new("wirelib", &["absent"], "WireFormat"),
            WireOwner::new("wirelib", &["transition"], "TransitionIdentity"),
            WireOwner::new("wirelib", &["state"], "StateLocus"),
        );
        assert!(matches!(
            run(&missing_module),
            Err(Error::CanonicalTypesWireOwner { found: 0, .. })
        ));
        // A crate the workspace does not declare cannot hold the type: the
        // rule that crate owns has nothing to hold, and the run is not an
        // error; a crate it declares must resolve (above).
        let missing_crate = WireOwners::new(
            &["native-run/1"],
            WireOwner::new("wirelib", &["labels"], "WireFormat"),
            WireOwner::new("nowhere", &["transition"], "TransitionIdentity"),
            WireOwner::new("wirelib", &["state"], "StateLocus"),
        );
        let undeclared =
            wire_fixture("pub fn a() -> Value { json!({\"type\": \"transition\"}) }\n");
        let report = scan_with(
            undeclared.dir.path(),
            undeclared.packages(),
            Some(&missing_crate),
        )
        .expect("an owner in an undeclared crate is not an error");
        assert_eq!(report.findings, vec![]);
        // `labels.rs` and `labels/mod.rs` together are two files.
        let mut ambiguous = wire_fixture("");
        ambiguous.file("wirelib/src/labels/mod.rs", "");
        assert!(matches!(
            scan_with(
                ambiguous.dir.path(),
                ambiguous.packages(),
                Some(&wire_owners()),
            ),
            Err(Error::CanonicalTypesWireOwner { found: 2, .. })
        ));
        assert!(run(&wire_owners()).is_ok());
    }

    /// FR-272-AC-6 and AC-9: the repository's own owners are read from the
    /// types, name every catalog label, and the workspace holds no wire
    /// finding.
    #[test]
    #[trace("TC-747", "FR-272-AC-6", "FR-272-AC-9")]
    fn tc_747_the_workspace_has_no_wire_finding_and_its_owners_resolve() {
        let owners = WireOwners::declared();
        assert_eq!(owners.labels, declared_wire_labels());
        assert_eq!(
            (owners.label.krate.as_str(), owners.label.module.as_slice()),
            ("fsl_foundation", &["wire_format".to_owned()][..]),
        );
        for (owner, module) in [(&owners.transition, "transition"), (&owners.state, "state")] {
            assert_eq!(owner.krate, "fsl_replay_base");
            assert_eq!(owner.module, ["shared_wire", module]);
        }
        // The workspace declares every owner's crate, so no owner is skipped.
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("arch-lint has a workspace root parent");
        let scanned = packages(&cargo_metadata(root).expect("metadata")).expect("packages");
        for owner in [&owners.label, &owners.transition, &owners.state] {
            assert!(
                scanned
                    .iter()
                    .any(|package| package.crate_name == owner.krate),
                "{} is scanned",
                owner.krate
            );
        }
        assert_eq!(owners.state.name, "StateLocus");
        assert_eq!(owners.transition.name, "TransitionIdentity");
        let wire: Vec<&Finding> = current_workspace_findings()
            .iter()
            .filter(|found| {
                matches!(
                    found.rule,
                    Rule::WireLabel | Rule::WireTransition | Rule::WireState | Rule::WireMirror
                )
            })
            .collect();
        assert!(
            wire.is_empty(),
            "{}",
            wire.iter()
                .map(|f| f.to_string())
                .collect::<Vec<_>>()
                .join("\n")
        );
    }
}
