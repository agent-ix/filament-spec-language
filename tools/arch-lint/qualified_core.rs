// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-284 (ADR-029 CB-2, CB-3): the qualified core stays separable by crate.
//!
//! Two checks over the FSL core crates, the layering policy:
//!
//! **The direction check** (CB-3 item 1) walks each core crate's resolved
//! dependency closure from `cargo metadata` and fails naming each offending
//! `(core crate, dependency)` pair. A dependency offends when it is
//!
//! - an FSL workspace member outside the core (the root crate, `fsl-analyze`,
//!   `fsl-walk-grow`, `fsl-bench`, the tools), or a named FSL crate above
//!   the core ([`FSL_ABOVE_CORE`]: `fsl-inspect`, `fsl-jit`);
//! - a driver crate ([`DRIVER`]);
//! - a CG or RT crate ([`crate::graph::classify`]). An IR crate is not: FSL
//!   depends on the IR model (ADR-011 §7.1) and the prove path's IR crates
//!   are inside the core (CB-2);
//! - an argument parser, a terminal or colour crate, a non-JSON renderer, a
//!   plugin-host or cache crate, or an execution backend ([`FRONTEND`]).
//!
//! Every other FSL workspace member gets the CG, RT and driver part of that
//! rule (FR-280-AC-3): no FSL crate depends on a CG, RT or driver crate.
//!
//! The walk follows normal dependency edges only and does not enter a
//! proc-macro crate: build scripts, build dependencies and proc macros run
//! in the compiler and link nothing into the core crate. It stops at an
//! offending dependency, so each pair names the crate the core reaches, not
//! that crate's own dependencies. One edge is not followed, temporarily:
//! [`FCD_LIFT_CLAP`], FCD's `agent-ix-extraction-frontend` depending on
//! `clap`. Under a core crate, only `fsl-semantics` may depend on that
//! frontend; an edge into it from any other crate fails
//! ([`Offence::FcdFrontend`]), so `clap` reached any way other than
//! `fsl-semantics -> agent-ix-extraction-frontend -> clap` fails. Metadata
//! is resolved with `--all-features`, so an optional dependency any feature turns on counts,
//! over the targets FSL builds for (the host and [`NO_STD_TARGET`]), so a dependency gated on either target counts and
//! one behind a `cfg` neither sets (`cfg(loom)`) does not.
//!
//! **The ambient-input scan** (CB-3 item 2) token-scans the shipped source
//! of each core crate -- `#[cfg(test)]` items and `#[cfg(test)] mod` files
//! excluded, comments and string literals never matching, the same scan
//! FR-060 uses ([`crate::api_surface`]) -- for an environment read, a clock
//! read, a filesystem or temp-directory access, a mutable global, a write to
//! stdout or stderr, or a process exit ([`AMBIENT`]).
//!
//! One site is not reported, temporarily: [`FCD_LIFT_SCRATCH`], the scratch
//! directory `lift_document` hands FCD's `lift`, which writes its document
//! only to an output path. Any other ambient access in that file or function
//! still fails.
//!
//! **Stated limitations.** The scan matches paths, so a function imported
//! by name (`use std::env::var; var(..)`) is caught at its `use` line, not
//! at the call; a `use std::{env, ..}` group naming `env` alone is not
//! caught. Compile-time `env!` and `option_env!` are not reads of the
//! process environment and are not matched. A dependency's own ambient
//! reads are not scanned; the direction check is what governs dependencies.
//! A path method (`.exists()`, `.metadata()`) is matched by name, so a
//! same-named method on another type matches too; it is renamed.

use arch_lint::layering::Policy;
use ix_trace_rs::implements;

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt, fs,
    path::{Path, PathBuf},
    process::Command,
};

use serde_json::Value;
use syn::visit::Visit;

use crate::api_surface::{
    cfg_test_lines, cfg_test_module_declarations, enclosing_function, flatten_tokens,
    module_path_of, pattern_match_lines, walk_rs_files, CallPattern,
};
use crate::error::{Code, Error, Result};
use crate::graph::{classify, Repo};
use arch_lint::walk::UseLeafKind;

/// FSL crates above the core (ADR-029 CB-3 item 3), refused under a core
/// crate even when they are not members of the scanned workspace.
pub(crate) const FSL_ABOVE_CORE: &[&str] = &[
    "filament-spec-language",
    "fsl-analyze",
    "fsl-inspect",
    "fsl-jit",
];

/// The driver repository's crates: the driver library and the crates above
/// the core it holds (CB-3 item 3). The driver depends on FSL, so no FSL
/// crate depends on any of them.
pub(crate) const DRIVER: &[&str] = &[
    "filament-driver",
    "filament-plugin-host",
    "filament-cache",
    "fsl-aot",
    "fsl-cli",
];

/// The one dependency path the direction check does not follow:
/// `fsl-semantics` depends on FCD's `agent-ix-extraction-frontend` for
/// `lift`, and that crate depends on `clap` for its own command line. The
/// edge belongs to FCD. Only `fsl-semantics` may depend on the frontend, so
/// any other path from a core crate to `clap` fails.
///
/// Temporary: when FCD's extraction frontend puts `clap` behind a
/// non-default feature, this const and its tests are deleted.
pub(crate) const FCD_LIFT_CLAP: [&str; 3] =
    ["fsl-semantics", "agent-ix-extraction-frontend", "clap"];

/// The one ambient site the scan does not report, as (file under the FSL
/// root, enclosing function, category): FCD's `lift` writes its document
/// only to an output path, so `lift_document` gives it a scratch directory.
///
/// Temporary: when FCD offers a `lift` that returns the document bytes,
/// this const and its tests are deleted.
const FCD_LIFT_SCRATCH: (&str, &str, Ambient) = (
    "fsl-semantics/src/model/intake.rs",
    "lift_document",
    Ambient::Filesystem,
);

/// The `no_std` target FSL builds its shared leaves for, besides the host.
const NO_STD_TARGET: &str = "thumbv7em-none-eabi";

/// One frontend category CB-3 item 1 keeps out of the core.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum Frontend {
    ArgumentParser,
    Terminal,
    Renderer,
    PluginHost,
    Cache,
    ExecutionBackend,
}

impl Frontend {
    fn as_str(self) -> &'static str {
        match self {
            Self::ArgumentParser => "argument parser",
            Self::Terminal => "terminal or colour crate",
            Self::Renderer => "renderer other than JSON",
            Self::PluginHost => "plugin host",
            Self::Cache => "cache",
            Self::ExecutionBackend => "execution backend",
        }
    }
}

/// Third-party crates by category, by package name.
pub(crate) const FRONTEND: &[(Frontend, &[&str])] = &[
    (
        Frontend::ArgumentParser,
        &[
            "clap",
            "clap_builder",
            "clap_lex",
            "structopt",
            "argh",
            "pico-args",
            "lexopt",
            "gumdrop",
            "bpaf",
            "getopts",
            "docopt",
            "xflags",
        ],
    ),
    (
        Frontend::Terminal,
        &[
            "anstream",
            "anstyle",
            "anstyle-parse",
            "anstyle-query",
            "anstyle-wincon",
            "colorchoice",
            "termcolor",
            "colored",
            "owo-colors",
            "ansi_term",
            "nu-ansi-term",
            "yansi",
            "console",
            "crossterm",
            "termion",
            "indicatif",
            "is-terminal",
            "is_terminal_polyfill",
            "atty",
            "supports-color",
            "ratatui",
            "dialoguer",
            "terminal_size",
        ],
    ),
    (
        Frontend::Renderer,
        &[
            "tabled",
            "prettytable-rs",
            "comfy-table",
            "cli-table",
            "term-table",
            "handlebars",
            "tera",
            "askama",
            "minijinja",
            "dot",
            "dot-writer",
            "graphviz-rust",
            "layout-rs",
            "plotters",
        ],
    ),
    (
        Frontend::PluginHost,
        &[
            "libloading",
            "dlopen",
            "dlopen2",
            "wasmtime",
            "wasmer",
            "extism",
            "abi_stable",
        ],
    ),
    (
        Frontend::Cache,
        &["cacache", "sled", "redb", "rocksdb", "heed", "lmdb"],
    ),
    (
        Frontend::ExecutionBackend,
        &[
            "cranelift-codegen",
            "cranelift-frontend",
            "cranelift-jit",
            "cranelift-module",
            "inkwell",
            "llvm-sys",
            "dynasm",
            "dynasmrt",
            "gccjit",
        ],
    ),
];

/// Why a dependency may not sit in a core crate's closure.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum Offence {
    /// An FSL workspace member outside the core, or a [`FSL_ABOVE_CORE`]
    /// crate.
    AboveCore,
    /// A [`DRIVER`] crate.
    Driver,
    /// A CG or RT crate.
    Backend(Repo),
    Frontend(Frontend),
    /// An edge into FCD's `agent-ix-extraction-frontend` from a crate other
    /// than `fsl-semantics` ([`FCD_LIFT_CLAP`]).
    FcdFrontend,
}

impl fmt::Display for Offence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AboveCore => f.write_str("crate above the core"),
            Self::Driver => f.write_str("driver crate"),
            Self::Backend(repo) => write!(f, "{repo} crate"),
            Self::Frontend(category) => f.write_str(category.as_str()),
            Self::FcdFrontend => f.write_str("FCD frontend outside fsl-semantics"),
        }
    }
}

/// One resolved package of the dependency graph.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Package {
    pub(crate) name: String,
    pub(crate) source: Option<String>,
    pub(crate) workspace_member: bool,
    pub(crate) proc_macro: bool,
}

/// The resolved graph: packages, and each package's normal dependencies as
/// indices into `packages`.
#[derive(Clone, Debug, Default)]
pub(crate) struct DepGraph {
    pub(crate) packages: Vec<Package>,
    pub(crate) deps: Vec<Vec<usize>>,
}

impl DepGraph {
    fn index_of(&self, name: &str) -> Option<usize> {
        self.packages
            .iter()
            .position(|package| package.workspace_member && package.name == name)
    }
}

/// One direction finding: the FSL crate `core` (a core crate, or for the
/// CG/RT/driver rule any workspace member) reaches `dependency` through
/// `via`, the chain of crates between them (empty for a direct dependency).
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) struct DirectionFinding {
    pub(crate) core: String,
    pub(crate) dependency: String,
    pub(crate) offence: Offence,
    pub(crate) via: Vec<String>,
}

/// The CG, RT and driver rule every FSL crate obeys (FR-280-AC-3).
fn backend_or_driver(package: &Package) -> Option<Offence> {
    let name = package.name.as_str();
    if DRIVER.contains(&name) {
        return Some(Offence::Driver);
    }
    match classify(name, package.source.as_deref()) {
        Some(repo @ (Repo::Cg | Repo::Rt)) => Some(Offence::Backend(repo)),
        _ => None,
    }
}

/// The full rule under a core crate (FR-284).
#[implements("FR-284-AC-1")]
fn core_offence(package: &Package, policy: &Policy) -> Option<Offence> {
    let name = package.name.as_str();
    if policy.core_crates().any(|core| core == name) && package.workspace_member {
        return None;
    }
    if let Some(offence) = backend_or_driver(package) {
        return Some(offence);
    }
    if package.workspace_member || FSL_ABOVE_CORE.contains(&name) {
        return Some(Offence::AboveCore);
    }
    FRONTEND
        .iter()
        .find(|(_, names)| names.contains(&name))
        .map(|(category, _)| Offence::Frontend(*category))
}

/// What [`FCD_LIFT_CLAP`] makes of the edge `current -> next` under a core
/// crate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum FcdEdge {
    /// Not an edge the const names.
    Other,
    /// `agent-ix-extraction-frontend -> clap`: not followed.
    Skip,
    /// An edge into `agent-ix-extraction-frontend` from a crate other than
    /// `fsl-semantics`: refused.
    Refuse,
}

fn fcd_edge(graph: &DepGraph, current: usize, next: usize) -> FcdEdge {
    let [semantics, frontend, clap] = FCD_LIFT_CLAP;
    let (from, to) = (&graph.packages[current].name, &graph.packages[next].name);
    if to == frontend && from != semantics {
        FcdEdge::Refuse
    } else if from == frontend && to == clap {
        FcdEdge::Skip
    } else {
        FcdEdge::Other
    }
}

/// The crates between `start` and `current`, `current` included unless it
/// is `start`.
fn chain(
    graph: &DepGraph,
    previous: &BTreeMap<usize, usize>,
    start: usize,
    current: usize,
) -> Vec<String> {
    let mut via = Vec::new();
    let mut cursor = current;
    while cursor != start {
        via.push(graph.packages[cursor].name.clone());
        cursor = previous[&cursor];
    }
    via.reverse();
    via
}

/// Walk `start`'s closure breadth-first, stopping at each package `rule`
/// refuses and recording it, with the chain it was reached through. With
/// `fcd`, [`FCD_LIFT_CLAP`]'s edges are applied before any package is
/// marked seen, so they hold whatever order the walk finds them in.
#[implements("FR-284-AC-1")]
fn walk(
    graph: &DepGraph,
    start: usize,
    rule: impl Fn(&Package) -> Option<Offence>,
    fcd: bool,
    findings: &mut BTreeSet<DirectionFinding>,
) {
    let mut previous: BTreeMap<usize, usize> = BTreeMap::new();
    let mut seen = BTreeSet::from([start]);
    let mut queue = std::collections::VecDeque::from([start]);
    while let Some(current) = queue.pop_front() {
        for &next in &graph.deps[current] {
            let package = &graph.packages[next];
            if package.proc_macro {
                continue;
            }
            let offence = match fcd.then(|| fcd_edge(graph, current, next)) {
                Some(FcdEdge::Skip) => continue,
                Some(FcdEdge::Refuse) => Some(Offence::FcdFrontend),
                Some(FcdEdge::Other) | None => {
                    if !seen.insert(next) {
                        continue;
                    }
                    previous.insert(next, current);
                    rule(package)
                }
            };
            let Some(offence) = offence else {
                queue.push_back(next);
                continue;
            };
            findings.insert(DirectionFinding {
                core: graph.packages[start].name.clone(),
                dependency: package.name.clone(),
                offence,
                via: chain(graph, &previous, start, current),
            });
        }
    }
}

/// FR-284's direction check over `graph`: the full rule under each core
/// crate, and the CG, RT and driver rule under every other workspace
/// member (FR-280-AC-3). A core crate absent from the graph is a usage
/// error: the check never passes over a tree it did not see.
#[implements("FR-284-AC-1")]
pub(crate) fn check_direction(graph: &DepGraph, policy: &Policy) -> Result<Vec<DirectionFinding>> {
    let mut findings = BTreeSet::new();
    for core in policy.core_crates() {
        let start = graph.index_of(core).ok_or_else(|| {
            Error::new(
                Code::Usage,
                format!("core crate {core} is not a member of the --fsl workspace"),
            )
        })?;
        walk(
            graph,
            start,
            |package| core_offence(package, policy),
            true,
            &mut findings,
        );
    }
    for (start, package) in graph.packages.iter().enumerate() {
        if package.workspace_member && !policy.core_crates().any(|core| core == package.name) {
            walk(graph, start, backend_or_driver, false, &mut findings);
        }
    }
    Ok(findings.into_iter().collect())
}

/// The host target triple, from `rustc -vV`.
fn host_triple() -> Result<String> {
    let output = Command::new("rustc")
        .arg("-vV")
        .output()
        .map_err(|error| Error::new(Code::Io, format!("cannot run rustc -vV: {error}")))?;
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .find_map(|line| line.strip_prefix("host: "))
        .map(str::to_owned)
        .ok_or_else(|| Error::new(Code::Io, "rustc -vV printed no host triple"))
}

/// `cargo metadata` over the workspace at `fsl_root`, every feature on and
/// filtered to the host and [`NO_STD_TARGET`], so a dependency gated on
/// either counts and one behind a `cfg` neither sets (`cfg(loom)`) does
/// not.
pub(crate) fn workspace_graph(fsl_root: &Path) -> Result<DepGraph> {
    let manifest = fsl_root.join("Cargo.toml");
    let output = Command::new("cargo")
        .args([
            "metadata",
            "--format-version=1",
            "--locked",
            "--all-features",
        ])
        .arg("--filter-platform")
        .arg(host_triple()?)
        .args(["--filter-platform", NO_STD_TARGET])
        .arg("--manifest-path")
        .arg(&manifest)
        .output()
        .map_err(|error| Error::io(&manifest, error))?;
    if !output.status.success() {
        return Err(Error::new(
            Code::CargoMetadata,
            format!(
                "cargo metadata failed for {}: {}",
                manifest.display(),
                String::from_utf8_lossy(&output.stderr)
            ),
        ));
    }
    let document: Value = serde_json::from_slice(&output.stdout).map_err(|error| {
        Error::new(
            Code::InvalidMetadata,
            format!("cargo metadata produced invalid JSON: {error}"),
        )
    })?;
    parse_graph(&document)
}

fn str_at<'a>(value: &'a Value, key: &str) -> Option<&'a str> {
    value.get(key).and_then(Value::as_str)
}

/// Build a [`DepGraph`] from a `cargo metadata` document: every package,
/// and every resolved dependency with a normal (`kind: null`) edge.
pub(crate) fn parse_graph(document: &Value) -> Result<DepGraph> {
    let invalid = || Error::new(Code::InvalidMetadata, "unexpected cargo metadata shape");
    let members: BTreeSet<&str> = document
        .get("workspace_members")
        .and_then(Value::as_array)
        .ok_or_else(invalid)?
        .iter()
        .map(|member| member.as_str().ok_or_else(invalid))
        .collect::<Result<_>>()?;
    let mut ids: BTreeMap<&str, usize> = BTreeMap::new();
    let mut graph = DepGraph::default();
    for package in document
        .get("packages")
        .and_then(Value::as_array)
        .ok_or_else(invalid)?
    {
        let id = str_at(package, "id").ok_or_else(invalid)?;
        let name = str_at(package, "name").ok_or_else(invalid)?;
        let proc_macro = package
            .get("targets")
            .and_then(Value::as_array)
            .ok_or_else(invalid)?
            .iter()
            .any(|target| {
                target
                    .get("kind")
                    .and_then(Value::as_array)
                    .is_some_and(|kinds| {
                        kinds.iter().any(|kind| kind.as_str() == Some("proc-macro"))
                    })
            });
        ids.insert(id, graph.packages.len());
        graph.packages.push(Package {
            name: name.to_owned(),
            source: str_at(package, "source").map(str::to_owned),
            workspace_member: members.contains(id),
            proc_macro,
        });
        graph.deps.push(Vec::new());
    }
    for node in document
        .get("resolve")
        .and_then(|resolve| resolve.get("nodes"))
        .and_then(Value::as_array)
        .ok_or_else(invalid)?
    {
        let from = *ids
            .get(str_at(node, "id").ok_or_else(invalid)?)
            .ok_or_else(invalid)?;
        for dep in node
            .get("deps")
            .and_then(Value::as_array)
            .ok_or_else(invalid)?
        {
            let normal = dep
                .get("dep_kinds")
                .and_then(Value::as_array)
                .ok_or_else(invalid)?
                .iter()
                .any(|kind| kind.get("kind").is_some_and(Value::is_null));
            if normal {
                let to = *ids
                    .get(str_at(dep, "pkg").ok_or_else(invalid)?)
                    .ok_or_else(invalid)?;
                graph.deps[from].push(to);
            }
        }
    }
    Ok(graph)
}

/// One ambient-input category CB-3 item 2 keeps out of core source.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum Ambient {
    Environment,
    Clock,
    Filesystem,
    GlobalState,
    ProcessStream,
    ProcessExit,
}

impl Ambient {
    fn as_str(self) -> &'static str {
        match self {
            Self::Environment => "environment read",
            Self::Clock => "clock read",
            Self::Filesystem => "filesystem or search-path access",
            Self::GlobalState => "mutable global state",
            Self::ProcessStream => "process stream access",
            Self::ProcessExit => "process exit",
        }
    }
}

/// How a pattern is spelled: a path, optionally ending in a call `(`, or a
/// macro invocation `name!`.
#[derive(Clone, Copy)]
enum Spelling {
    Path(&'static str),
    Macro(&'static str),
    /// A method call `.name(`.
    Method(&'static str),
}

/// The ambient-input patterns, by category.
const AMBIENT: &[(Ambient, &[Spelling])] = {
    use Spelling::{Macro, Method, Path};
    &[
        (
            Ambient::Environment,
            &[
                Path("std::env"),
                Path("env::var("),
                Path("env::var_os("),
                Path("env::vars("),
                Path("env::vars_os("),
                Path("env::args("),
                Path("env::args_os("),
                Path("env::current_dir("),
                Path("env::current_exe("),
                Path("env::home_dir("),
                Path("env::temp_dir("),
            ],
        ),
        (
            Ambient::Clock,
            &[
                Path("SystemTime::now("),
                Path("Instant::now("),
                Path("Utc::now("),
                Path("Local::now("),
                Path("OffsetDateTime::now_utc("),
            ],
        ),
        (
            Ambient::Filesystem,
            &[
                Path("std::fs"),
                Path("fs::read("),
                Path("fs::read_to_string("),
                Path("fs::read_dir("),
                Path("fs::metadata("),
                Path("fs::write("),
                Path("fs::create_dir_all("),
                Path("File::open("),
                Path("File::create("),
                Path("OpenOptions"),
                Path("tempfile::"),
                Path("dirs::"),
                Method("exists"),
                Method("try_exists"),
                Method("is_file"),
                Method("is_dir"),
                Method("canonicalize"),
                Method("read_dir"),
                Method("metadata"),
                Method("read_link"),
            ],
        ),
        (
            Ambient::GlobalState,
            &[
                Macro("thread_local"),
                Macro("lazy_static"),
                Path("inventory::submit"),
                Path("linkme::distributed_slice"),
            ],
        ),
        (
            Ambient::ProcessStream,
            &[
                Macro("println"),
                Macro("print"),
                Macro("eprintln"),
                Macro("eprint"),
                Macro("dbg"),
                Path("io::stdout("),
                Path("io::stderr("),
                Path("io::stdin("),
            ],
        ),
        (
            Ambient::ProcessExit,
            &[Path("process::exit("), Path("process::abort(")],
        ),
    ]
};

/// Type names whose `static` is mutable global state, including atomics.
const MUTABLE_STATIC_TYPES: &[&str] = &[
    "OnceLock",
    "OnceCell",
    "LazyLock",
    "LazyCell",
    "Lazy",
    "Mutex",
    "RwLock",
    "Cell",
    "RefCell",
    "UnsafeCell",
    "AtomicBool",
    "AtomicI8",
    "AtomicI16",
    "AtomicI32",
    "AtomicI64",
    "AtomicIsize",
    "AtomicU8",
    "AtomicU16",
    "AtomicU32",
    "AtomicU64",
    "AtomicUsize",
];

/// One ambient-input finding in a core crate's shipped source.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) struct AmbientFinding {
    pub(crate) file: PathBuf,
    pub(crate) line: usize,
    pub(crate) ambient: Ambient,
}

/// The type aliases and imported names that may hide mutable static types,
/// including aliases nested in inline modules or imported from sibling files.
#[implements("FR-284-AC-4")]
fn aliases_in(parsed: &syn::File) -> BTreeMap<String, Vec<syn::Type>> {
    #[implements("FR-284-AC-4")]
    #[implements("FR-356-AC-10")]
    fn collect_use_tree(
        tree: &syn::UseTree,
        prefix: &syn::Path,
        aliases: &mut BTreeMap<String, Vec<syn::Type>>,
    ) {
        for leaf in arch_lint::walk::use_leaves(tree) {
            let (ident, bound) = match leaf.kind {
                UseLeafKind::Name(name) => (&name.ident, &name.ident),
                UseLeafKind::Rename(rename) => (&rename.ident, &rename.rename),
                UseLeafKind::Glob(_) => continue,
            };
            let mut path = prefix.clone();
            path.segments
                .extend(
                    leaf.prefix
                        .into_iter()
                        .chain([ident])
                        .map(|segment| syn::PathSegment {
                            ident: segment.clone(),
                            arguments: syn::PathArguments::None,
                        }),
                );
            aliases
                .entry(bound.to_string())
                .or_default()
                .push(syn::Type::Path(syn::TypePath { qself: None, path }));
        }
    }

    struct Aliases(BTreeMap<String, Vec<syn::Type>>);
    impl<'ast> Visit<'ast> for Aliases {
        #[implements("FR-284-AC-4")]
        fn visit_item_type(&mut self, node: &'ast syn::ItemType) {
            self.0
                .entry(node.ident.to_string())
                .or_default()
                .push((*node.ty).clone());
            syn::visit::visit_item_type(self, node);
        }

        #[implements("FR-284-AC-4")]
        fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
            let prefix = syn::Path {
                leading_colon: None,
                segments: syn::punctuated::Punctuated::new(),
            };
            collect_use_tree(&node.tree, &prefix, &mut self.0);
            syn::visit::visit_item_use(self, node);
        }
    }
    let mut visitor = Aliases(BTreeMap::new());
    visitor.visit_file(parsed);
    visitor.0
}

/// The line of every `static mut` and every `static` whose type names one
/// of [`MUTABLE_STATIC_TYPES`], including mutable types reached through aliases.
#[implements("FR-284-AC-4")]
fn mutable_static_lines(
    parsed: &syn::File,
    aliases: &BTreeMap<String, Vec<syn::Type>>,
) -> BTreeSet<usize> {
    /// Whether `ty`, or a type an alias it names stands for, names one of
    /// [`MUTABLE_STATIC_TYPES`]. Each alias name in `visited` is followed
    /// at most once.
    #[implements("FR-284-AC-4")]
    #[implements("FR-356-AC-10")]
    fn mutable_type(
        ty: &syn::Type,
        aliases: &BTreeMap<String, Vec<syn::Type>>,
        visited: &mut BTreeSet<String>,
    ) -> bool {
        struct Idents(Vec<String>);
        impl<'ast> Visit<'ast> for Idents {
            fn visit_ident(&mut self, ident: &'ast proc_macro2::Ident) {
                self.0.push(ident.to_string());
            }
        }
        struct Mutable<'a, 'v> {
            aliases: &'a BTreeMap<String, Vec<syn::Type>>,
            visited: &'v mut BTreeSet<String>,
        }
        impl<'a> filament_walk::Walk for Mutable<'a, '_> {
            type Node = &'a syn::Type;
            type Frame = ();
            type Stop = ();

            fn enter(
                &mut self,
                ty: &'a syn::Type,
                children: &mut filament_walk::Children<'_, &'a syn::Type>,
            ) -> std::ops::ControlFlow<()> {
                let mut idents = Idents(Vec::new());
                idents.visit_type(ty);
                if idents
                    .0
                    .iter()
                    .any(|name| MUTABLE_STATIC_TYPES.contains(&name.as_str()))
                {
                    return std::ops::ControlFlow::Break(());
                }
                for name in idents.0 {
                    if let Some(aliased) = self.aliases.get(&name) {
                        if self.visited.insert(name) {
                            children.extend(aliased);
                        }
                    }
                }
                std::ops::ControlFlow::Continue(())
            }

            fn exit(&mut self, (): ()) -> std::ops::ControlFlow<()> {
                std::ops::ControlFlow::Continue(())
            }
        }
        filament_walk::walk(&mut Mutable { aliases, visited }, ty).is_break()
    }

    struct Statics<'a> {
        lines: BTreeSet<usize>,
        aliases: &'a BTreeMap<String, Vec<syn::Type>>,
    }
    impl<'ast> Visit<'ast> for Statics<'_> {
        #[implements("FR-284-AC-4")]
        fn visit_item_static(&mut self, node: &'ast syn::ItemStatic) {
            let mutable = matches!(node.mutability, syn::StaticMutability::Mut(_))
                || mutable_type(&node.ty, self.aliases, &mut BTreeSet::new());
            if mutable {
                self.lines.insert(node.static_token.span.start().line);
            }
            syn::visit::visit_item_static(self, node);
        }
    }
    let mut visitor = Statics {
        lines: BTreeSet::new(),
        aliases,
    };
    visitor.visit_file(parsed);
    visitor.lines
}

/// Scan one file. `exempt` names a function whose findings of one category
/// are not reported ([`FCD_LIFT_SCRATCH`]).
#[implements("FR-284-AC-4")]
fn scan_file(
    path: &Path,
    compiled: &[(Ambient, Vec<CallPattern>)],
    exempt: Option<(&str, Ambient)>,
    aliases: &BTreeMap<String, Vec<syn::Type>>,
) -> Result<Vec<AmbientFinding>> {
    let text = fs::read_to_string(path).map_err(|error| Error::io(path, error))?;
    let parsed = syn::parse_file(&text).map_err(|source| Error::source_parse(path, source))?;
    let stream: proc_macro2::TokenStream = text
        .parse()
        .map_err(|source| Error::source_parse(path, source))?;
    let mut tokens = Vec::new();
    flatten_tokens(stream, &mut tokens);
    let excluded = cfg_test_lines(&parsed);
    let mut by_line: BTreeMap<usize, Ambient> = BTreeMap::new();
    for (ambient, patterns) in compiled {
        for line in pattern_match_lines(&tokens, patterns) {
            by_line.entry(line).or_insert(*ambient);
        }
    }
    for line in mutable_static_lines(&parsed, aliases) {
        by_line.entry(line).or_insert(Ambient::GlobalState);
    }
    Ok(by_line
        .into_iter()
        .filter(|(line, _)| !excluded.contains(line))
        .filter(|(line, ambient)| {
            exempt.is_none_or(|(function, category)| {
                *ambient != category || enclosing_function(&parsed, *line) != function
            })
        })
        .map(|(line, ambient)| AmbientFinding {
            file: path.to_path_buf(),
            line,
            ambient,
        })
        .collect())
}

/// FR-284's ambient-input scan over the shipped source of every core crate
/// under `fsl_root`.
#[implements("FR-284-AC-4")]
pub(crate) fn scan_ambient(fsl_root: &Path, policy: &Policy) -> Result<Vec<AmbientFinding>> {
    let compiled: Vec<(Ambient, Vec<CallPattern>)> = AMBIENT
        .iter()
        .map(|(ambient, spellings)| {
            let patterns = spellings
                .iter()
                .map(|spelling| match spelling {
                    Spelling::Path(path) => CallPattern::compile(path),
                    Spelling::Macro(name) => CallPattern::macro_invocation(name),
                    Spelling::Method(name) => CallPattern::method_call(name),
                })
                .collect();
            (*ambient, patterns)
        })
        .collect();
    let mut findings = Vec::new();
    for core in policy.core_crates() {
        let src_root = fsl_root.join(core).join("src");
        if !src_root.is_dir() {
            return Err(Error::new(
                Code::Usage,
                format!(
                    "core crate source root does not exist: {}",
                    src_root.display()
                ),
            ));
        }
        let mut files = Vec::new();
        walk_rs_files(&src_root, &mut files)?;
        files.sort();
        let modules: Vec<(PathBuf, String)> = files
            .into_iter()
            .map(|file| {
                let module = file
                    .strip_prefix(&src_root)
                    .map(module_path_of)
                    .unwrap_or_default();
                (file, module)
            })
            .collect();
        let test_modules = cfg_test_module_declarations(&modules)?;
        let under_test = |module: &str| {
            test_modules
                .iter()
                .any(|ancestor| module == ancestor || module.starts_with(&format!("{ancestor}::")))
        };
        let mut aliases: BTreeMap<String, Vec<syn::Type>> = BTreeMap::new();
        for (file, module) in &modules {
            if !under_test(module) {
                let text = fs::read_to_string(file).map_err(|error| Error::io(file, error))?;
                let parsed =
                    syn::parse_file(&text).map_err(|source| Error::source_parse(file, source))?;
                for (name, mut found) in aliases_in(&parsed) {
                    aliases.entry(name).or_default().append(&mut found);
                }
            }
        }
        for (file, module) in &modules {
            if !under_test(module) {
                let (scratch_file, function, category) = FCD_LIFT_SCRATCH;
                let exempt = (file.strip_prefix(fsl_root) == Ok(Path::new(scratch_file)))
                    .then_some((function, category));
                findings.extend(scan_file(file, &compiled, exempt, &aliases)?);
            }
        }
    }
    Ok(findings)
}

/// The report `arch-lint qualified-core` prints, and whether it passed.
pub(crate) fn report(
    fsl_root: &Path,
    direction: &[DirectionFinding],
    ambient: &[AmbientFinding],
) -> (String, bool) {
    let mut summary = String::from("FR-284 qualified-core check (ADR-029 CB-2, CB-3)\n");
    if direction.is_empty() {
        summary.push_str(
            "  Direction: PASS (no core crate depends on a crate above the core or a frontend)\n",
        );
    } else {
        summary.push_str("  Direction: FAIL\n");
        for finding in direction {
            summary.push_str(&format!(
                "    ({}, {}) {}",
                finding.core, finding.dependency, finding.offence
            ));
            if !finding.via.is_empty() {
                summary.push_str(&format!(" via {}", finding.via.join(" -> ")));
            }
            summary.push('\n');
        }
    }
    if ambient.is_empty() {
        summary.push_str(
            "  Ambient input: PASS (no core crate reads ambient input or writes to the process)\n",
        );
    } else {
        summary.push_str("  Ambient input: FAIL\n");
        for finding in ambient {
            let file = finding.file.strip_prefix(fsl_root).unwrap_or(&finding.file);
            summary.push_str(&format!(
                "    {}:{} {}\n",
                file.display(),
                finding.line,
                finding.ambient.as_str()
            ));
        }
    }
    (summary, direction.is_empty() && ambient.is_empty())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// A synthetic workspace with the core's real layering and no
    /// violation: every core crate, the root crate and `fsl-analyze` above
    /// them, an IR crate and third-party leaves, and the `ix-trace-rs` proc
    /// macro under `fsl-foundation`.
    fn policy() -> Policy {
        Policy::parse(include_str!("../../spec/architecture/layering.toml")).unwrap()
    }

    struct Fixture {
        graph: DepGraph,
    }

    impl Fixture {
        fn clean() -> Self {
            let mut fixture = Self {
                graph: DepGraph::default(),
            };
            for core in policy().core_crates() {
                fixture.add(core, None, true, false);
            }
            // The walker toolkit, the exact-value kernel and the semantic-value
            // leaf are each their own repository: git dependencies of the
            // core, not workspace members.
            for leaf in ["filament-walk", "filament-exact", "filament-semantic-value"] {
                fixture.add(
                    leaf,
                    Some(&format!(
                        "git+https://github.com/agent-ix/{leaf}?branch=main"
                    )),
                    false,
                    false,
                );
            }
            fixture.add("filament-spec-language", None, true, false);
            fixture.add("fsl-analyze", None, true, false);
            fixture.add(
                "ix-trace-rs",
                Some("git+https://github.com/agent-ix/ix-trace-rs?branch=main"),
                false,
                true,
            );
            fixture.add(
                "filament-contract-model",
                Some("git+https://github.com/agent-ix/filament-contract-ir?branch=main#ea63488"),
                false,
                false,
            );
            fixture.add(
                "serde",
                Some("registry+https://github.com/rust-lang/crates.io-index"),
                false,
                false,
            );
            for (from, to) in [
                ("filament-semantic-value", "filament-exact"),
                ("fsl-foundation", "filament-exact"),
                ("fsl-foundation", "ix-trace-rs"),
                ("fsl-cst", "fsl-foundation"),
                ("fsl-forms", "fsl-cst"),
                ("fsl-semantics", "fsl-forms"),
                ("fsl-semantics", "filament-semantic-value"),
                ("fsl-semantics", "serde"),
                ("fsl-package", "fsl-semantics"),
                ("fsl-package", "filament-contract-model"),
                ("fsl-eval", "fsl-package"),
                ("fsl-route", "fsl-semantics"),
                ("fsl-replay", "fsl-eval"),
                ("fsl-replay", "filament-walk"),
                ("fsl-source", "fsl-foundation"),
                ("fsl-analyze", "fsl-replay"),
                ("filament-spec-language", "fsl-replay"),
                ("filament-spec-language", "fsl-analyze"),
            ] {
                fixture.edge(from, to);
            }
            fixture
        }

        fn add(&mut self, name: &str, source: Option<&str>, member: bool, proc_macro: bool) {
            self.graph.packages.push(Package {
                name: name.to_owned(),
                source: source.map(str::to_owned),
                workspace_member: member,
                proc_macro,
            });
            self.graph.deps.push(Vec::new());
        }

        fn index(&self, name: &str) -> usize {
            self.graph
                .packages
                .iter()
                .position(|package| package.name == name)
                .unwrap_or_else(|| panic!("no package {name}"))
        }

        /// A test manifest that adds `to` to `from`'s dependencies.
        fn edge(&mut self, from: &str, to: &str) {
            let (from, to) = (self.index(from), self.index(to));
            self.graph.deps[from].push(to);
        }

        fn pairs(&self) -> Vec<(String, String)> {
            check_direction(&self.graph, &policy())
                .unwrap()
                .into_iter()
                .map(|finding| (finding.core, finding.dependency))
                .collect()
        }
    }

    fn pair(core: &str, dependency: &str) -> (String, String) {
        (core.to_owned(), dependency.to_owned())
    }

    /// TC-767 step 1: the direction check passes over a workspace with the
    /// core's layering, an IR dependency and a proc macro under the core.
    #[trace("TC-767", "FR-284-AC-1")]
    #[test]
    fn tc_767_clean_workspace_passes() {
        assert_eq!(Fixture::clean().pairs(), Vec::<(String, String)>::new());
    }

    /// TC-767 step 2: `fsl-eval` depending on `fsl-analyze` fails naming
    /// `(fsl-eval, fsl-analyze)`, and every core crate above `fsl-eval`
    /// that reaches it names its own pair.
    #[trace("TC-767", "FR-284-AC-1")]
    #[test]
    fn tc_767_fsl_eval_depending_on_analyze_fails() {
        let mut fixture = Fixture::clean();
        fixture.edge("fsl-eval", "fsl-analyze");
        assert_eq!(
            fixture.pairs(),
            [
                pair("fsl-eval", "fsl-analyze"),
                pair("fsl-replay", "fsl-analyze")
            ]
        );
        let replay = check_direction(&fixture.graph, &policy())
            .unwrap()
            .into_iter()
            .find(|finding| finding.core == "fsl-replay")
            .unwrap();
        assert_eq!(replay.via, ["fsl-eval"]);
        assert_eq!(replay.offence, Offence::AboveCore);
    }

    /// TC-767 step 3: an argument parser under `fsl-replay` fails naming
    /// `(fsl-replay, clap)`, also when it arrives through a third-party
    /// crate.
    #[trace("TC-767", "FR-284-AC-1")]
    #[test]
    fn tc_767_argument_parser_in_fsl_replay_fails() {
        let mut fixture = Fixture::clean();
        fixture.add(
            "clap",
            Some("registry+https://github.com/rust-lang/crates.io-index"),
            false,
            false,
        );
        fixture.edge("fsl-replay", "clap");
        assert_eq!(fixture.pairs(), [pair("fsl-replay", "clap")]);

        let mut fixture = Fixture::clean();
        fixture.add("clap", None, false, false);
        fixture.add("some-frontend", None, false, false);
        fixture.edge("some-frontend", "clap");
        fixture.edge("fsl-replay", "some-frontend");
        let findings = check_direction(&fixture.graph, &policy()).unwrap();
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert_eq!(findings[0].dependency, "clap");
        assert_eq!(findings[0].via, ["some-frontend"]);
        assert_eq!(
            findings[0].offence,
            Offence::Frontend(Frontend::ArgumentParser)
        );
    }

    /// TC-767 step 4 and FR-280-AC-3: a CG crate under `fsl-route` fails
    /// naming `(fsl-route, filament-contract-codegen)`; so does a driver crate.
    #[trace("TC-767", "FR-284-AC-1", "FR-280-AC-3")]
    #[test]
    fn tc_767_cg_or_driver_crate_in_fsl_route_fails() {
        let mut fixture = Fixture::clean();
        fixture.add(
            "filament-contract-codegen",
            Some("git+https://github.com/agent-ix/filament-contract-codegen?branch=main#1"),
            false,
            false,
        );
        fixture.edge("fsl-route", "filament-contract-codegen");
        assert_eq!(
            fixture.pairs(),
            [pair("fsl-route", "filament-contract-codegen")]
        );
        assert_eq!(
            check_direction(&fixture.graph, &policy()).unwrap()[0].offence,
            Offence::Backend(Repo::Cg)
        );

        let mut fixture = Fixture::clean();
        fixture.add("fsl-cli", None, false, false);
        fixture.edge("fsl-route", "fsl-cli");
        assert_eq!(fixture.pairs(), [pair("fsl-route", "fsl-cli")]);
    }

    /// FR-280-AC-3: every FSL workspace member outside the core gets the
    /// CG, RT and driver rule, and only that rule: `fsl-analyze` depending
    /// on a CG crate fails, and so does the root crate through it, while its
    /// argument parser is not refused.
    #[trace("TC-767", "FR-280-AC-3")]
    #[test]
    fn tc_767_cg_crate_in_a_non_core_member_fails() {
        let mut fixture = Fixture::clean();
        fixture.add(
            "filament-contract-codegen",
            Some("git+https://github.com/agent-ix/filament-contract-codegen?branch=main#1"),
            false,
            false,
        );
        fixture.add("clap", None, false, false);
        fixture.edge("fsl-analyze", "filament-contract-codegen");
        fixture.edge("fsl-analyze", "clap");
        assert_eq!(
            fixture.pairs(),
            [
                pair("filament-spec-language", "filament-contract-codegen"),
                pair("fsl-analyze", "filament-contract-codegen"),
            ]
        );
        let root = check_direction(&fixture.graph, &policy())
            .unwrap()
            .into_iter()
            .find(|finding| finding.core == "filament-spec-language")
            .unwrap();
        assert_eq!(root.via, ["fsl-analyze"]);

        let mut fixture = Fixture::clean();
        fixture.add("filament-driver", None, false, false);
        fixture.edge("filament-spec-language", "filament-driver");
        assert_eq!(
            fixture.pairs(),
            [pair("filament-spec-language", "filament-driver")]
        );
    }

    /// A proc macro is not entered: its own dependencies link nothing into
    /// the core crate.
    #[trace("TC-767", "FR-284-AC-1")]
    #[test]
    fn tc_767_proc_macro_dependencies_are_not_walked() {
        let mut fixture = Fixture::clean();
        fixture.add("clap", None, false, false);
        fixture.edge("ix-trace-rs", "clap");
        assert_eq!(fixture.pairs(), Vec::<(String, String)>::new());
    }

    /// The clean fixture plus FCD's `agent-ix-extraction-frontend` under
    /// `fsl-semantics`, with its `clap` dependency.
    fn with_fcd_frontend() -> Fixture {
        let mut fixture = Fixture::clean();
        fixture.add(
            "agent-ix-extraction-frontend",
            Some("git+https://github.com/agent-ix/filament-core-data?rev=1#1"),
            false,
            false,
        );
        fixture.add(
            "clap",
            Some("registry+https://github.com/rust-lang/crates.io-index"),
            false,
            false,
        );
        fixture.edge("fsl-semantics", "agent-ix-extraction-frontend");
        fixture.edge("agent-ix-extraction-frontend", "clap");
        fixture
    }

    /// The core crates that reach `fsl-semantics`, and so its `clap`.
    const ABOVE_SEMANTICS: [&str; 5] = [
        "fsl-eval",
        "fsl-package",
        "fsl-replay",
        "fsl-route",
        "fsl-semantics",
    ];

    /// The one FCD edge, `fsl-semantics -> agent-ix-extraction-frontend ->
    /// clap`, is not followed; `fsl-semantics` reaching `clap` directly or
    /// through another crate still fails for it and every core crate above
    /// it, and any edge into the frontend from a crate other than
    /// `fsl-semantics` fails.
    #[trace("TC-767", "FR-284-AC-1")]
    #[test]
    fn tc_767_only_the_fcd_frontend_clap_edge_is_skipped() {
        assert_eq!(with_fcd_frontend().pairs(), Vec::<(String, String)>::new());

        let every_core_above_semantics: Vec<(String, String)> = ABOVE_SEMANTICS
            .iter()
            .map(|core| pair(core, "clap"))
            .collect();

        let mut direct = with_fcd_frontend();
        direct.edge("fsl-semantics", "clap");
        assert_eq!(direct.pairs(), every_core_above_semantics);

        let mut other = with_fcd_frontend();
        other.add("some-frontend", None, false, false);
        other.edge("some-frontend", "clap");
        other.edge("fsl-semantics", "some-frontend");
        assert_eq!(other.pairs(), every_core_above_semantics);
        let semantics = check_direction(&other.graph, &policy())
            .unwrap()
            .into_iter()
            .find(|finding| finding.core == "fsl-semantics")
            .unwrap();
        assert_eq!(semantics.via, ["some-frontend"]);

        let frontend = "agent-ix-extraction-frontend";
        let mut eval = with_fcd_frontend();
        eval.edge("fsl-eval", frontend);
        assert_eq!(
            eval.pairs(),
            [pair("fsl-eval", frontend), pair("fsl-replay", frontend)]
        );
        let findings = check_direction(&eval.graph, &policy()).unwrap();
        assert!(findings
            .iter()
            .all(|finding| finding.offence == Offence::FcdFrontend));

        // A second route into the frontend beside the sanctioned one fails
        // whichever route the walk discovers first.
        let mut second = with_fcd_frontend();
        second.add("y", None, false, false);
        second.edge("fsl-semantics", "y");
        second.edge("y", frontend);
        let every_core_reaching_the_frontend: Vec<(String, String)> = ABOVE_SEMANTICS
            .iter()
            .map(|core| pair(core, frontend))
            .collect();
        assert_eq!(second.pairs(), every_core_reaching_the_frontend);
        let semantics = check_direction(&second.graph, &policy())
            .unwrap()
            .into_iter()
            .find(|finding| finding.core == "fsl-semantics")
            .unwrap();
        assert_eq!(semantics.via, ["y"]);
        assert_eq!(semantics.offence, Offence::FcdFrontend);
    }

    /// A core crate missing from the graph is an error, never a pass.
    #[trace("TC-767", "FR-284-AC-1")]
    #[test]
    fn tc_767_missing_core_crate_is_an_error() {
        let mut fixture = Fixture::clean();
        fixture.graph.packages[0].workspace_member = false;
        let error = check_direction(&fixture.graph, &policy()).unwrap_err();
        assert_eq!(error.code, Code::Usage);
    }

    /// `parse_graph` keeps normal edges only, marks workspace members and
    /// proc macros from the `cargo metadata` document.
    #[trace("TC-767", "FR-284-AC-1")]
    #[test]
    fn tc_767_parse_graph_reads_normal_edges_members_and_proc_macros() {
        let document = serde_json::json!({
            "workspace_members": ["path+file:///q/fsl-eval#0.1.0"],
            "packages": [
                {"id": "path+file:///q/fsl-eval#0.1.0", "name": "fsl-eval", "source": null,
                 "targets": [{"kind": ["lib"]}]},
                {"id": "registry+x#clap@4", "name": "clap", "source": "registry+x",
                 "targets": [{"kind": ["lib"]}]},
                {"id": "registry+x#tempfile@3", "name": "tempfile", "source": "registry+x",
                 "targets": [{"kind": ["lib"]}]},
                {"id": "registry+x#serde_derive@1", "name": "serde_derive", "source": "registry+x",
                 "targets": [{"kind": ["proc-macro"]}]}
            ],
            "resolve": {"nodes": [
                {"id": "path+file:///q/fsl-eval#0.1.0", "deps": [
                    {"pkg": "registry+x#clap@4", "dep_kinds": [{"kind": "build", "target": null}]},
                    {"pkg": "registry+x#tempfile@3", "dep_kinds": [{"kind": "dev", "target": null}, {"kind": null, "target": null}]},
                    {"pkg": "registry+x#serde_derive@1", "dep_kinds": [{"kind": null, "target": null}]}
                ]},
                {"id": "registry+x#clap@4", "deps": []},
                {"id": "registry+x#tempfile@3", "deps": []},
                {"id": "registry+x#serde_derive@1", "deps": []}
            ]}
        });
        let graph = parse_graph(&document).unwrap();
        assert!(graph.packages[0].workspace_member);
        assert!(!graph.packages[1].workspace_member);
        assert!(graph.packages[3].proc_macro);
        assert!(!graph.packages[1].proc_macro);
        assert_eq!(graph.deps[0], [2, 3]);
    }

    fn core_tree(files: &[(&str, &str)]) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        for core in policy().core_crates() {
            fs::create_dir_all(dir.path().join(core).join("src")).unwrap();
        }
        for (relative, contents) in files {
            let path = dir.path().join(relative);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, contents).unwrap();
        }
        dir
    }

    fn found(dir: &tempfile::TempDir) -> Vec<(String, usize, Ambient)> {
        scan_ambient(dir.path(), &policy())
            .unwrap()
            .into_iter()
            .map(|finding| {
                let file = finding
                    .file
                    .strip_prefix(dir.path())
                    .unwrap()
                    .to_string_lossy()
                    .replace('\\', "/");
                (file, finding.line, finding.ambient)
            })
            .collect()
    }

    /// The ambient-input scan finds each category in shipped core source.
    #[trace("TC-768", "FR-284-AC-4")]
    #[test]
    fn tc_768_ambient_reads_and_process_writes_in_core_source_fail() {
        let dir = core_tree(&[(
            "fsl-eval/src/lib.rs",
            "fn a() { let _ = std::env::var(\"HOME\"); }\n\
             fn b() { let _ = std::time::Instant::now(); }\n\
             fn c() { let _ = std::fs::read(\"config.toml\"); }\n\
             static REGISTRY: std::sync::Mutex<Vec<u8>> = std::sync::Mutex::new(Vec::new());\n\
             fn d() { println!(\"x\"); }\n\
             fn e() { std::process::exit(1); }\n\
             fn f() { let _ = tempfile::tempdir(); }\n\
             static mut COUNT: u8 = 0;\n\
             fn g() { let _ = env::current_dir(); }\n\
             fn h(p: &Path) -> bool { p.exists() }\n\
             fn i(p: &Path) -> bool { p.is_file() }\n\
             fn j(p: &Path) { let _ = p.canonicalize(); }\n\
             fn k(p: &Path) { let _ = p.read_dir(); }\n\
             fn l(p: &Path) { let _ = p.metadata(); }\n\
             static NAMES: std::sync::OnceLock<Vec<String>> = std::sync::OnceLock::new();\n\
             static TABLE: LazyLock<BTreeMap<u8, u8>> = LazyLock::new(BTreeMap::new);\n\
             type CountCache<T> = OnceLock<Mutex<BTreeMap<usize, Arc<T>>>>;\n\
             static HIDDEN: CountCache<u8> = OnceLock::new();\n",
        )]);
        let file = "fsl-eval/src/lib.rs".to_owned();
        assert_eq!(
            found(&dir),
            [
                (file.clone(), 1, Ambient::Environment),
                (file.clone(), 2, Ambient::Clock),
                (file.clone(), 3, Ambient::Filesystem),
                (file.clone(), 4, Ambient::GlobalState),
                (file.clone(), 5, Ambient::ProcessStream),
                (file.clone(), 6, Ambient::ProcessExit),
                (file.clone(), 7, Ambient::Filesystem),
                (file.clone(), 8, Ambient::GlobalState),
                (file.clone(), 9, Ambient::Environment),
                (file.clone(), 10, Ambient::Filesystem),
                (file.clone(), 11, Ambient::Filesystem),
                (file.clone(), 12, Ambient::Filesystem),
                (file.clone(), 13, Ambient::Filesystem),
                (file.clone(), 14, Ambient::Filesystem),
                (file.clone(), 15, Ambient::GlobalState),
                (file.clone(), 16, Ambient::GlobalState),
                (file, 18, Ambient::GlobalState),
            ]
        );
    }

    /// The scratch directory `lift_document` hands FCD's `lift` is the one
    /// site not reported. Filesystem access in another function of that
    /// file, any other category inside `lift_document`, and a same-named
    /// function in another file all still fail.
    #[trace("TC-768", "FR-284-AC-4")]
    #[test]
    fn tc_768_only_the_fcd_lift_scratch_directory_is_skipped() {
        let dir = core_tree(&[
            (
                "fsl-semantics/src/model/intake.rs",
                "pub fn lift_document() {\n\
                 let _ = tempfile::tempdir();\n\
                 let _ = std::env::var(\"X\");\n\
                 }\n\
                 fn other() { let _ = tempfile::tempdir(); }\n",
            ),
            (
                "fsl-semantics/src/model/other.rs",
                "pub fn lift_document() { let _ = tempfile::tempdir(); }\n",
            ),
        ]);
        let intake = "fsl-semantics/src/model/intake.rs".to_owned();
        assert_eq!(
            found(&dir),
            [
                (intake.clone(), 3, Ambient::Environment),
                (intake, 5, Ambient::Filesystem),
                (
                    "fsl-semantics/src/model/other.rs".to_owned(),
                    1,
                    Ambient::Filesystem
                ),
            ]
        );
    }

    /// Test code (a `#[cfg(test)]` item macro included), comments, string
    /// literals, compile-time `env!`, an immutable `static`, locals named
    /// `dirs` and `tempfile` and the comparison
    /// `print != x` do not match, and a crate outside the core is not
    /// scanned.
    #[trace("TC-768", "FR-284-AC-4")]
    #[test]
    fn tc_768_test_code_comments_and_constants_pass() {
        let dir = core_tree(&[
            (
                "fsl-replay/src/lib.rs",
                "// std::env::var is not read here\n\
                 const VERSION: &str = env!(\"CARGO_PKG_VERSION\");\n\
                 static TABLE: &[u8] = b\"println!\";\n\
                 pub fn f() -> &'static str { \"std::process::exit(1)\" }\n\
                 #[cfg(test)]\n\
                 mod tests { fn t() { println!(\"{}\", std::env::var(\"X\").is_ok()); } }\n\
                 #[cfg(test)]\n\
                 mod golden;\n\
                 #[cfg(test)]\n\
                 thread_local! { static CALLS: std::cell::Cell<u8> = const { std::cell::Cell::new(0) }; }\n\
                 fn m(x: bool, print: bool) -> bool { let dirs = 1; let tempfile = dirs; print != x && tempfile > 0 }\n",
            ),
            (
                "fsl-replay/src/golden.rs",
                "fn g() { eprintln!(\"{:?}\", std::fs::read(\"x\")); }\n",
            ),
            ("fsl-analyze/src/lib.rs", "fn h() { println!(\"x\"); }\n"),
        ]);
        assert_eq!(found(&dir), Vec::new());
    }

    /// A mutable atomic static is global state even when it is a counter.
    #[trace("TC-768", "FR-284-AC-4")]
    #[test]
    fn tc_768_atomic_statics_are_global_state_findings() {
        let dir = core_tree(&[(
            "fsl-eval/src/lib.rs",
            "static GENERATED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);\n",
        )]);
        assert_eq!(
            found(&dir),
            vec![("fsl-eval/src/lib.rs".to_owned(), 1, Ambient::GlobalState)]
        );
    }

    /// Imported aliases and aliases in nested modules cannot hide global state.
    #[trace("TC-768", "FR-284-AC-4")]
    #[test]
    fn tc_768_imported_and_nested_aliases_are_global_state_findings() {
        let dir = core_tree(&[
            (
                "fsl-eval/src/lib.rs",
                "use std::sync::Mutex as Lock;\n\
             static IMPORTED: Lock<Vec<u8>> = std::sync::Mutex::new(Vec::new());\n\
             mod nested {\n\
                 type Cache = std::sync::OnceLock<Vec<u8>>;\n\
                 static NESTED: Cache = std::sync::OnceLock::new();\n\
             }\n\
             mod sibling;\n\
             use crate::sibling::Shared as ImportedCache;\n\
             static REEXPORTED: ImportedCache = std::sync::OnceLock::new();\n",
            ),
            (
                "fsl-eval/src/sibling.rs",
                "pub type Shared = std::sync::OnceLock<Vec<u8>>;\n",
            ),
        ]);
        let file = "fsl-eval/src/lib.rs".to_owned();
        assert_eq!(
            found(&dir),
            [
                (file.clone(), 2, Ambient::GlobalState),
                (file.clone(), 5, Ambient::GlobalState),
                (file, 9, Ambient::GlobalState),
            ]
        );
    }

    /// The report names each pair and each site, and passes only when both
    /// checks are clean.
    #[trace("TC-767", "FR-284-AC-1")]
    #[test]
    fn tc_767_report_names_pairs_and_sites() {
        let root = Path::new("/q");
        let (text, passed) = report(root, &[], &[]);
        assert!(passed, "{text}");
        let direction = [DirectionFinding {
            core: "fsl-replay".to_owned(),
            dependency: "clap".to_owned(),
            offence: Offence::Frontend(Frontend::ArgumentParser),
            via: vec!["some-frontend".to_owned()],
        }];
        let ambient = [AmbientFinding {
            file: PathBuf::from("/q/fsl-eval/src/lib.rs"),
            line: 3,
            ambient: Ambient::Clock,
        }];
        let (text, passed) = report(root, &direction, &ambient);
        assert!(!passed);
        assert!(
            text.contains("(fsl-replay, clap) argument parser via some-frontend\n"),
            "{text}"
        );
        assert!(
            text.contains("fsl-eval/src/lib.rs:3 clock read\n"),
            "{text}"
        );
    }

    /// FR-356-AC-10: a `static` whose type names the first of 100,000
    /// aliases, each naming the next and the last a `Cell`, is found
    /// mutable on a 512 KiB stack.
    #[test]
    #[trace("TC-3246", "FR-356-AC-10")]
    fn a_100000_long_alias_chain_to_a_cell_is_mutable_on_a_small_stack() {
        let lines = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut aliases = BTreeMap::new();
                for index in 0..100_000 {
                    let next: syn::Type = if index + 1 < 100_000 {
                        syn::parse_str(&format!("T{}", index + 1)).expect("an alias path")
                    } else {
                        syn::parse_quote!(std::cell::Cell<u8>)
                    };
                    aliases.insert(format!("T{index}"), vec![next]);
                }
                let parsed: syn::File =
                    syn::parse_str("static X: T0 = T0;\n").expect("the static parses");
                mutable_static_lines(&parsed, &aliases)
            })
            .expect("spawn the small-stack thread")
            .join()
            .expect("the small-stack thread finishes");
        assert_eq!(lines, BTreeSet::from([1]));
    }
}
