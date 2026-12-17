// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-270 (ADR-032 CK-1 to CK-5): `arch-lint checked-input`, the gate that
//! keeps execution, routing and replay stage entries on checked inputs.
//!
//! **Stage entries (CK-1).** Every `pub` function and every `pub` method of
//! an inherent `impl` in the shipped code of `fsl-eval` and `fsl-route`, and
//! the same in `fsl-replay` outside its `spine` module (`spine.rs` and the
//! files under `spine/`). Membership comes from crate and module alone.
//!
//! **Pre-check representations (CK-2).** Derived from the scanned code on
//! every run, never listed:
//! - a type with fields (a struct or union with a field, an enum with a
//!   variant that has one) defined in `fsl-source`, `fsl-cst` or
//!   `fsl-forms`, that the return type of one of those crates' `pub`
//!   functions or `pub` inherent methods reaches, directly or through the
//!   fields and `type` aliases of those crates' types;
//! - the S3 input, the receiver of `S3_CONSTRUCTOR`;
//! - every type of `filament-contract-model`: any type path rooted at that
//!   crate, bar its `ADDRESSING_TYPES`.
//!
//! A fieldless enum (closed vocabulary such as `QuantifierKind`) is outside
//! the set, and so is configuration: a type a `pub` free function of those
//! crates (a pre-check stage) takes as a parameter and no such function's
//! return type names, even when a stage output holds it (`fsl_cst::SyntaxLimits`,
//! which `ParsedSource` keeps as its effective limits).
//!
//! **Signature rule (CK-3).** A stage entry whose receiver, parameter types
//! or generic bounds mention a pre-check representation at any depth is a
//! `signature` finding, one per entry and representation.
//!
//! **Reconstruction rule (CK-4).** A shipped function anywhere in those
//! crates (outside `spine`) whose signature or body names a `pub` function
//! or `pub` inherent method of `fsl-source`, `fsl-cst` or `fsl-forms`, or
//! any S3 entry point (`S3_ENTRY_NAMES`), is a `reconstruction` finding, whatever its own
//! signature. A method of a configuration type whose signature (bar its
//! receiver, through `type` aliases) names no pre-check representation
//! (`ParserContext::new`) builds configuration and is not a stage function;
//! a configuration type's stage method is also found by method-call syntax
//! with arguments (`parser.parse_source(..)`), since the value may be held;
//! when two configuration types share the method name and the receiver is a
//! parameter declared with one of them, only that type's method is named. A qualified-self path (`<PackageDeclarations>::check`) names its
//! self type as the owner. A method call named like an S3 entry point
//! (`.check(..)`, `.check_with_protocol_results(..)`) is a finding regardless
//! of receiver type, because it can come from a `pub` function that returns
//! the S3 input (`checked_dispatch_operation(..)?.check(..)`) without its
//! type being named. Paths inside a macro are read when the macro's tokens parse as
//! comma-separated expressions (`vec![...]`, `format!(...)`).
//!
//! **Resolution.** A path's first segment is resolved through the `use`
//! items of its file (renames, `self` and globs from a pre-check crate) and
//! through the `type` aliases of the scanned stage crates, so
//! `use fsl_forms::Expression as Expr;` and `type Node = fsl_cst::Token;`
//! are seen through. As in `typestate_scan`, the `use` table is per file,
//! not per scope, and the alias table is global, which over-approximates.
//! A `pub use` in a crate the stage crates depend on (`REEXPORTING_CRATES`)
//! that names a pre-check crate is followed: `fsl_semantics::X`, where
//! `fsl-semantics` holds `pub use fsl_forms::X;`, resolves to
//! `fsl_forms::X`, at whatever module the re-export sits.
//!
//! **Known limits.** A glob import or glob re-export from
//! `filament-contract-model` or a re-exporting crate is not expanded.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::ops::ControlFlow;
use std::path::Path;
use std::rc::Rc;

use crate::walk::UseLeafKind;
use ix_trace_rs::implements;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::error::{Code, Error, Result};
use crate::typestate_scan::{shipped_files, S3_CONSTRUCTOR, S3_ENTRY_NAMES};
use crate::walk::has_cfg_test;

#[path = "checked_input_dispositions.rs"]
mod checked_input_dispositions;
use checked_input_dispositions::disposition;
#[cfg(test)]
use checked_input_dispositions::FINDING_DISPOSITIONS;

/// The pre-check crates (ADR-011 layers I3, 1 and 2): source directory and
/// the crate name as a path spells it.
const PRE_CHECK_CRATES: [(&str, &str); 3] = [
    ("fsl-source/src", "fsl_source"),
    ("fsl-cst/src", "fsl_cst"),
    ("fsl-forms/src", "fsl_forms"),
];

/// The IR crate whose every type is a pre-check representation (CK-2 (c)),
/// bar [`ADDRESSING_TYPES`].
const CONTRACT_MODEL: &str = "filament_contract_model";

/// ADR-032 CK-2 (c): the `filament-contract-model` addressing values outside
/// the set. Each is an identity key or a clock row a stage entry selects
/// with from a package the I2 reader already admitted; none holds checked
/// nodes or terms, so none can be executed without that reader. An FSL
/// requirement names each in a stage-entry signature: `CheckedNodeId` and
/// `CheckedOccurrence` (FR-516's `evaluate_temporal_evidence` and
/// `subject`), `TemporalBinding` and `ClockConfiguration` (FR-522's clock
/// authentication), `SourceIdentity` (FR-514's `fsl_inventory`).
/// `NativeJoinBudget` is the caller-owned native allowance every stage entry
/// that joins identities takes; it holds a bound and a charge, no node or
/// term. `CheckedPackageEvidence` and `CheckedPackageReadLimits` are the
/// caller-supplied evidence and ceilings the I2 reader takes (FR-336's
/// `ReplayPackage::admit`); neither holds a checked node or term.
/// `NativeJoinChargeKind` and `NativeJoinLocus` are protocol-accounting
/// labels, not executable checked representations.
const ADDRESSING_TYPES: [&str; 10] = [
    "CheckedNodeId",
    "CheckedOccurrence",
    "TemporalBinding",
    "ClockConfiguration",
    "SourceIdentity",
    "NativeJoinBudget",
    "NativeJoinChargeKind",
    "NativeJoinLocus",
    "CheckedPackageEvidence",
    "CheckedPackageReadLimits",
];

/// The stage-entry crates: layer 5 `fsl-eval`, layer R `fsl-route` and the
/// layer-6 `replay` facade `fsl-replay` (minus [`SPINE`]).
const STAGE_CRATES: [&str; 11] = [
    "fsl-eval/src",
    "fsl-route/src",
    "fsl-replay/src",
    "fsl-replay-base/src",
    "fsl-replay-spine/src",
    "fsl-replay-certificate-check/src",
    "fsl-replay-engine/src",
    "fsl-replay-clause/src",
    "fsl-replay-settle/src",
    "fsl-replay-outcome/src",
    "fsl-replay-planner/src",
];

/// The workspace crates the stage crates depend on whose `pub use` items are
/// followed: source directory and the crate name as a path spells it.
const REEXPORTING_CRATES: [(&str, &str); 6] = [
    ("fsl-foundation/src", "fsl_foundation"),
    ("fsl-semantics/src", "fsl_semantics"),
    ("fsl-semantics-library/src", "fsl_semantics_library"),
    ("fsl-semantics-check/src", "fsl_semantics_check"),
    ("fsl-package/src", "fsl_package"),
    ("fsl-eval/src", "fsl_eval"),
];

/// The `spine` module of `fsl-replay`: its file and its directory.
const SPINE: [&str; 7] = [
    "fsl-replay-spine/src/spine.rs",
    "fsl-replay/src/spine/",
    "fsl-replay-spine/src/spine/",
    "fsl-replay-engine/src/spine.rs",
    "fsl-replay-engine/src/spine/",
    "fsl-replay-clause/src/spine.rs",
    "fsl-replay-clause/src/spine/",
];

/// Which rule a finding breaks.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Rule {
    /// CK-3: a stage entry's signature mentions a pre-check representation.
    Signature,
    /// CK-4: a shipped function names a pre-check stage function.
    Reconstruction,
}

impl fmt::Display for Rule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Signature => "signature",
            Self::Reconstruction => "reconstruction",
        })
    }
}

/// One violation.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Finding {
    /// The file, relative to the workspace root.
    pub file: String,
    /// The 1-based line: the entry's name for `signature`, the naming path
    /// for `reconstruction`.
    pub line: usize,
    /// The rule broken.
    pub rule: Rule,
    /// The stage entry or function (`Type::method` for a method).
    pub function: String,
    /// The pre-check type or stage function it names, as resolved.
    pub named: String,
}

impl fmt::Display for Finding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let what = match self.rule {
            Rule::Signature => "takes pre-check representation",
            Rule::Reconstruction => "calls pre-check stage function",
        };
        write!(
            f,
            "{}:{}: {}: `{}` {what} `{}`",
            self.file, self.line, self.rule, self.function, self.named
        )
    }
}

/// Every path segment name a visited syntax node mentions, at any depth.
#[derive(Default)]
struct Names(BTreeSet<String>);

impl<'ast> Visit<'ast> for Names {
    fn visit_path_segment(&mut self, node: &'ast syn::PathSegment) {
        self.0.insert(node.ident.to_string());
        syn::visit::visit_path_segment(self, node);
    }
}

/// Every path segment name `ty` mentions, at any depth.
fn type_names(ty: &syn::Type) -> BTreeSet<String> {
    let mut names = Names::default();
    names.visit_type(ty);
    names.0
}

/// Every path segment name a method signature mentions outside its
/// receiver and return type: parameters, generic parameters and `where`
/// bounds, `Self` read as `self_type`.
fn signature_names(sig: &syn::Signature, self_type: &str) -> BTreeSet<String> {
    let mut names = Names::default();
    names.visit_generics(&sig.generics);
    for input in &sig.inputs {
        if let syn::FnArg::Typed(typed) = input {
            names.visit_type(&typed.ty);
        }
    }
    let mut names = names.0;
    if names.remove("Self") {
        names.insert(self_type.to_owned());
    }
    names
}

fn path_segments(path: &syn::Path) -> Vec<String> {
    path.segments.iter().map(|s| s.ident.to_string()).collect()
}

/// What the pre-check crates define and hand out.
#[derive(Debug, Default)]
struct PreCheck {
    /// Crate -> the fielded types a `pub` return reaches.
    types: BTreeMap<&'static str, BTreeSet<String>>,
    /// Crate -> its `pub` free function names.
    functions: BTreeMap<&'static str, BTreeSet<String>>,
    /// Crate -> its `pub` inherent methods, as (`Self` type, name).
    methods: BTreeMap<&'static str, BTreeSet<(String, String)>>,
    /// The stage methods of configuration types, as method name -> every
    /// `crate::Owner::name` path: a configuration value may be held, so
    /// these are also found by method-call syntax.
    configuration_stage_methods: BTreeMap<String, BTreeSet<String>>,
}

/// One pre-check crate's raw facts, before the reach closure.
#[derive(Default)]
struct PreCheckCollector {
    /// Type or alias name -> (has fields, names its fields or target mention).
    definitions: BTreeMap<String, (bool, BTreeSet<String>)>,
    /// Names the return types of `pub` functions and methods mention.
    returned: BTreeSet<String>,
    /// Names the return types of `pub` free functions mention.
    stage_returns: BTreeSet<String>,
    /// Names the parameter types of `pub` free functions mention.
    stage_parameters: BTreeSet<String>,
    functions: BTreeSet<String>,
    /// `pub` inherent method (`Self` type, name) -> the names its signature
    /// mentions bar its receiver (parameters, return type, generic and
    /// `where` bounds), `Self` resolved.
    methods: BTreeMap<(String, String), BTreeSet<String>>,
    /// `type` alias name -> the names its target mentions.
    aliases: BTreeMap<String, BTreeSet<String>>,
    /// The inherent `impl` block's `Self` type, if inside one.
    inherent_self: Option<String>,
}

impl PreCheckCollector {
    fn define(&mut self, name: String, has_fields: bool, fields: &syn::Fields) {
        let entry = self.definitions.entry(name).or_default();
        entry.0 |= has_fields;
        for field in fields {
            entry.1.extend(type_names(&field.ty));
        }
    }

    fn returns(&mut self, output: &syn::ReturnType, self_type: Option<&str>) -> BTreeSet<String> {
        let syn::ReturnType::Type(_, ty) = output else {
            return BTreeSet::new();
        };
        let mut names = type_names(ty);
        if names.remove("Self") {
            names.extend(self_type.map(str::to_owned));
        }
        self.returned.extend(names.iter().cloned());
        names
    }
}

impl<'ast> Visit<'ast> for PreCheckCollector {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_item_mod(self, node);
        }
    }

    fn visit_item_struct(&mut self, node: &'ast syn::ItemStruct) {
        if !has_cfg_test(&node.attrs) {
            self.define(
                node.ident.to_string(),
                !node.fields.is_empty(),
                &node.fields,
            );
        }
    }

    fn visit_item_union(&mut self, node: &'ast syn::ItemUnion) {
        if !has_cfg_test(&node.attrs) {
            let fields = syn::Fields::Named(node.fields.clone());
            self.define(node.ident.to_string(), !fields.is_empty(), &fields);
        }
    }

    fn visit_item_enum(&mut self, node: &'ast syn::ItemEnum) {
        if !has_cfg_test(&node.attrs) {
            let name = node.ident.to_string();
            for variant in &node.variants {
                self.define(name.clone(), !variant.fields.is_empty(), &variant.fields);
            }
            self.definitions.entry(name).or_default();
        }
    }

    fn visit_item_type(&mut self, node: &'ast syn::ItemType) {
        if !has_cfg_test(&node.attrs) {
            let target = type_names(&node.ty);
            self.definitions
                .entry(node.ident.to_string())
                .or_default()
                .1
                .extend(target.iter().cloned());
            self.aliases
                .entry(node.ident.to_string())
                .or_default()
                .extend(target);
        }
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        if matches!(node.vis, syn::Visibility::Public(_)) {
            self.functions.insert(node.sig.ident.to_string());
            self.returns(&node.sig.output, None);
            if let syn::ReturnType::Type(_, ty) = &node.sig.output {
                self.stage_returns.extend(type_names(ty));
            }
            for input in &node.sig.inputs {
                if let syn::FnArg::Typed(typed) = input {
                    self.stage_parameters.extend(type_names(&typed.ty));
                }
            }
        }
        let previous = self.inherent_self.take();
        syn::visit::visit_item_fn(self, node);
        self.inherent_self = previous;
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let inherent = node
            .trait_
            .is_none()
            .then(|| fsl_string_edge::impl_self_name(&node.self_ty));
        let previous = std::mem::replace(&mut self.inherent_self, inherent);
        syn::visit::visit_item_impl(self, node);
        self.inherent_self = previous;
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        if matches!(
            &node.vis,
            syn::Visibility::Public(_) | syn::Visibility::Restricted(_)
        ) {
            if let Some(self_type) = &self.inherent_self {
                let self_type = self_type.clone();
                let mut named = self.returns(&node.sig.output, Some(&self_type));
                named.extend(signature_names(&node.sig, &self_type));
                self.methods
                    .insert((self_type, node.sig.ident.to_string()), named);
            }
        }
        let previous = self.inherent_self.take();
        syn::visit::visit_impl_item_fn(self, node);
        self.inherent_self = previous;
    }
}

impl PreCheck {
    /// CK-2 over the shipped code of the pre-check crates under `root`.
    fn derive(root: &Path) -> Result<Self> {
        let mut collectors = Vec::new();
        for (dir, name) in PRE_CHECK_CRATES {
            let mut collector = PreCheckCollector::default();
            for (_, ast) in shipped_files(root, &[dir])? {
                collector.visit_file(&ast);
            }
            collectors.push((name, collector));
        }
        // Reach closure over the three crates' types and aliases together: a
        // `fsl-forms` return can reach a `fsl-cst` node through a field.
        let mut reached = BTreeSet::new();
        let mut pending: Vec<String> = collectors
            .iter()
            .flat_map(|(_, c)| c.returned.iter().cloned())
            .collect();
        while let Some(name) = pending.pop() {
            if !reached.insert(name.clone()) {
                continue;
            }
            for (_, collector) in &collectors {
                if let Some((_, mentions)) = collector.definitions.get(&name) {
                    pending.extend(mentions.iter().cloned());
                }
            }
        }
        // Configuration: what a stage function takes and no stage function
        // returns, though a stage output may hold it (`fsl_cst::SyntaxLimits` in
        // `ParsedSource`).
        let stage_returns: BTreeSet<&String> = collectors
            .iter()
            .flat_map(|(_, c)| &c.stage_returns)
            .collect();
        let configuration: BTreeSet<String> = collectors
            .iter()
            .flat_map(|(_, c)| &c.stage_parameters)
            .filter(|name| !stage_returns.contains(name))
            .cloned()
            .collect();
        let mut pre_check = Self::default();
        for (name, collector) in &collectors {
            let fielded = collector
                .definitions
                .iter()
                .filter(|(type_name, (has_fields, _))| {
                    *has_fields
                        && reached.contains(*type_name)
                        && !configuration.contains(*type_name)
                })
                .map(|(type_name, _)| type_name.clone())
                .collect();
            pre_check.types.insert(name, fielded);
        }
        let mut representations: BTreeSet<String> =
            pre_check.types.values().flatten().cloned().collect();
        representations.insert(S3_CONSTRUCTOR.receiver.to_owned());
        let aliases: BTreeMap<&String, &BTreeSet<String>> =
            collectors.iter().flat_map(|(_, c)| &c.aliases).collect();
        // Configuration construction: a method of a configuration type whose
        // signature (bar its receiver), read through `type` aliases, names no
        // pre-check representation (`ParserContext::new`, `Limits::with_*`).
        // It is not a pre-check stage.
        let names_representation = |named: &BTreeSet<String>| {
            let mut seen = BTreeSet::new();
            let mut pending: Vec<&String> = named.iter().collect();
            while let Some(name) = pending.pop() {
                if !seen.insert(name) {
                    continue;
                }
                if representations.contains(name) {
                    return true;
                }
                if let Some(target) = aliases.get(name) {
                    pending.extend(target.iter());
                }
            }
            false
        };
        let mut configuration_stage_methods: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut kept = Vec::new();
        for (name, collector) in &collectors {
            let mut methods = BTreeSet::new();
            for ((owner, method), named) in &collector.methods {
                let configuration_owner = configuration.contains(owner);
                if configuration_owner && !names_representation(named) {
                    continue;
                }
                if configuration_owner {
                    configuration_stage_methods
                        .entry(method.clone())
                        .or_default()
                        .insert(format!("{name}::{owner}::{method}"));
                }
                methods.insert((owner.clone(), method.clone()));
            }
            kept.push((*name, methods));
        }
        for ((name, collector), (_, methods)) in collectors.into_iter().zip(kept) {
            pre_check.functions.insert(name, collector.functions);
            pre_check.methods.insert(name, methods);
        }
        pre_check.configuration_stage_methods = configuration_stage_methods;
        Ok(pre_check)
    }

    /// The pre-check crate a path rooted at `first` belongs to.
    #[ix_trace_rs::string_edge]
    fn crate_named(first: &str) -> Option<&'static str> {
        PRE_CHECK_CRATES
            .iter()
            .map(|(_, name)| *name)
            .find(|name| *name == first)
    }

    /// Whether the resolved type path `segments` is a pre-check
    /// representation.
    #[ix_trace_rs::string_edge]
    fn is_representation(&self, segments: &[String]) -> bool {
        let (Some(first), Some(last)) = (segments.first(), segments.last()) else {
            return false;
        };
        last == S3_CONSTRUCTOR.receiver
            || (first == CONTRACT_MODEL && !ADDRESSING_TYPES.contains(&last.as_str()))
            || Self::crate_named(first)
                .is_some_and(|name| self.types.get(name).is_some_and(|t| t.contains(last)))
    }

    /// Whether the resolved value path `segments` names a pre-check stage
    /// function.
    #[ix_trace_rs::string_edge]
    fn is_stage_function(&self, segments: &[String]) -> bool {
        let [.., owner, last] = segments else {
            return false;
        };
        if owner == S3_CONSTRUCTOR.receiver && S3_ENTRY_NAMES.contains(&last.as_str()) {
            return true;
        }
        let Some(name) = segments.first().and_then(|first| Self::crate_named(first)) else {
            return false;
        };
        self.functions.get(name).is_some_and(|f| f.contains(last))
            || self
                .methods
                .get(name)
                .is_some_and(|m| m.contains(&(owner.clone(), last.clone())))
    }
}

/// One stage-crate file's `use` table.
#[derive(Debug, Default)]
struct UseTable {
    /// Local name -> every path it is bound to.
    bindings: BTreeMap<String, Vec<Vec<String>>>,
    /// Every glob import's prefix.
    globs: Vec<Vec<String>>,
    /// Whether only `pub use` items are read (a re-export table).
    public_only: bool,
}

impl UseTable {
    #[ix_trace_rs::string_edge]
    #[implements("FR-356-AC-10")]
    fn add(&mut self, tree: &syn::UseTree) {
        for leaf in crate::walk::use_leaves(tree) {
            let mut path: Vec<String> = leaf.prefix.iter().map(ToString::to_string).collect();
            match leaf.kind {
                UseLeafKind::Name(name) => {
                    let ident = name.ident.to_string();
                    if ident == "self" {
                        if let Some(last) = path.last() {
                            self.bind(last.clone(), path);
                        }
                    } else {
                        path.push(ident.clone());
                        self.bind(ident, path);
                    }
                }
                UseLeafKind::Rename(rename) => {
                    let ident = rename.ident.to_string();
                    if ident != "self" {
                        path.push(ident);
                    }
                    self.bind(rename.rename.to_string(), path);
                }
                UseLeafKind::Glob(_) => self.globs.push(path),
            }
        }
    }

    fn bind(&mut self, name: String, path: Vec<String>) {
        self.bindings.entry(name).or_default().push(path);
    }
}

impl<'ast> Visit<'ast> for UseTable {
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

    fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
        let public = matches!(node.vis, syn::Visibility::Public(_));
        if !has_cfg_test(&node.attrs) && (public || !self.public_only) {
            self.add(&node.tree);
        }
    }
}

/// The stage crates' `use` tables and `type` aliases.
struct Resolver<'a> {
    pre_check: &'a PreCheck,
    /// Per file, by the index [`scan`] gives it.
    uses: Vec<UseTable>,
    /// Alias name -> every (file index, target) it is declared with.
    aliases: BTreeMap<String, Vec<(usize, &'a syn::Type)>>,
    /// The re-exports followed into pre-check crates.
    reexports: Reexports,
}

/// (re-exporting crate, name) -> every pre-check path a `pub use` of that
/// crate binds the name to.
type Reexports = BTreeMap<(String, String), Vec<Vec<String>>>;

/// A name that roots a path in the current crate.
#[ix_trace_rs::string_edge]
fn is_local_root(first: &str) -> bool {
    matches!(first, "crate" | "self" | "super" | "Self")
}

impl Resolver<'_> {
    /// `segments` (written in file `file`) with its first segment expanded
    /// through the file's `use` table, or through its globs when it is a
    /// lone name; unchanged when nothing binds it.
    fn expand_uses(&self, file: usize, segments: &[String]) -> Vec<Vec<String>> {
        let Some((first, rest)) = segments.split_first() else {
            return Vec::new();
        };
        let table = &self.uses[file];
        let mut expanded = match table.bindings.get(first) {
            Some(bound) => bound
                .iter()
                .map(|path| path.iter().chain(rest).cloned().collect())
                .collect(),
            None => {
                let mut expanded = vec![segments.to_vec()];
                if rest.is_empty() {
                    expanded.extend(table.globs.iter().map(|glob| {
                        glob.iter()
                            .cloned()
                            .chain(std::iter::once(first.clone()))
                            .collect()
                    }));
                }
                expanded
            }
        };
        let followed: Vec<Vec<String>> = expanded
            .iter()
            .flat_map(|candidate| self.follow_reexports(candidate))
            .collect();
        expanded.extend(followed);
        expanded
    }

    /// `candidate` with a re-exported segment replaced by the pre-check path
    /// the re-export names: `fsl_semantics::m::X::f` -> `fsl_forms::X::f`.
    fn follow_reexports(&self, candidate: &[String]) -> Vec<Vec<String>> {
        let Some((first, rest)) = candidate.split_first() else {
            return Vec::new();
        };
        let mut followed = Vec::new();
        for (index, segment) in rest.iter().enumerate() {
            let key = (first.clone(), segment.clone());
            for target in self.reexports.get(&key).into_iter().flatten() {
                followed.push(target.iter().chain(&rest[index + 1..]).cloned().collect());
            }
        }
        followed
    }

    /// The `type` alias a resolved path names, if it is local (rooted in
    /// the current crate or a lone name) and its last segment is one.
    fn local_alias<'s>(&'s self, segments: &[String]) -> Option<&'s [(usize, &'s syn::Type)]> {
        let first = segments.first()?;
        if segments.len() > 1 && !is_local_root(first) {
            return None;
        }
        self.aliases.get(segments.last()?).map(Vec::as_slice)
    }

    /// The pre-check representations the type path `path` (in file `file`)
    /// names, seen through `use` items and `type` aliases; each alias name
    /// in `seen` is expanded once.
    #[implements("FR-356-AC-10")]
    fn representations(
        &self,
        file: usize,
        path: &syn::Path,
        seen: &mut BTreeSet<String>,
    ) -> BTreeSet<String> {
        struct Representations<'r, 'a, 's> {
            resolver: &'r Resolver<'a>,
            seen: &'s mut BTreeSet<String>,
            found: BTreeSet<String>,
        }
        impl<'r> filament_walk::Walk for Representations<'r, '_, '_> {
            type Node = (usize, &'r syn::Path);
            type Frame = ();
            type Stop = std::convert::Infallible;

            fn enter(
                &mut self,
                (file, path): (usize, &'r syn::Path),
                children: &mut filament_walk::Children<'_, (usize, &'r syn::Path)>,
            ) -> ControlFlow<Self::Stop> {
                let resolver = self.resolver;
                for candidate in resolver.expand_uses(file, &path_segments(path)) {
                    if resolver.pre_check.is_representation(&candidate) {
                        self.found.insert(candidate.join("::"));
                    } else if let Some(targets) = resolver.local_alias(&candidate) {
                        let Some(alias) = candidate.last() else {
                            continue;
                        };
                        if !self.seen.insert(alias.clone()) {
                            continue;
                        }
                        for (alias_file, ty) in targets {
                            let mut paths = PathCollector::default();
                            paths.visit_type(ty);
                            children.extend(paths.0.into_iter().map(|inner| (*alias_file, inner)));
                        }
                    }
                }
                ControlFlow::Continue(())
            }

            fn exit(&mut self, (): ()) -> ControlFlow<Self::Stop> {
                ControlFlow::Continue(())
            }
        }
        let mut representations = Representations {
            resolver: self,
            seen,
            found: BTreeSet::new(),
        };
        let ControlFlow::Continue(()) = filament_walk::walk(&mut representations, (file, path));
        representations.found
    }

    /// The value path `path` (in file `file`) resolved through `use` items
    /// and, at its first segment, `type` aliases of a plain path type: each
    /// candidate after the paths its alias resolves to.
    #[implements("FR-356-AC-10")]
    fn value_paths(
        &self,
        file: usize,
        segments: &[String],
        seen: &mut BTreeSet<String>,
    ) -> Vec<Vec<String>> {
        let mut paths = ValuePaths {
            resolver: self,
            seen,
            resolved: Vec::new(),
        };
        let ControlFlow::Continue(()) =
            filament_walk::walk(&mut paths, ValueStep::Expand(file, segments.to_vec()));
        paths.resolved
    }
}

/// One step of [`Resolver::value_paths`].
enum ValueStep {
    /// Resolve a path of a file through its `use` items.
    Expand(usize, Vec<String>),
    /// Continue with the candidates of an expansion from `next` on.
    Candidates(Rc<[Vec<String>]>, usize),
    /// Emit a candidate after the paths its alias resolved to.
    Emit(Vec<String>),
}

struct ValuePaths<'r, 'a, 's> {
    resolver: &'r Resolver<'a>,
    seen: &'s mut BTreeSet<String>,
    resolved: Vec<Vec<String>>,
}

impl filament_walk::Walk for ValuePaths<'_, '_, '_> {
    type Node = ValueStep;
    type Frame = ();
    type Stop = std::convert::Infallible;

    fn enter(
        &mut self,
        step: ValueStep,
        children: &mut filament_walk::Children<'_, ValueStep>,
    ) -> ControlFlow<Self::Stop> {
        let (candidates, next): (Rc<[Vec<String>]>, usize) = match step {
            ValueStep::Expand(file, segments) => {
                (self.resolver.expand_uses(file, &segments).into(), 0)
            }
            ValueStep::Candidates(candidates, next) => (candidates, next),
            ValueStep::Emit(candidate) => {
                self.resolved.push(candidate);
                return ControlFlow::Continue(());
            }
        };
        for (index, candidate) in candidates.iter().enumerate().skip(next) {
            if candidate.len() > 1 {
                if let Some(targets) = self.resolver.aliases.get(&candidate[0]) {
                    if self.seen.insert(candidate[0].clone()) {
                        for (alias_file, ty) in targets {
                            if let syn::Type::Path(type_path) = ty {
                                let mut spliced = path_segments(&type_path.path);
                                spliced.extend(candidate[1..].iter().cloned());
                                children.push(ValueStep::Expand(*alias_file, spliced));
                            }
                        }
                        children.push(ValueStep::Emit(candidate.clone()));
                        children.push(ValueStep::Candidates(Rc::clone(&candidates), index + 1));
                        return ControlFlow::Continue(());
                    }
                }
            }
            self.resolved.push(candidate.clone());
        }
        ControlFlow::Continue(())
    }

    fn exit(&mut self, (): ()) -> ControlFlow<Self::Stop> {
        ControlFlow::Continue(())
    }
}

/// Every `syn::Path` a node holds, outermost first.
#[derive(Default)]
struct PathCollector<'ast>(Vec<&'ast syn::Path>);

impl<'ast> Visit<'ast> for PathCollector<'ast> {
    fn visit_path(&mut self, node: &'ast syn::Path) {
        self.0.push(node);
        syn::visit::visit_path(self, node);
    }
}

/// The per-file walk that applies CK-3 and CK-4.
struct StageScanner<'r, 'a> {
    resolver: &'r Resolver<'a>,
    file_index: usize,
    file: &'r str,
    findings: &'r mut BTreeSet<Finding>,
    /// The inherent `impl` block's `Self` type, if inside one.
    inherent_self: Option<String>,
    /// Whether inside a trait `impl` (whose methods are not entries).
    in_trait_impl: bool,
    /// The innermost enclosing function's display name.
    function: Option<String>,
    /// That function's parameters that nothing in its body rebinds, with the
    /// paths each one's declared type (references stripped) resolves to.
    receivers: Receivers,
}

/// Parameter name -> the resolved paths of its declared type.
type Receivers = BTreeMap<String, Vec<Vec<String>>>;

/// Every name a pattern under a node binds.
#[derive(Default)]
struct BoundNames(BTreeSet<String>);

impl<'ast> Visit<'ast> for BoundNames {
    fn visit_pat_ident(&mut self, node: &'ast syn::PatIdent) {
        self.0.insert(node.ident.to_string());
        syn::visit::visit_pat_ident(self, node);
    }
}

impl StageScanner<'_, '_> {
    fn signature(&mut self, name: &str, sig: &syn::Signature) {
        let mut paths = PathCollector::default();
        paths.visit_generics(&sig.generics);
        for input in &sig.inputs {
            paths.visit_fn_arg(input);
        }
        for path in paths.0 {
            for named in self
                .resolver
                .representations(self.file_index, path, &mut BTreeSet::new())
            {
                self.findings.insert(Finding {
                    file: self.file.to_owned(),
                    line: sig.ident.span().start().line,
                    rule: Rule::Signature,
                    function: name.to_owned(),
                    named,
                });
            }
        }
    }

    fn reconstruction(&mut self, segments: &[String], line: usize) {
        let Some(function) = &self.function else {
            return;
        };
        for resolved in self
            .resolver
            .value_paths(self.file_index, segments, &mut BTreeSet::new())
        {
            if self.resolver.pre_check.is_stage_function(&resolved) {
                self.findings.insert(Finding {
                    file: self.file.to_owned(),
                    line,
                    rule: Rule::Reconstruction,
                    function: function.clone(),
                    named: resolved.join("::"),
                });
            }
        }
    }

    fn receivers(&self, sig: &syn::Signature, body: Option<&syn::Block>) -> Receivers {
        let mut rebound = BoundNames::default();
        if let Some(body) = body {
            rebound.visit_block(body);
        }
        sig.inputs
            .iter()
            .filter_map(|input| {
                let syn::FnArg::Typed(typed) = input else {
                    return None;
                };
                let syn::Pat::Ident(pattern) = &*typed.pat else {
                    return None;
                };
                let name = pattern.ident.to_string();
                let mut ty = &*typed.ty;
                while let syn::Type::Reference(reference) = ty {
                    ty = &reference.elem;
                }
                let syn::Type::Path(path) = ty else {
                    return None;
                };
                let paths = self.resolver.value_paths(
                    self.file_index,
                    &path_segments(&path.path),
                    &mut BTreeSet::new(),
                );
                (!rebound.0.contains(&name)).then_some((name, paths))
            })
            .collect()
    }

    /// The configuration types' stage methods a `.method(..)` call on
    /// `receiver` may reach: only the receiver's own when its declared type
    /// names one of them, every one otherwise.
    #[ix_trace_rs::string_edge]
    #[implements("FR-270-AC-2")]
    fn held_stage_methods(&self, receiver: &syn::Expr, method: &str) -> Vec<String> {
        let Some(all) = self
            .resolver
            .pre_check
            .configuration_stage_methods
            .get(method)
        else {
            return Vec::new();
        };
        let declared = match receiver {
            syn::Expr::Path(path) => path
                .path
                .get_ident()
                .and_then(|ident| self.receivers.get(&ident.to_string())),
            _ => None,
        };
        let own: Vec<String> = all
            .iter()
            .filter(|named| {
                declared.into_iter().flatten().any(|path| {
                    let (Some(first), Some(owner)) = (path.first(), path.last()) else {
                        return false;
                    };
                    **named == format!("{first}::{owner}::{method}")
                })
            })
            .cloned()
            .collect();
        if own.is_empty() {
            all.iter().cloned().collect()
        } else {
            own
        }
    }

    fn within(&mut self, name: String, receivers: Receivers, visit: impl FnOnce(&mut Self)) {
        let previous = (
            self.function.replace(name),
            std::mem::replace(&mut self.receivers, receivers),
        );
        visit(self);
        (self.function, self.receivers) = previous;
    }
}

impl<'ast> Visit<'ast> for StageScanner<'_, '_> {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_item_mod(self, node);
        }
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let self_name = fsl_string_edge::impl_self_name(&node.self_ty);
        let previous = (
            self.inherent_self.replace(self_name),
            std::mem::replace(&mut self.in_trait_impl, node.trait_.is_some()),
        );
        syn::visit::visit_item_impl(self, node);
        (self.inherent_self, self.in_trait_impl) = previous;
    }

    fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let previous = (
            self.inherent_self.replace(node.ident.to_string()),
            std::mem::replace(&mut self.in_trait_impl, true),
        );
        syn::visit::visit_item_trait(self, node);
        (self.inherent_self, self.in_trait_impl) = previous;
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let name = node.sig.ident.to_string();
        if matches!(node.vis, syn::Visibility::Public(_)) {
            self.signature(&name, &node.sig);
        }
        let outer = (
            self.inherent_self.take(),
            std::mem::take(&mut self.in_trait_impl),
        );
        let receivers = self.receivers(&node.sig, Some(&node.block));
        self.within(name, receivers, |this| {
            syn::visit::visit_item_fn(this, node);
        });
        (self.inherent_self, self.in_trait_impl) = outer;
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let owner = self.inherent_self.clone().unwrap_or_default();
        let name = format!("{owner}::{}", node.sig.ident);
        if !self.in_trait_impl && matches!(node.vis, syn::Visibility::Public(_)) {
            self.signature(&name, &node.sig);
        }
        let outer = (
            self.inherent_self.take(),
            std::mem::take(&mut self.in_trait_impl),
        );
        let receivers = self.receivers(&node.sig, Some(&node.block));
        self.within(name, receivers, |this| {
            syn::visit::visit_impl_item_fn(this, node);
        });
        (self.inherent_self, self.in_trait_impl) = outer;
    }

    fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let owner = self.inherent_self.clone().unwrap_or_default();
        let name = format!("{owner}::{}", node.sig.ident);
        let receivers = self.receivers(&node.sig, node.default.as_ref());
        self.within(name, receivers, |this| {
            syn::visit::visit_trait_item_fn(this, node);
        });
    }

    fn visit_path(&mut self, node: &'ast syn::Path) {
        self.reconstruction(&path_segments(node), node.span().start().line);
        syn::visit::visit_path(self, node);
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        // `<Owner>::f` and `<Owner as Trait>::f`: the self type is the owner.
        if let Some(qself) = &node.qself {
            if let syn::Type::Path(owner) = &*qself.ty {
                let mut segments = path_segments(&owner.path);
                segments.extend(
                    node.path
                        .segments
                        .iter()
                        .skip(qself.position)
                        .map(|segment| segment.ident.to_string()),
                );
                self.reconstruction(&segments, node.span().start().line);
            }
        }
        syn::visit::visit_expr_path(self, node);
    }

    #[ix_trace_rs::string_edge]
    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        if let Some(function) = &self.function {
            let method = node.method.to_string();
            if S3_ENTRY_NAMES.contains(&method.as_str()) {
                self.findings.insert(Finding {
                    file: self.file.to_owned(),
                    line: node.method.span().start().line,
                    rule: Rule::Reconstruction,
                    function: function.clone(),
                    named: format!("{}::{method}", S3_CONSTRUCTOR.receiver),
                });
            }
            // A held configuration value's stage method (`parser.parse(..)`);
            // an argument-free call is not one (`str::parse`).
            if !node.args.is_empty() {
                for named in self.held_stage_methods(&node.receiver, &method) {
                    self.findings.insert(Finding {
                        file: self.file.to_owned(),
                        line: node.method.span().start().line,
                        rule: Rule::Reconstruction,
                        function: function.clone(),
                        named,
                    });
                }
            }
        }
        syn::visit::visit_expr_method_call(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        let parser = Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated;
        if let Ok(expressions) = node.parse_body_with(parser) {
            for expression in &expressions {
                self.visit_expr(expression);
            }
        }
        syn::visit::visit_macro(self, node);
    }
}

/// Whether `file` is in `fsl-replay`'s `spine` module.
fn in_spine(file: &str) -> bool {
    SPINE.iter().any(|path| {
        if path.ends_with('/') {
            file.starts_with(path)
        } else {
            file == *path
        }
    })
}

/// Every finding of CK-3 and CK-4 over the shipped code under `root`.
pub fn scan(root: &Path) -> Result<Vec<Finding>> {
    let pre_check = PreCheck::derive(root)?;
    let files: Vec<(String, syn::File)> = shipped_files(root, &STAGE_CRATES)?
        .into_iter()
        .filter(|(file, _)| !in_spine(file))
        .collect();
    let mut uses = Vec::with_capacity(files.len());
    let mut aliases: BTreeMap<String, Vec<(usize, &syn::Type)>> = BTreeMap::new();
    for (index, (_, ast)) in files.iter().enumerate() {
        let mut table = UseTable::default();
        table.visit_file(ast);
        uses.push(table);
        let mut collector = AliasCollector::default();
        collector.visit_file(ast);
        for (name, ty) in collector.0 {
            aliases.entry(name).or_default().push((index, ty));
        }
    }
    let resolver = Resolver {
        pre_check: &pre_check,
        uses,
        aliases,
        reexports: reexports(root)?,
    };
    let mut findings = BTreeSet::new();
    for (index, (file, ast)) in files.iter().enumerate() {
        StageScanner {
            resolver: &resolver,
            file_index: index,
            file,
            findings: &mut findings,
            inherent_self: None,
            in_trait_impl: false,
            function: None,
            receivers: Receivers::new(),
        }
        .visit_file(ast);
    }
    Ok(findings.into_iter().collect())
}

/// Whether a resolved path is rooted at a pre-check crate or at
/// `filament-contract-model`.
#[ix_trace_rs::string_edge]
fn is_pre_check_rooted(path: &[String]) -> bool {
    path.first()
        .is_some_and(|first| first == CONTRACT_MODEL || PreCheck::crate_named(first).is_some())
}

/// Every `pub use` of [`REEXPORTING_CRATES`] that binds a name to a path in
/// a pre-check crate or `filament-contract-model`.
fn reexports(root: &Path) -> Result<Reexports> {
    let mut reexports = Reexports::new();
    for (dir, name) in REEXPORTING_CRATES {
        for (_, ast) in shipped_files(root, &[dir])? {
            let mut table = UseTable {
                public_only: true,
                ..UseTable::default()
            };
            table.visit_file(&ast);
            for (bound, paths) in table.bindings {
                for path in paths.into_iter().filter(|path| is_pre_check_rooted(path)) {
                    reexports
                        .entry((name.to_owned(), bound.clone()))
                        .or_default()
                        .push(path);
                }
            }
        }
    }
    Ok(reexports)
}

/// Every shipped module-level `type` alias in a file.
#[derive(Default)]
struct AliasCollector<'ast>(Vec<(String, &'ast syn::Type)>);

impl<'ast> Visit<'ast> for AliasCollector<'ast> {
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

    fn visit_item_type(&mut self, node: &'ast syn::ItemType) {
        if !has_cfg_test(&node.attrs) {
            self.0.push((node.ident.to_string(), &node.ty));
        }
    }
}

/// `arch-lint checked-input --fsl <workspace>`: every finding, or a one-line summary.
#[implements("FR-270-AC-4")]
pub fn run(root: &Path) -> Result<String> {
    let findings = scan(root).map_err(|error| {
        if error.code == Code::SourceParse {
            Error::new(Code::CheckedInput, error.to_string())
        } else {
            error
        }
    })?;
    let mut output = String::new();
    let mut undisposed = Vec::new();
    let mut dispositions = 0;
    for finding in findings {
        if let Some(reason) = disposition(&finding) {
            dispositions += 1;
            output.push_str(&format!(
                "checked-input: allowed {} `{}` naming `{}`: {reason}\n",
                finding.rule, finding.function, finding.named
            ));
        } else {
            undisposed.push(finding);
        }
    }
    if undisposed.is_empty() {
        output.push_str(&format!(
            "checked-input: {dispositions} findings have exact name-and-reason dispositions; no undisposed stage entry takes or rebuilds a pre-check representation.\n"
        ));
        Ok(output)
    } else {
        output.push_str(&undisposed
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("\n"));
        Err(Error::new(Code::CheckedInput, output))
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;

    use ix_trace_rs::trace;

    use super::*;

    fn workspace_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("arch-lint has a workspace root parent")
            .to_path_buf()
    }

    fn copy_tree(from: &Path, to: &Path) {
        fs::create_dir_all(to).expect("create directory");
        for entry in fs::read_dir(from).expect("read directory") {
            let entry = entry.expect("directory entry");
            let target = to.join(entry.file_name());
            if entry.path().is_dir() {
                copy_tree(&entry.path(), &target);
            } else {
                fs::copy(entry.path(), &target).expect("copy file");
            }
        }
    }

    /// A copy of the scanned trees with `plants` written into it.
    fn planted_copy(plants: &[(&str, &str)]) -> tempfile::TempDir {
        let copy = tempfile::tempdir().expect("temporary directory");
        let root = workspace_root();
        let dirs = PRE_CHECK_CRATES
            .iter()
            .chain(&REEXPORTING_CRATES)
            .map(|(dir, _)| *dir)
            .chain(STAGE_CRATES);
        for dir in dirs {
            copy_tree(&root.join(dir), &copy.path().join(dir));
        }
        for (file, source) in plants {
            let path = copy.path().join(file);
            fs::create_dir_all(path.parent().expect("planted file has a parent"))
                .expect("create directory");
            if SPINE.contains(file) {
                let mut existing = fs::read_to_string(&path).expect("spine module exists");
                existing.push_str(source);
                fs::write(path, existing).expect("append plant to spine module");
            } else {
                fs::write(path, source).expect("write plant");
            }
        }
        copy
    }

    fn baseline_findings() -> &'static BTreeSet<Finding> {
        static BASELINE: std::sync::OnceLock<BTreeSet<Finding>> = std::sync::OnceLock::new();
        BASELINE.get_or_init(|| {
            scan(&workspace_root())
                .expect("workspace scan runs")
                .into_iter()
                .collect()
        })
    }

    #[test]
    #[trace("FR-270-AC-4")]
    fn only_exact_named_checked_input_findings_are_disposed() {
        let listed = finding(
            "fsl-replay-settle/src/model_check/graph_settle.rs",
            129,
            Rule::Reconstruction,
            "settle_timed_graph_completion",
            "PackageDeclarations::check",
        );
        assert_eq!(
            disposition(&listed),
            Some("settlement independently rechecks the timed graph model")
        );

        let different_function = finding(
            "fsl-replay-settle/src/model_check/graph_settle.rs",
            129,
            Rule::Reconstruction,
            "settle_other_route",
            "PackageDeclarations::check",
        );
        assert_eq!(disposition(&different_function), None);

        let different_file = finding(
            "fsl-replay-settle/src/model_check/other.rs",
            129,
            Rule::Reconstruction,
            "settle_timed_graph_completion",
            "PackageDeclarations::check",
        );
        assert_eq!(disposition(&different_file), None);

        let different_name = finding(
            "fsl-replay-settle/src/model_check/graph_settle.rs",
            129,
            Rule::Reconstruction,
            "settle_timed_graph_completion",
            "other::PackageDeclarations::check",
        );
        assert_eq!(disposition(&different_name), None);
    }

    #[test]
    #[trace("FR-270-AC-4")]
    fn every_checked_input_baseline_finding_has_an_explicit_disposition() {
        let findings = scan(&workspace_root()).expect("workspace scan runs");
        assert_eq!(findings.len(), FINDING_DISPOSITIONS.len());
        for finding in findings {
            assert!(
                disposition(&finding).is_some(),
                "undisposed checked-input finding: {finding}"
            );
        }
    }

    fn scan_planted(plants: &[(&str, &str)]) -> Vec<Finding> {
        let baseline = baseline_findings();
        scan(planted_copy(plants).path())
            .expect("planted scan runs")
            .into_iter()
            .filter(|finding| {
                !baseline.iter().any(|known| {
                    known.file == finding.file
                        && known.rule == finding.rule
                        && known.function == finding.function
                        && known.named == finding.named
                })
            })
            .collect()
    }


    fn finding(file: &str, line: usize, rule: Rule, function: &str, named: &str) -> Finding {
        Finding {
            file: file.to_owned(),
            line,
            rule,
            function: function.to_owned(),
            named: named.to_owned(),
        }
    }

    const EVAL_PLANT: &str = "fsl-eval/src/plant.rs";
    const ROUTE_PLANT: &str = "fsl-route/src/plant.rs";
    const REPLAY_PLANT: &str = "fsl-replay/src/plant.rs";

    /// TC-745 step 1: each planted signature gives one `signature` finding
    /// naming the planted file and line, the entry and the type.
    #[test]
    #[trace("TC-745", "FR-270-AC-1")]
    fn tc_745_planted_signatures_fail_the_gate() {
        let cases = [
            (
                EVAL_PLANT,
                "pub fn plant(e: &fsl_forms::Expression) {}\n",
                finding(
                    EVAL_PLANT,
                    1,
                    Rule::Signature,
                    "plant",
                    "fsl_forms::Expression",
                ),
            ),
            (
                EVAL_PLANT,
                "use fsl_forms::Expression as Expr;\npub fn plant(e: &Expr) {}\n",
                finding(
                    EVAL_PLANT,
                    2,
                    Rule::Signature,
                    "plant",
                    "fsl_forms::Expression",
                ),
            ),
            (
                EVAL_PLANT,
                "type PlantedNode = fsl_cst::CstNode;\npub fn plant(n: &PlantedNode) {}\n",
                finding(EVAL_PLANT, 2, Rule::Signature, "plant", "fsl_cst::CstNode"),
            ),
            (
                ROUTE_PLANT,
                "use fsl_semantics::check::PackageDeclarations;\npub struct Planted;\n\
                 impl Planted {\n    pub fn plant(&self, d: Option<Vec<&PackageDeclarations>>) {}\n}\n",
                finding(
                    ROUTE_PLANT,
                    4,
                    Rule::Signature,
                    "Planted::plant",
                    "fsl_semantics::check::PackageDeclarations",
                ),
            ),
            (
                REPLAY_PLANT,
                "pub fn plant(p: &filament_contract_model::ContractPackage) {}\n",
                finding(
                    REPLAY_PLANT,
                    1,
                    Rule::Signature,
                    "plant",
                    "filament_contract_model::ContractPackage",
                ),
            ),
            // The addressing exemption is by exact name: a non-exempt model
            // type beside an exempt one still fails, naming only the former.
            (
                EVAL_PLANT,
                "use filament_contract_model::{CheckedNodeId, ContractPackage};\n\
                 pub fn plant(c: &CheckedNodeId, p: &ContractPackage) {}\n",
                finding(
                    EVAL_PLANT,
                    2,
                    Rule::Signature,
                    "plant",
                    "filament_contract_model::ContractPackage",
                ),
            ),
        ];
        for (file, source, expected) in cases {
            assert_eq!(scan_planted(&[(file, source)]), vec![expected], "{source}");
        }
        // ADR-032 CK-2: a pre-check type that `fsl-semantics` re-exports is
        // still caught under the re-exporting path.
        assert_eq!(
            scan_planted(&[
                (
                    "fsl-semantics/src/plant.rs",
                    "pub use fsl_forms::Expression;\n"
                ),
                (
                    EVAL_PLANT,
                    "pub fn plant(e: &fsl_semantics::plant::Expression) {}\n"
                ),
            ]),
            vec![finding(
                EVAL_PLANT,
                1,
                Rule::Signature,
                "plant",
                "fsl_forms::Expression"
            )]
        );
    }

    /// TC-745 step 2: a stage-crate function that calls a pre-check stage
    /// function is a `reconstruction` finding whatever its signature; the
    /// same call in `spine` is not.
    #[test]
    #[trace("TC-745", "FR-270-AC-2")]
    fn tc_745_planted_reconstruction_fails_the_gate() {
        let parse = "fn plant(graph: &fsl_semantics::CheckedGraph) {\n    \
                     let _ = fsl_cst::parse_source(&qsl3309_parser_context, source, limits);\n}\n";
        assert_eq!(
            scan_planted(&[(EVAL_PLANT, parse)]),
            vec![finding(
                EVAL_PLANT,
                2,
                Rule::Reconstruction,
                "plant",
                "fsl_cst::parse_source"
            )]
        );
        let check = "fn plant(limits: CheckingLimits) {\n    \
                     let _ = PackageDeclarations::check(declarations, limits);\n}\n";
        assert_eq!(
            scan_planted(&[(ROUTE_PLANT, check)]),
            vec![finding(
                ROUTE_PLANT,
                2,
                Rule::Reconstruction,
                "plant",
                "PackageDeclarations::check"
            )]
        );
        let qualified = "fn plant(limits: CheckingLimits) {\n    \
                         let _ = <PackageDeclarations>::check(declarations, limits);\n}\n";
        assert_eq!(
            scan_planted(&[(ROUTE_PLANT, qualified)]),
            vec![finding(
                ROUTE_PLANT,
                2,
                Rule::Reconstruction,
                "plant",
                "PackageDeclarations::check"
            )]
        );
        // The S3 input from a `pub` function, never named, then checked.
        let method = "fn plant(view: &View) -> Result<CheckedGraph, Refusal> {\n    \
                      checked_dispatch_operation(view, root, clauses, source, package_name, meter)?\n        \
                      .check(limits)\n}\n";
        assert_eq!(
            scan_planted(&[(EVAL_PLANT, method)]),
            vec![finding(
                EVAL_PLANT,
                3,
                Rule::Reconstruction,
                "plant",
                "PackageDeclarations::check"
            )]
        );
        // A configuration type's method that returns a pre-check
        // representation is still a stage function.
        let context_parse = "fn plant(parser: &fsl_cst::ParserContext) {\n    \
                             let _ = fsl_cst::ParserContext::parse_source(parser, source, limits);\n}\n";
        assert_eq!(
            scan_planted(&[(REPLAY_PLANT, context_parse)]),
            vec![finding(
                REPLAY_PLANT,
                2,
                Rule::Reconstruction,
                "plant",
                "fsl_cst::ParserContext::parse_source"
            )]
        );
        // The same stage method by method-call syntax on a held context.
        let context_method = "fn plant(parser: &fsl_cst::ParserContext) {\n    \
                              let _ = parser.parse_source(source, limits);\n}\n";
        assert_eq!(
            scan_planted(&[(REPLAY_PLANT, context_method)]),
            vec![finding(
                REPLAY_PLANT,
                2,
                Rule::Reconstruction,
                "plant",
                "fsl_cst::ParserContext::parse_source"
            )]
        );
        // A receiver whose type the scan cannot tell: each configuration
        // type with that stage method is named.
        let untyped_receiver = "fn plant() {\n    \
                                let _ = held().parse_source(source, limits);\n}\n";
        assert_eq!(
            scan_planted(&[(REPLAY_PLANT, untyped_receiver)]),
            ["fsl_cst", "fsl_forms"].map(|layer| finding(
                REPLAY_PLANT,
                2,
                Rule::Reconstruction,
                "plant",
                &format!("{layer}::ParserContext::parse_source")
            ))
        );
        assert_eq!(
            scan_planted(&[("fsl-replay/src/spine/plant.rs", parse)]),
            vec![]
        );
    }

    /// TC-745 step 2 (CK-4): parser calls and `.check(..)` are findings even
    /// when the receiver has an unrelated runtime type.
    #[test]
    #[trace("TC-745", "FR-270-AC-2")]
    fn tc_745_forms_context_and_unrelated_runtime_method_are_distinguished() {
        let source = "fn qualified(parser: &fsl_forms::ParserContext) {\n    \
                      let _ = fsl_forms::ParserContext::parse_source(parser, source, limits);\n}\n\
                      fn receiver(parser: &fsl_forms::ParserContext) {\n    \
                      let _ = parser.parse_source(source, limits);\n}\n\
                      mod other { pub mod native { pub struct Native; impl Native { pub fn check(&self, _: u8) {} } } }\n\
                      fn runtime(runtime: &other::native::Native) { runtime.check(0); }\n";
        assert_eq!(
            scan_planted(&[(REPLAY_PLANT, source)]),
            [
                finding(
                    REPLAY_PLANT,
                    2,
                    Rule::Reconstruction,
                    "qualified",
                    "fsl_forms::ParserContext::parse_source"
                ),
                finding(
                    REPLAY_PLANT,
                    5,
                    Rule::Reconstruction,
                    "receiver",
                    "fsl_forms::ParserContext::parse_source"
                ),
                finding(
                    REPLAY_PLANT,
                    8,
                    Rule::Reconstruction,
                    "runtime",
                    "PackageDeclarations::check"
                ),
            ]
        );
    }

    /// TC-745 step 2 (CK-4): every path in the moved spine set is excluded.
    #[test]
    #[trace("TC-745", "FR-270-AC-2")]
    fn tc_745_all_spine_paths_are_excluded_from_reconstruction_scan() {
        let plant = "fn plant(graph: &fsl_semantics::CheckedGraph) {\n    \
                     let _ = fsl_cst::parse_source(&context, source, limits);\n}\n";
        let files: Vec<String> = SPINE
            .iter()
            .map(|path| {
                path.strip_suffix('/').map_or_else(
                    || (*path).to_owned(),
                    |directory| format!("{directory}/plant.rs"),
                )
            })
            .collect();
        let plants: Vec<(&str, &str)> = files.iter().map(|file| (file.as_str(), plant)).collect();
        assert_eq!(scan_planted(&plants), []);
    }

    /// TC-745 step 2 (CK-4): a parameter the body rebinds no longer states
    /// the receiver's type, so every configuration type with that stage
    /// method is named.
    #[test]
    #[trace("TC-745", "FR-270-AC-2")]
    fn tc_745_a_rebound_receiver_parameter_names_every_candidate() {
        let shadowed = "fn plant(parser: &fsl_cst::ParserContext) {\n    \
                        let parser = held(parser); let _ = parser.parse_source(source, limits);\n}\n";
        assert_eq!(
            scan_planted(&[(REPLAY_PLANT, shadowed)]),
            ["fsl_cst", "fsl_forms"].map(|layer| finding(
                REPLAY_PLANT,
                2,
                Rule::Reconstruction,
                "plant",
                &format!("{layer}::ParserContext::parse_source")
            ))
        );
    }

    /// TC-745 step 2 (CK-4): a configuration type's method stays a stage
    /// function when its signature names a pre-check representation through
    /// a `type` alias return, an out-parameter, a generic bound or a `where`
    /// bound. Each case is planted in a copy of `fsl-cst` with a replay
    /// caller.
    #[test]
    #[trace("TC-745", "FR-270-AC-2")]
    fn tc_745_configuration_methods_naming_a_representation_are_stages() {
        const CST_PLANT: &str = "fsl-cst/src/plant.rs";
        let cases = [
            (
                "plant_alias",
                "pub type PlantedParsed = Result<ParsedSource, ()>;\n\
                 impl ParserContext {\n    \
                 pub fn plant_alias(&self) -> PlantedParsed {\n        todo!()\n    }\n}\n",
            ),
            (
                "plant_out",
                "impl ParserContext {\n    \
                 pub fn plant_out(&self, out: &mut ParsedSource) {}\n}\n",
            ),
            (
                "plant_bound",
                "impl ParserContext {\n    \
                 pub fn plant_bound<F: FnOnce(ParsedSource)>(&self, f: F) {}\n}\n",
            ),
            (
                "plant_where",
                "impl ParserContext {\n    \
                 pub fn plant_where<F>(&self, f: F)\n    where\n        \
                 F: FnOnce(ParsedSource),\n    {\n    }\n}\n",
            ),
        ];
        for (method, definition) in cases {
            let caller = format!(
                "fn plant(parser: &fsl_cst::ParserContext) {{\n    \
                 let _ = fsl_cst::ParserContext::{method}(parser);\n}}\n"
            );
            assert_eq!(
                scan_planted(&[(CST_PLANT, definition), (REPLAY_PLANT, &caller)]),
                vec![finding(
                    REPLAY_PLANT,
                    2,
                    Rule::Reconstruction,
                    "plant",
                    &format!("fsl_cst::ParserContext::{method}")
                )],
                "{method}"
            );
        }
    }

    /// TC-745 step 2 (CK-4): every S3 entry point of TC-244's constructor
    /// table is a `reconstruction` finding, named by path and by method call.
    #[test]
    #[trace("TC-745", "FR-270-AC-2")]
    fn tc_745_every_s3_entry_point_is_a_reconstruction() {
        let planted = |file: &str, source: &str| -> Vec<Finding> {
            scan_planted(&[(file, source)])
                .into_iter()
                .filter(|found| found.file == file && found.rule == Rule::Reconstruction)
                .collect()
        };
        for entry in S3_ENTRY_NAMES {
            let path = format!(
                "fn plant(limits: CheckingLimits) {{\n    \
                 let _ = PackageDeclarations::{entry}(declarations, limits);\n}}\n"
            );
            let call = format!(
                "fn plant(view: &View) -> Result<CheckedGraph, Refusal> {{\n    \
                 checked_dispatch_operation(view, root, clauses, source, package_name, meter)?\n        \
                 .{entry}(limits)\n}}\n"
            );
            let named = format!("PackageDeclarations::{entry}");
            assert_eq!(
                planted(ROUTE_PLANT, &path),
                vec![finding(
                    ROUTE_PLANT,
                    2,
                    Rule::Reconstruction,
                    "plant",
                    &named
                )],
                "{entry} path"
            );
            assert_eq!(
                planted(EVAL_PLANT, &call),
                vec![finding(
                    EVAL_PLANT,
                    3,
                    Rule::Reconstruction,
                    "plant",
                    &named
                )],
                "{entry} call"
            );
        }
    }

    /// TC-745 step 3: closed vocabulary, configuration and test code give no
    /// finding; two planted signatures give two.
    #[test]
    #[trace("TC-745", "FR-270-AC-3")]
    fn tc_745_no_false_findings_and_every_finding_reported() {
        let look_alikes = [
            (
                EVAL_PLANT,
                "use fsl_forms::QuantifierKind;\npub fn plant(k: QuantifierKind) {}\n",
            ),
            (
                REPLAY_PLANT,
                "fn plant() -> fsl_cst::SyntaxLimits {\n    \
                 fsl_cst::SyntaxLimits { source_bytes: 1, ..fsl_cst::SyntaxLimits::default() }\n}\n",
            ),
            (
                EVAL_PLANT,
                "#[cfg(test)]\nmod t {\n    pub fn t(e: fsl_forms::Expression) {}\n}\n",
            ),
            // Configuration: a stage takes it and none returns it.
            (EVAL_PLANT, "pub fn plant(l: fsl_cst::SyntaxLimits) {}\n"),
            // Building configuration: a method of a configuration type that
            // returns no pre-check representation.
            (
                REPLAY_PLANT,
                "pub struct Owned {\n    parser: fsl_cst::ParserContext,\n}\n\
                 fn plant() -> Owned {\n    Owned { parser: fsl_cst::ParserContext::new() }\n}\n",
            ),
            (
                REPLAY_PLANT,
                "fn plant() -> (fsl_cst::SyntaxLimits, fsl_cst::format::FormatLimits) {\n    \
                 (\n        fsl_cst::SyntaxLimits::default().with_tokens(1).with_nodes(1),\n        \
                 fsl_cst::format::FormatLimits::default().with_output_bytes(1),\n    )\n}\n",
            ),
            // An argument-free `.parse()` is `str::parse`, not a parser.
            (
                REPLAY_PLANT,
                "fn plant(s: &str) -> u8 {\n    s.parse().unwrap_or(0)\n}\n",
            ),
            // ADR-032 CK-2 (c): an addressing value into an admitted package.
            (
                EVAL_PLANT,
                "use filament_contract_model::CheckedNodeId;\npub fn plant(c: &CheckedNodeId) {}\n",
            ),
            (
                REPLAY_PLANT,
                "pub fn plant(i: &filament_contract_model::SourceIdentity) {}\n",
            ),
        ];
        for (file, source) in look_alikes {
            assert_eq!(scan_planted(&[(file, source)]), vec![], "{source}");
        }
        let second = "fsl-eval/src/plant_two.rs";
        assert_eq!(
            scan_planted(&[
                (EVAL_PLANT, "pub fn plant(e: &fsl_forms::Expression) {}\n"),
                (
                    second,
                    "use fsl_forms::Expression as Expr;\npub fn plant(e: &Expr) {}\n"
                ),
            ]),
            vec![
                finding(
                    EVAL_PLANT,
                    1,
                    Rule::Signature,
                    "plant",
                    "fsl_forms::Expression"
                ),
                finding(second, 2, Rule::Signature, "plant", "fsl_forms::Expression"),
            ]
        );
    }

    /// TC-745 step 4: the shipped workspace is clean. A stage signature in
    /// a copy of that same tree must still fail, even alongside test helpers.
    #[test]
    #[trace("TC-745", "FR-270-AC-4")]
    fn tc_745_the_workspace_and_an_independent_plant_are_reported() {
        run(&workspace_root()).expect("shipped code has no pre-check dependencies");
        let copy = planted_copy(&[(EVAL_PLANT, "pub fn plant(e: &fsl_forms::Expression) {}\n")]);
        let error = run(copy.path()).expect_err("the planted signature must fail the gate");
        assert_eq!(error.code, Code::CheckedInput);
        assert!(
            error
                .to_string()
                .contains("fsl-eval/src/plant.rs:1: signature"),
            "{error}"
        );
    }

    /// Reintroducing the old decoded_dependency signature must fail CK-3.
    #[test]
    #[trace("TC-745", "FR-270-AC-1")]
    fn tc_745_decoded_dependency_is_a_separate_signature_control() {
        let copy = planted_copy(&[]);
        fs::write(
            copy.path().join("fsl-replay-base/src/request.rs"),
            "pub fn decoded_dependency(\n    _: filament_contract_model::CheckedRefinementInternal,\n) {}\n",
        )
        .expect("write planted decoded dependency boundary");

        let findings = scan(copy.path()).expect("planted source scan runs");
        assert!(findings.iter().any(|finding| {
            finding.file == "fsl-replay-base/src/request.rs"
                && finding.function == "decoded_dependency"
                && finding.rule == Rule::Signature
                && finding.named == "filament_contract_model::CheckedRefinementInternal"
        }));
    }
}

#[cfg(test)]
mod deep_tests {
    use super::*;
    use ix_trace_rs::trace;

    const DEEP: usize = 100_000;

    /// FR-356-AC-10: 100,000 `type` aliases each naming the next are
    /// followed on a 512 KiB stack, to the contract-model representation
    /// at the end and to every value path through them, deepest first.
    #[trace("TC-3246", "FR-356-AC-10")]
    #[test]
    fn a_100000_alias_chain_resolves_on_a_small_stack() {
        let (representations, value_paths) = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut targets: Vec<syn::Type> = (1..DEEP)
                    .map(|next| syn::parse_str(&format!("A{next}")).expect("an alias path"))
                    .collect();
                targets.push(syn::parse_quote!(filament_contract_model::Value));
                let pre_check = PreCheck::default();
                let resolver = Resolver {
                    pre_check: &pre_check,
                    uses: vec![UseTable::default()],
                    aliases: targets
                        .iter()
                        .enumerate()
                        .map(|(index, ty)| (format!("A{index}"), vec![(0, ty)]))
                        .collect(),
                    reexports: Reexports::new(),
                };
                let root: syn::Path = syn::parse_quote!(A0);
                let representations = resolver.representations(0, &root, &mut BTreeSet::new());
                let value_paths = resolver.value_paths(
                    0,
                    &["A0".to_owned(), "member".to_owned()],
                    &mut BTreeSet::new(),
                );
                let ends = (
                    value_paths.len(),
                    value_paths.first().cloned(),
                    value_paths.last().cloned(),
                );
                (representations, ends)
            })
            .expect("spawn the small-stack thread")
            .join()
            .expect("the small-stack thread finishes");
        assert_eq!(
            representations,
            BTreeSet::from(["filament_contract_model::Value".to_owned()])
        );
        let path = |segments: &[&str]| segments.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>();
        assert_eq!(
            value_paths,
            (
                DEEP + 1,
                Some(path(&["filament_contract_model", "Value", "member"])),
                Some(path(&["A0", "member"])),
            )
        );
    }
}
