// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-12: detect direct and mutual function recursion and owning type
//! cycles in production Rust source, then compare the candidates with an
//! explicitly justified allowlist.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::convert::Infallible;
use std::fs;
use std::ops::ControlFlow;
use std::path::{Component, Path, PathBuf};

use filament_walk::{Children, Walk};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::error::{Code, Error, Result};
use arch_lint::walk::{self, Kind, UseLeafKind};

const ALLOWLIST_PATH: &str = "tools/arch-lint/recursion-scan-allowlist.json";
const SKIPPED_DIRS: &[&str] = &[
    ".git",
    "target",
    ".cargo",
    ".task-cargo",
    "vendor",
    "generated",
    "tests",
    "test",
    "benches",
    "fixtures",
    "testdata",
    "fuzz",
    "fsl-bench",
    "fsl-proptest-policy",
    "fsl-certificate-mutation",
    "fsl-definitional-reference",
    "fsl-hybrid-test-provider",
    "qsl3300-drop-profile",
    "docs",
    "reviews",
];
const OWNING_WRAPPERS: &[&str] = &["Box", "Vec", "Option", "Arc"];

/// A candidate recursion finding, ordered by its stable identity.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Finding {
    /// Candidate category (`direct-function` or `recursive-type`).
    pub kind: String,
    /// Stable fully qualified item path within its production source file.
    pub item_path: String,
    /// Workspace-relative source path.
    pub source: String,
    /// One-based source line.
    pub line: usize,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Allowlist {
    entries: Vec<AllowlistEntry>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct AllowlistEntry {
    kind: String,
    item_path: String,
    source: String,
    reason_code: AllowlistReason,
    evidence: String,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
enum AllowlistReason {
    DepthGuard,
    StructurallyBoundedInput,
    TailOrIterativeEquivalent,
    TestOnly,
}

impl AllowlistEntry {
    #[implements("FR-356-AC-12")]
    fn identity(&self) -> (&str, &str, &str) {
        (&self.kind, &self.item_path, &self.source)
    }
}

/// Scan one Rust source file and return its direct function and recursive
/// owning-type candidates. Parse errors are returned instead of skipped.
#[cfg(test)]
#[implements("FR-356-AC-12")]
pub(crate) fn scan_source(
    source: &str,
    source_path: &str,
    crate_path: &str,
) -> std::result::Result<Vec<Finding>, syn::Error> {
    let mut collector = collect_source(source, source_path, crate_path)?;
    append_recursive_type_findings(
        &collector.types,
        &collector.aliases,
        &mut collector.findings,
    );
    append_mutual_call_findings(&collector.functions, &mut collector.findings);
    collector.findings.sort();
    collector.findings.dedup();
    Ok(collector.findings)
}

#[cfg(test)]
#[implements("FR-356-AC-12")]
fn collect_source(
    source: &str,
    source_path: &str,
    crate_path: &str,
) -> std::result::Result<SourceCollector, syn::Error> {
    let file = syn::parse_file(source)?;
    let mut inherent_methods = InherentMethodCollector {
        module_path: crate_path.split("::").map(str::to_owned).collect(),
        methods: BTreeSet::new(),
    };
    inherent_methods.visit_file(&file);
    collect_source_with_methods(source_path, crate_path, &file, &inherent_methods.methods)
}

#[implements("FR-356-AC-12")]
fn collect_source_with_methods(
    source_path: &str,
    crate_path: &str,
    file: &syn::File,
    inherent_methods: &BTreeSet<String>,
) -> std::result::Result<SourceCollector, syn::Error> {
    let mut module_names = ModuleNames::default();
    syn::visit::Visit::visit_file(&mut module_names, file);
    let mut collector = SourceCollector {
        source_path: source_path.to_owned(),
        module_path: crate_path.split("::").map(str::to_owned).collect(),
        inherent_methods: inherent_methods.clone(),
        impl_context: Vec::new(),
        findings: Vec::new(),
        functions: Vec::new(),
        types: Vec::new(),
        aliases: Vec::new(),
        local_modules: module_names.names,
    };
    collector.visit_file(file);
    Ok(collector)
}

struct InherentMethodCollector {
    module_path: Vec<String>,
    methods: BTreeSet<String>,
}

impl<'ast> Visit<'ast> for InherentMethodCollector {
    #[implements("FR-356-AC-12")]
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        self.module_path.push(node.ident.to_string());
        syn::visit::visit_item_mod(self, node);
        self.module_path.pop();
    }

    #[implements("FR-356-AC-12")]
    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        if node.trait_.is_none() {
            let Some(self_type) = inherent_type_symbol(&node.self_ty, &self.module_path) else {
                return;
            };
            for item in &node.items {
                if let syn::ImplItem::Fn(function) = item {
                    if !has_cfg_test(&function.attrs) {
                        self.methods.insert(inherent_method_key(
                            &self_type,
                            &function.sig.ident.to_string(),
                        ));
                    }
                }
            }
        }
        syn::visit::visit_item_impl(self, node);
    }

    #[implements("FR-356-AC-12")]
    fn visit_item_struct(&mut self, node: &'ast syn::ItemStruct) {
        if !has_cfg_test(&node.attrs) && serde_remote_self(&node.attrs) {
            let self_type = TypeSymbol {
                module_path: self.module_path.clone(),
                name: node.ident.to_string(),
            };
            for method in ["serialize", "deserialize"] {
                self.methods.insert(inherent_method_key(&self_type, method));
            }
        }
        syn::visit::visit_item_struct(self, node);
    }
}

struct TypeCandidate {
    item_path: String,
    leaf: String,
    module_path: Vec<String>,
    source: String,
    line: usize,
    referenced_types: Vec<TypeReference>,
    local_modules: BTreeSet<String>,
}

#[derive(Clone)]
struct TypeReference {
    path: Vec<String>,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct TypeSymbol {
    module_path: Vec<String>,
    name: String,
}

struct TypeAlias {
    name: String,
    module_path: Vec<String>,
    references: Vec<TypeReference>,
    local_modules: BTreeSet<String>,
}

struct SourceCollector {
    source_path: String,
    module_path: Vec<String>,
    inherent_methods: BTreeSet<String>,
    impl_context: Vec<(Option<TypeSymbol>, bool, TraitInputShape)>,
    findings: Vec<Finding>,
    functions: Vec<FunctionCandidate>,
    types: Vec<TypeCandidate>,
    aliases: Vec<TypeAlias>,
    local_modules: BTreeSet<String>,
}

struct FunctionCandidate {
    item_path: String,
    source: String,
    line: usize,
    calls: BTreeSet<String>,
    qualified_calls: BTreeSet<String>,
}

struct CallTargets<'a> {
    module: &'a [String],
    method_scope: Option<&'a [String]>,
    targets: BTreeSet<String>,
    qualified_targets: BTreeSet<String>,
    bare_names: BTreeSet<String>,
}

impl<'ast> Visit<'ast> for CallTargets<'_> {
    #[implements("FR-356-AC-12")]
    fn visit_item_fn(&mut self, _: &'ast syn::ItemFn) {}

    #[implements("FR-356-AC-12")]
    fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
        if let syn::Expr::Path(path) = &*node.func {
            let segments: Vec<String> = path
                .path
                .segments
                .iter()
                .map(|segment| segment.ident.to_string())
                .collect();
            if path.qself.is_none() {
                match segments.as_slice() {
                    [name] => {
                        self.bare_names.insert(name.clone());
                    }
                    [root, rest @ ..] if root == "Self" => {
                        if let Some(scope) = self.method_scope {
                            self.targets.insert(
                                scope
                                    .iter()
                                    .chain(rest)
                                    .cloned()
                                    .collect::<Vec<_>>()
                                    .join("::"),
                            );
                        }
                    }
                    _ => {
                        if let Some(target) = resolve_type_symbol(
                            &segments,
                            self.module,
                            &segments.first().cloned().into_iter().collect(),
                        ) {
                            let resolved = target
                                .module_path
                                .iter()
                                .chain(std::iter::once(&target.name))
                                .cloned()
                                .collect::<Vec<_>>()
                                .join("::");
                            self.qualified_targets.insert(resolved.clone());
                            self.targets.insert(resolved);
                        }
                    }
                }
            }
        }
        syn::visit::visit_expr_call(self, node);
    }

    #[implements("FR-356-AC-12")]
    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        if rooted_at_self(&node.receiver) {
            if let Some(scope) = self.method_scope {
                self.targets.insert(
                    scope
                        .iter()
                        .cloned()
                        .chain(std::iter::once(node.method.to_string()))
                        .collect::<Vec<_>>()
                        .join("::"),
                );
            }
        }
        syn::visit::visit_expr_method_call(self, node);
    }
}

#[implements("FR-356-AC-12")]
fn append_mutual_call_findings(functions: &[FunctionCandidate], findings: &mut Vec<Finding>) {
    let mut by_path: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (index, function) in functions.iter().enumerate() {
        by_path.entry(&function.item_path).or_default().push(index);
    }
    let mut edges = vec![BTreeSet::new(); functions.len()];
    for (index, function) in functions.iter().enumerate() {
        for call in &function.calls {
            // Ambiguous cfg-dependent symbols are outside static resolution.
            if let Some(targets) = by_path.get(call.as_str()) {
                if let [target] = targets.as_slice() {
                    if *target != index {
                        edges[index].insert(*target);
                    } else if function.qualified_calls.contains(call)
                        && !findings.iter().any(|finding| {
                            finding.kind == "direct-function"
                                && finding.item_path == function.item_path
                                && finding.source == function.source
                        })
                    {
                        findings.push(Finding {
                            kind: "direct-function".into(),
                            item_path: function.item_path.clone(),
                            source: function.source.clone(),
                            line: function.line,
                        });
                    }
                }
            }
        }
    }
    for (function, cyclic) in functions.iter().zip(cyclic_vertices(&edges)) {
        if cyclic {
            findings.push(Finding {
                kind: "call-cycle".into(),
                item_path: function.item_path.clone(),
                source: function.source.clone(),
                line: function.line,
            });
        }
    }
}

struct GraphWalk<'a> {
    edges: &'a [BTreeSet<usize>],
    seen: Vec<bool>,
    finished: Vec<usize>,
}

impl Walk for GraphWalk<'_> {
    type Node = usize;
    type Frame = Option<usize>;
    type Stop = Infallible;

    #[implements("FR-356-AC-12")]
    fn enter(
        &mut self,
        node: usize,
        children: &mut Children<'_, usize>,
    ) -> ControlFlow<Infallible, Option<usize>> {
        if self.seen[node] {
            return ControlFlow::Continue(None);
        }
        self.seen[node] = true;
        children.extend(self.edges[node].iter().copied());
        ControlFlow::Continue(Some(node))
    }

    #[implements("FR-356-AC-12")]
    fn exit(&mut self, frame: Option<usize>) -> ControlFlow<Infallible> {
        if let Some(node) = frame {
            self.finished.push(node);
        }
        ControlFlow::Continue(())
    }
}

// Kosaraju's two graph walks make inventory cost linear in the call graph.
#[implements("FR-356-AC-12")]
fn cyclic_vertices(edges: &[BTreeSet<usize>]) -> Vec<bool> {
    let mut forward = GraphWalk {
        edges,
        seen: vec![false; edges.len()],
        finished: Vec::new(),
    };
    for start in 0..edges.len() {
        let ControlFlow::Continue(()) = filament_walk::walk(&mut forward, start);
    }
    let mut reverse_edges = vec![BTreeSet::new(); edges.len()];
    for (from, targets) in edges.iter().enumerate() {
        for target in targets {
            reverse_edges[*target].insert(from);
        }
    }
    let mut reverse = GraphWalk {
        edges: &reverse_edges,
        seen: vec![false; edges.len()],
        finished: Vec::new(),
    };
    let mut cyclic = vec![false; edges.len()];
    for start in forward.finished.into_iter().rev() {
        let ControlFlow::Continue(()) = filament_walk::walk(&mut reverse, start);
        if reverse.finished.len() > 1 {
            for node in &reverse.finished {
                cyclic[*node] = true;
            }
        }
        reverse.finished.clear();
    }
    cyclic
}

#[derive(Clone, Copy, Default)]
enum TraitInputShape {
    #[default]
    Other,
    Reference,
    VectorReference,
}

#[derive(Default)]
struct ModuleNames {
    names: BTreeSet<String>,
}

impl<'ast> Visit<'ast> for ModuleNames {
    #[implements("FR-356-AC-12")]
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        self.names.insert(node.ident.to_string());
        syn::visit::visit_item_mod(self, node);
    }
}

impl SourceCollector {
    #[implements("FR-356-AC-12")]
    fn record_function(&mut self, signature: &syn::Signature, block: &syn::Block, method: bool) {
        let mut module = self.module_path.clone();
        if method {
            if module
                .last()
                .is_some_and(|segment| segment.starts_with("impl["))
            {
                module.pop();
            }
            module.pop();
        }
        let mut calls = CallTargets {
            module: &module,
            method_scope: method.then_some(&self.module_path),
            targets: BTreeSet::new(),
            qualified_targets: BTreeSet::new(),
            bare_names: BTreeSet::new(),
        };
        calls.visit_block(block);
        for name in calls.bare_names {
            let mut bare = DirectCalls {
                target: name.clone(),
                allow_bare: true,
                shadowed: signature
                    .inputs
                    .iter()
                    .filter_map(|input| match input {
                        syn::FnArg::Typed(argument) => Some(&*argument.pat),
                        _ => None,
                    })
                    .filter(|pattern| pattern_binds_name(pattern, &name))
                    .count(),
                ignore_self_type_call: true,
                trait_input_shape: TraitInputShape::Other,
                target_path: Vec::new(),
                found: false,
            };
            bare.visit_block(block);
            if bare.found {
                calls.targets.insert(
                    module
                        .iter()
                        .cloned()
                        .chain(std::iter::once(name))
                        .collect::<Vec<_>>()
                        .join("::"),
                );
            }
        }
        self.functions.push(FunctionCandidate {
            item_path: self.item_path(&signature.ident.to_string()),
            source: self.source_path.clone(),
            line: line_of(signature),
            calls: calls.targets,
            qualified_calls: calls.qualified_targets,
        });
    }

    #[implements("FR-356-AC-12")]
    fn item_path(&self, item: &str) -> String {
        format!("{}::{item}", self.module_path.join("::"))
    }

    #[implements("FR-356-AC-12")]
    fn push_function_finding(&mut self, item_path: String, line: usize) {
        self.findings.push(Finding {
            kind: "direct-function".to_owned(),
            item_path,
            source: self.source_path.clone(),
            line,
        });
    }

    #[implements("FR-356-AC-12")]
    fn push_type_candidate(&mut self, ident: &syn::Ident, fields: Vec<&syn::Type>, line: usize) {
        let mut referenced_types = Vec::new();
        for field in fields {
            collect_owned_type_references(field, &mut referenced_types);
        }
        let leaf = ident.to_string();
        self.types.push(TypeCandidate {
            item_path: self.item_path(&leaf),
            leaf,
            module_path: self.module_path.clone(),
            source: self.source_path.clone(),
            line,
            referenced_types,
            local_modules: self.local_modules.clone(),
        });
    }

    #[implements("FR-356-AC-12")]
    fn push_alias(&mut self, name: String, ty: &syn::Type) {
        let mut references = Vec::new();
        collect_owned_type_references(ty, &mut references);
        self.aliases.push(TypeAlias {
            name,
            module_path: self.module_path.clone(),
            references,
            local_modules: self.local_modules.clone(),
        });
    }

    #[implements("FR-356-AC-12")]
    fn push_use_alias(&mut self, alias: String, target: Vec<String>) {
        self.aliases.push(TypeAlias {
            name: alias,
            module_path: self.module_path.clone(),
            references: vec![TypeReference { path: target }],
            local_modules: self.local_modules.clone(),
        });
    }
}

#[implements("FR-356-AC-12")]
fn append_recursive_type_findings(
    types: &[TypeCandidate],
    aliases: &[TypeAlias],
    findings: &mut Vec<Finding>,
) {
    let mut by_symbol = BTreeMap::new();
    for (index, candidate) in types.iter().enumerate() {
        by_symbol.insert(
            TypeSymbol {
                module_path: candidate.module_path.clone(),
                name: candidate.leaf.clone(),
            },
            index,
        );
    }

    let mut edges = vec![BTreeSet::new(); types.len()];
    for (index, candidate) in types.iter().enumerate() {
        for referenced in &candidate.referenced_types {
            let mut resolved = BTreeSet::new();
            expand_type_reference(
                referenced,
                candidate,
                aliases,
                &BTreeSet::new(),
                &mut resolved,
            );
            for symbol in resolved {
                if let Some(target) = by_symbol.get(&symbol) {
                    edges[index].insert(*target);
                }
            }
        }
    }

    for (start, candidate) in types.iter().enumerate() {
        if has_cycle_from(start, &edges) {
            findings.push(Finding {
                kind: "recursive-type".to_owned(),
                item_path: candidate.item_path.clone(),
                source: candidate.source.clone(),
                line: candidate.line,
            });
        }
    }
}

#[implements("FR-356-AC-12")]
fn has_cycle_from(start: usize, edges: &[BTreeSet<usize>]) -> bool {
    let mut pending: Vec<usize> = edges[start].iter().copied().collect();
    let mut visited = HashSet::new();
    while let Some(current) = pending.pop() {
        if current == start {
            return true;
        }
        if visited.insert(current) {
            pending.extend(edges[current].iter().copied());
        }
    }
    false
}

#[implements("FR-356-AC-12")]
fn collect_owned_type_references(ty: &syn::Type, out: &mut Vec<TypeReference>) {
    let mut pending = vec![ty];
    while let Some(current) = pending.pop() {
        match current {
            syn::Type::Path(path) => {
                let Some(last) = path.path.segments.last() else {
                    continue;
                };
                let name = last.ident.to_string();
                if OWNING_WRAPPERS.contains(&name.as_str()) {
                    if let syn::PathArguments::AngleBracketed(arguments) = &last.arguments {
                        pending.extend(arguments.args.iter().filter_map(|argument| {
                            if let syn::GenericArgument::Type(inner) = argument {
                                Some(inner)
                            } else {
                                None
                            }
                        }));
                    }
                } else {
                    out.push(TypeReference {
                        path: path
                            .path
                            .segments
                            .iter()
                            .map(|segment| segment.ident.to_string())
                            .collect(),
                    });
                }
            }
            syn::Type::Tuple(tuple) => pending.extend(tuple.elems.iter()),
            syn::Type::Array(array) => pending.push(&array.elem),
            syn::Type::Slice(slice) => pending.push(&slice.elem),
            syn::Type::Paren(paren) => pending.push(&paren.elem),
            syn::Type::Group(group) => pending.push(&group.elem),
            syn::Type::Reference(_)
            | syn::Type::Ptr(_)
            | syn::Type::TraitObject(_)
            | syn::Type::ImplTrait(_) => {}
            _ => {}
        }
    }
}

#[implements("FR-356-AC-12")]
fn expand_type_reference(
    reference: &TypeReference,
    candidate: &TypeCandidate,
    aliases: &[TypeAlias],
    visited: &BTreeSet<TypeSymbol>,
    out: &mut BTreeSet<TypeSymbol>,
) {
    let mut pending = vec![(
        reference.clone(),
        candidate.module_path.clone(),
        candidate.local_modules.clone(),
        visited.clone(),
    )];
    while let Some((current, context, local_modules, visited)) = pending.pop() {
        let symbol = if current.path == ["Self"] {
            Some(TypeSymbol {
                module_path: candidate.module_path.clone(),
                name: candidate.leaf.clone(),
            })
        } else {
            resolve_type_symbol(&current.path, &context, &local_modules)
        };
        let Some(symbol) = symbol else {
            continue;
        };
        if let Some(alias) = aliases
            .iter()
            .find(|alias| alias.module_path == symbol.module_path && alias.name == symbol.name)
        {
            if !visited.contains(&symbol) {
                let mut nested_visited = visited;
                nested_visited.insert(symbol);
                pending.extend(alias.references.iter().cloned().map(|target| {
                    (
                        target,
                        alias.module_path.clone(),
                        alias.local_modules.clone(),
                        nested_visited.clone(),
                    )
                }));
            }
        } else {
            out.insert(symbol);
        }
    }
}

#[implements("FR-356-AC-12")]
fn resolve_type_symbol(
    path: &[String],
    context: &[String],
    local_modules: &BTreeSet<String>,
) -> Option<TypeSymbol> {
    let (module_path, name) = match path {
        [] => return None,
        [name] => (context.to_vec(), name.clone()),
        [root, rest @ ..] if root == "crate" => {
            let mut module = context.first().cloned().into_iter().collect::<Vec<_>>();
            module.extend(rest[..rest.len().saturating_sub(1)].iter().cloned());
            let name = rest.last()?;
            (module, name.clone())
        }
        [root, rest @ ..] if root == "self" => {
            let mut module = context.to_vec();
            module.extend(rest[..rest.len().saturating_sub(1)].iter().cloned());
            let name = rest.last()?;
            (module, name.clone())
        }
        [root, ..] if root == "super" => {
            let parent_count = path
                .iter()
                .take_while(|segment| segment.as_str() == "super")
                .count();
            let mut module = context.to_vec();
            if parent_count >= module.len() {
                return None;
            }
            module.truncate(module.len() - parent_count);
            let remaining = &path[parent_count..];
            let name = remaining.last()?;
            module.extend(
                remaining[..remaining.len().saturating_sub(1)]
                    .iter()
                    .cloned(),
            );
            (module, name.clone())
        }
        [root, rest @ ..] if context.first() == Some(root) => {
            let name = rest.last()?;
            let mut module = vec![root.clone()];
            module.extend(rest[..rest.len().saturating_sub(1)].iter().cloned());
            (module, name.clone())
        }
        [root, rest @ ..] if local_modules.contains(root) => {
            let mut module = context.to_vec();
            module.extend(path[..path.len().saturating_sub(1)].iter().cloned());
            let name = rest.last()?;
            (module, name.clone())
        }
        // Qualified paths not rooted in this crate/module are external. Do not
        // collapse their final segment into a same-named local type.
        _ => return None,
    };
    Some(TypeSymbol { module_path, name })
}

impl<'ast> Visit<'ast> for SourceCollector {
    #[implements("FR-356-AC-12")]
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        self.module_path.push(node.ident.to_string());
        syn::visit::visit_item_mod(self, node);
        self.module_path.pop();
    }

    #[implements("FR-356-AC-12")]
    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        self.record_function(&node.sig, &node.block, false);
        let item = node.sig.ident.to_string();
        let item_path = self.item_path(&item);
        let mut calls = DirectCalls {
            target: item.clone(),
            allow_bare: true,
            shadowed: node
                .sig
                .inputs
                .iter()
                .filter_map(|argument| match argument {
                    syn::FnArg::Typed(argument) => Some(&*argument.pat),
                    syn::FnArg::Receiver(_) => None,
                })
                .filter(|pattern| pattern_binds_name(pattern, &item))
                .count(),
            ignore_self_type_call: false,
            trait_input_shape: TraitInputShape::Other,
            target_path: self
                .module_path
                .iter()
                .cloned()
                .chain(std::iter::once(item.clone()))
                .collect(),
            found: false,
        };
        calls.visit_block(&node.block);
        if calls.found {
            self.push_function_finding(item_path, line_of(node));
        }
        self.module_path.push(item);
        syn::visit::visit_item_fn(self, node);
        self.module_path.pop();
    }

    #[implements("FR-356-AC-12")]
    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let self_type = inherent_type_symbol(&node.self_ty, &self.module_path);
        let self_name = quote_type(&node.self_ty);
        let trait_name = node.trait_.as_ref().map(|(_, path, _)| quote_path(path));
        let trait_input_shape = node
            .trait_
            .as_ref()
            .map(|(_, path, _)| trait_input_shape(path))
            .unwrap_or_default();
        self.module_path.push(self_name);
        if let Some(trait_name) = &trait_name {
            self.module_path.push(format!("impl[{trait_name}]"));
        }
        self.impl_context
            .push((self_type, trait_name.is_some(), trait_input_shape));
        syn::visit::visit_item_impl(self, node);
        self.impl_context.pop();
        if trait_name.is_some() {
            self.module_path.pop();
        }
        self.module_path.pop();
    }

    #[implements("FR-356-AC-12")]
    fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        self.module_path.push(node.ident.to_string());
        syn::visit::visit_item_trait(self, node);
        self.module_path.pop();
    }

    #[implements("FR-356-AC-12")]
    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        self.record_function(&node.sig, &node.block, true);
        let item = node.sig.ident.to_string();
        let item_path = self.item_path(&item);
        let (self_type, trait_impl, trait_input_shape) =
            self.impl_context.last().cloned().unwrap_or_default();
        let ignore_self_type_call = trait_impl
            && self_type.as_ref().is_some_and(|self_type| {
                self.inherent_methods
                    .contains(&inherent_method_key(self_type, &item))
            });
        let mut calls = DirectCalls {
            target: item.clone(),
            allow_bare: false,
            shadowed: 0,
            ignore_self_type_call,
            trait_input_shape,
            target_path: self
                .module_path
                .iter()
                .cloned()
                .chain(std::iter::once(item))
                .collect(),
            found: false,
        };
        calls.visit_block(&node.block);
        if calls.found {
            self.push_function_finding(item_path, line_of(node));
        }
        syn::visit::visit_impl_item_fn(self, node);
    }

    #[implements("FR-356-AC-12")]
    fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let Some(block) = &node.default else {
            return;
        };
        self.record_function(&node.sig, block, true);
        let item = node.sig.ident.to_string();
        let item_path = self.item_path(&item);
        let mut calls = DirectCalls {
            target: item.clone(),
            allow_bare: false,
            shadowed: 0,
            ignore_self_type_call: false,
            trait_input_shape: TraitInputShape::Other,
            target_path: self
                .module_path
                .iter()
                .cloned()
                .chain(std::iter::once(item))
                .collect(),
            found: false,
        };
        calls.visit_block(block);
        if calls.found {
            self.push_function_finding(item_path, line_of(node));
        }
        syn::visit::visit_trait_item_fn(self, node);
    }

    #[implements("FR-356-AC-12")]
    fn visit_item_struct(&mut self, node: &'ast syn::ItemStruct) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let fields = match &node.fields {
            syn::Fields::Named(fields) => fields.named.iter().map(|field| &field.ty).collect(),
            syn::Fields::Unnamed(fields) => fields.unnamed.iter().map(|field| &field.ty).collect(),
            syn::Fields::Unit => Vec::new(),
        };
        self.push_type_candidate(&node.ident, fields, line_of(node));
        syn::visit::visit_item_struct(self, node);
    }

    #[implements("FR-356-AC-12")]
    fn visit_item_enum(&mut self, node: &'ast syn::ItemEnum) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let fields = node
            .variants
            .iter()
            .flat_map(|variant| match &variant.fields {
                syn::Fields::Named(fields) => fields
                    .named
                    .iter()
                    .map(|field| &field.ty)
                    .collect::<Vec<_>>(),
                syn::Fields::Unnamed(fields) => {
                    fields.unnamed.iter().map(|field| &field.ty).collect()
                }
                syn::Fields::Unit => Vec::new(),
            })
            .collect();
        self.push_type_candidate(&node.ident, fields, line_of(node));
        syn::visit::visit_item_enum(self, node);
    }

    #[implements("FR-356-AC-12")]
    fn visit_item_type(&mut self, node: &'ast syn::ItemType) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        if node.generics.params.is_empty() {
            self.push_alias(node.ident.to_string(), &node.ty);
        }
        syn::visit::visit_item_type(self, node);
    }

    #[implements("FR-356-AC-12")]
    fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        for leaf in walk::use_leaves(&node.tree) {
            let prefix: Vec<String> = leaf.prefix.iter().map(ToString::to_string).collect();
            match leaf.kind {
                UseLeafKind::Rename(rename) => {
                    let target = rename.ident.to_string();
                    let alias = rename.rename.to_string();
                    let in_crate = prefix.first().is_some_and(|root| {
                        root == "crate"
                            || root == "self"
                            || root == "super"
                            || self.module_path.first() == Some(root)
                            || self.local_modules.contains(root)
                    });
                    if alias != target && in_crate {
                        let mut target_path = prefix.clone();
                        target_path.push(target);
                        self.push_use_alias(alias, target_path);
                    }
                }
                UseLeafKind::Name(_) | UseLeafKind::Glob(_) => {}
            }
        }
        syn::visit::visit_item_use(self, node);
    }
}

struct DirectCalls {
    target: String,
    allow_bare: bool,
    shadowed: usize,
    ignore_self_type_call: bool,
    trait_input_shape: TraitInputShape,
    target_path: Vec<String>,
    found: bool,
}

impl DirectCalls {
    #[implements("FR-356-AC-12")]
    fn forwards_to_other_trait_impl(&self, argument: &syn::Expr) -> bool {
        match self.trait_input_shape {
            TraitInputShape::Other => matches!(argument, syn::Expr::Reference(_)),
            TraitInputShape::Reference => false,
            TraitInputShape::VectorReference => matches!(
                argument,
                syn::Expr::MethodCall(call) if call.method == "as_slice"
            ),
        }
    }
}

impl<'ast> Visit<'ast> for DirectCalls {
    #[implements("FR-356-AC-12")]
    fn visit_item_fn(&mut self, _node: &'ast syn::ItemFn) {}

    #[implements("FR-356-AC-12")]
    fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
        if let syn::Expr::Path(path) = node.func.as_ref() {
            let segments: Vec<_> = path
                .path
                .segments
                .iter()
                .map(|segment| segment.ident.to_string())
                .collect();
            let self_type_call = segments == ["Self", self.target.as_str()];
            let forwards_to_other_trait_impl = self_type_call
                && node
                    .args
                    .first()
                    .is_some_and(|argument| self.forwards_to_other_trait_impl(argument));
            let direct_path = self.allow_bare
                && self.shadowed == 0
                && segments == [self.target.as_str()]
                || !self.ignore_self_type_call && !forwards_to_other_trait_impl && self_type_call
                || segments == self.target_path
                || segments.first().is_some_and(|segment| segment == "crate")
                    && segments.get(1..) == self.target_path.get(1..)
                || segments.first().is_some_and(|segment| segment == "self")
                    && segments.get(1..)
                        == self
                            .target_path
                            .get(self.target_path.len().saturating_sub(1)..);
            if direct_path {
                self.found = true;
            }
        }
        syn::visit::visit_expr_call(self, node);
    }

    #[implements("FR-356-AC-12")]
    fn visit_block(&mut self, node: &'ast syn::Block) {
        let initial_shadowed = self.shadowed;
        if node
            .stmts
            .iter()
            .filter_map(|statement| match statement {
                syn::Stmt::Item(item) => Some(item),
                _ => None,
            })
            .any(|item| item_binds_value_name(item, &self.target))
        {
            self.shadowed += 1;
        }
        for statement in &node.stmts {
            if let syn::Stmt::Local(local) = statement {
                if let Some(initializer) = &local.init {
                    self.visit_expr(&initializer.expr);
                    if let Some((_, diverge)) = &initializer.diverge {
                        self.visit_expr(diverge);
                    }
                }
                if pattern_binds_name(&local.pat, &self.target) {
                    self.shadowed += 1;
                }
            } else {
                self.visit_stmt(statement);
            }
        }
        self.shadowed = initial_shadowed;
    }

    #[implements("FR-356-AC-12")]
    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        let initial_shadowed = self.shadowed;
        self.shadowed += node
            .inputs
            .iter()
            .filter(|pattern| pattern_binds_name(pattern, &self.target))
            .count();
        self.visit_expr(&node.body);
        self.shadowed = initial_shadowed;
    }

    #[implements("FR-356-AC-12")]
    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        self.visit_expr(&node.expr);
        let initial_shadowed = self.shadowed;
        if pattern_binds_name(&node.pat, &self.target) {
            self.shadowed += 1;
        }
        self.visit_block(&node.body);
        self.shadowed = initial_shadowed;
    }

    #[implements("FR-356-AC-12")]
    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        self.visit_expr(&node.cond);
        let initial_shadowed = self.shadowed;
        if let syn::Expr::Let(binding) = node.cond.as_ref() {
            if pattern_binds_name(&binding.pat, &self.target) {
                self.shadowed += 1;
            }
        }
        self.visit_block(&node.then_branch);
        self.shadowed = initial_shadowed;
        if let Some((_, alternative)) = &node.else_branch {
            self.visit_expr(alternative);
        }
    }

    #[implements("FR-356-AC-12")]
    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        self.visit_expr(&node.cond);
        let initial_shadowed = self.shadowed;
        if let syn::Expr::Let(binding) = node.cond.as_ref() {
            if pattern_binds_name(&binding.pat, &self.target) {
                self.shadowed += 1;
            }
        }
        self.visit_block(&node.body);
        self.shadowed = initial_shadowed;
    }

    #[implements("FR-356-AC-12")]
    fn visit_arm(&mut self, node: &'ast syn::Arm) {
        let initial_shadowed = self.shadowed;
        if pattern_binds_name(&node.pat, &self.target) {
            self.shadowed += 1;
        }
        if let Some((_, guard)) = &node.guard {
            self.visit_expr(guard);
        }
        self.visit_expr(&node.body);
        self.shadowed = initial_shadowed;
    }

    #[implements("FR-356-AC-12")]
    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        if node.method == self.target
            && rooted_at_self(&node.receiver)
            && !self.ignore_self_type_call
        {
            self.found = true;
        }
        syn::visit::visit_expr_method_call(self, node);
    }
}

#[implements("FR-356-AC-12")]
fn item_binds_value_name(item: &syn::Item, name: &str) -> bool {
    match item {
        syn::Item::Fn(function) => function.sig.ident == name,
        syn::Item::Const(value) => value.ident == name,
        syn::Item::Static(value) => value.ident == name,
        syn::Item::Use(import) => use_tree_binds_name(&import.tree, name),
        _ => false,
    }
}

#[implements("FR-356-AC-12")]
fn use_tree_binds_name(tree: &syn::UseTree, name: &str) -> bool {
    walk::use_leaves(tree).iter().any(|leaf| match leaf.kind {
        UseLeafKind::Name(binding) => binding.ident == name,
        UseLeafKind::Rename(binding) => binding.rename == name,
        UseLeafKind::Glob(_) => false,
    })
}

#[implements("FR-356-AC-12")]
fn pattern_binds_name(pattern: &syn::Pat, name: &str) -> bool {
    struct BindingFinder<'a> {
        name: &'a str,
        found: bool,
    }
    impl<'ast> Visit<'ast> for BindingFinder<'_> {
        #[implements("FR-356-AC-12")]
        fn visit_pat_ident(&mut self, pattern: &'ast syn::PatIdent) {
            if pattern.ident == self.name {
                self.found = true;
            }
            syn::visit::visit_pat_ident(self, pattern);
        }
    }
    let mut finder = BindingFinder { name, found: false };
    finder.visit_pat(pattern);
    finder.found
}

#[implements("FR-356-AC-12")]
fn rooted_at_self(expression: &syn::Expr) -> bool {
    let mut current = expression;
    loop {
        match current {
            syn::Expr::Path(path) => return path.path.is_ident("self"),
            syn::Expr::Paren(paren) => current = &paren.expr,
            syn::Expr::Group(group) => current = &group.expr,
            _ => return false,
        }
    }
}

#[implements("FR-356-AC-12")]
fn quote_type(ty: &syn::Type) -> String {
    spell_type(SpellingNode::Type(ty))
}

#[implements("FR-356-AC-12")]
fn quote_path(path: &syn::Path) -> String {
    spell_type(SpellingNode::Path(path))
}

enum SpellingNode<'a> {
    Type(&'a syn::Type),
    Path(&'a syn::Path),
    Text(String),
}

struct TypeSpelling<'a>(String, std::marker::PhantomData<&'a syn::Type>);

impl<'a> Walk for TypeSpelling<'a> {
    type Node = SpellingNode<'a>;
    type Frame = ();
    type Stop = Infallible;

    #[implements("FR-356-AC-12")]
    fn enter(
        &mut self,
        node: SpellingNode<'a>,
        children: &mut Children<'_, SpellingNode<'a>>,
    ) -> ControlFlow<Infallible> {
        use SpellingNode::{Path, Text, Type};
        match node {
            Text(text) => self.0.push_str(&text),
            Type(ty) => match ty {
                syn::Type::Path(path) => children.push(Path(&path.path)),
                syn::Type::Reference(reference) => {
                    children.push(Text("&".into()));
                    children.push(Type(&reference.elem));
                }
                syn::Type::Slice(slice) => {
                    children.push(Text("[".into()));
                    children.push(Type(&slice.elem));
                    children.push(Text("]".into()));
                }
                syn::Type::Array(array) => {
                    children.push(Text("[".into()));
                    children.push(Type(&array.elem));
                    children.push(Text("; _]".into()));
                }
                syn::Type::Tuple(tuple) => {
                    children.push(Text("(".into()));
                    for (index, item) in tuple.elems.iter().enumerate() {
                        if index > 0 {
                            children.push(Text(",".into()));
                        }
                        children.push(Type(item));
                    }
                    children.push(Text(")".into()));
                }
                _ => self.0.push_str("<impl>"),
            },
            Path(path) => {
                for (index, segment) in path.segments.iter().enumerate() {
                    if index > 0 {
                        children.push(Text("::".into()));
                    }
                    children.push(Text(segment.ident.to_string()));
                    match &segment.arguments {
                        syn::PathArguments::None => {}
                        syn::PathArguments::AngleBracketed(arguments) => {
                            children.push(Text("<".into()));
                            for (index, argument) in arguments.args.iter().enumerate() {
                                if index > 0 {
                                    children.push(Text(",".into()));
                                }
                                children.push(match argument {
                                    syn::GenericArgument::Type(ty) => Type(ty),
                                    syn::GenericArgument::Lifetime(lifetime) => {
                                        Text(format!("'{}", lifetime.ident))
                                    }
                                    _ => Text("_".into()),
                                });
                            }
                            children.push(Text(">".into()));
                        }
                        syn::PathArguments::Parenthesized(arguments) => {
                            children.push(Text("(".into()));
                            for (index, ty) in arguments.inputs.iter().enumerate() {
                                if index > 0 {
                                    children.push(Text(",".into()));
                                }
                                children.push(Type(ty));
                            }
                            children.push(Text(")".into()));
                        }
                    }
                }
            }
        }
        ControlFlow::Continue(())
    }

    fn exit(&mut self, (): ()) -> ControlFlow<Infallible> {
        ControlFlow::Continue(())
    }
}

#[implements("FR-356-AC-12")]
fn spell_type(node: SpellingNode<'_>) -> String {
    let mut spelling = TypeSpelling(String::new(), std::marker::PhantomData);
    let ControlFlow::Continue(()) = filament_walk::walk(&mut spelling, node);
    spelling.0
}

#[implements("FR-356-AC-12")]
fn trait_input_shape(path: &syn::Path) -> TraitInputShape {
    let Some(syn::PathSegment {
        arguments: syn::PathArguments::AngleBracketed(arguments),
        ..
    }) = path.segments.last()
    else {
        return TraitInputShape::Other;
    };
    let Some(input) = arguments.args.iter().find_map(|argument| match argument {
        syn::GenericArgument::Type(input) => Some(input),
        _ => None,
    }) else {
        return TraitInputShape::Other;
    };
    match input {
        syn::Type::Reference(reference) => {
            if matches!(&*reference.elem, syn::Type::Path(path) if path.path.segments.last().is_some_and(|segment| segment.ident == "Vec"))
            {
                TraitInputShape::VectorReference
            } else {
                TraitInputShape::Reference
            }
        }
        _ => TraitInputShape::Other,
    }
}

#[implements("FR-356-AC-12")]
fn inherent_method_key(self_type: &TypeSymbol, method: &str) -> String {
    format!(
        "{}::{}::{method}",
        self_type.module_path.join("::"),
        self_type.name
    )
}

#[implements("FR-356-AC-12")]
fn inherent_type_symbol(ty: &syn::Type, module_path: &[String]) -> Option<TypeSymbol> {
    let syn::Type::Path(path) = ty else {
        return None;
    };
    if path.qself.is_some() {
        return None;
    }
    let segments: Vec<String> = path
        .path
        .segments
        .iter()
        .map(|segment| segment.ident.to_string())
        .collect();
    resolve_type_symbol(
        &segments,
        module_path,
        &segments.first().cloned().into_iter().collect(),
    )
}

#[implements("FR-356-AC-12")]
fn has_cfg_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attribute| {
        attribute.path().is_ident("cfg")
            && attribute
                .parse_args::<syn::Meta>()
                .is_ok_and(is_test_only_cfg)
    })
}

#[implements("FR-356-AC-12")]
fn serde_remote_self(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attribute| {
        if !attribute.path().is_ident("serde") {
            return false;
        }
        let mut remote_self = false;
        let _ = attribute.parse_nested_meta(|meta| {
            if meta.path.is_ident("remote") {
                let value: syn::LitStr = meta.value()?.parse()?;
                remote_self = value.value() == "Self";
            }
            Ok(())
        });
        remote_self
    })
}

#[implements("FR-356-AC-12")]
fn is_test_only_cfg(meta: syn::Meta) -> bool {
    enum Visit {
        Meta(Box<syn::Meta>),
        All(usize),
        Any(usize),
    }
    let mut pending = vec![Visit::Meta(Box::new(meta))];
    let mut results = Vec::new();
    while let Some(current) = pending.pop() {
        match current {
            Visit::All(count) => {
                let start = results.len().saturating_sub(count);
                let children = results.split_off(start);
                results.push(count > 0 && children.into_iter().any(|result| result));
            }
            Visit::Any(count) => {
                let start = results.len().saturating_sub(count);
                let children = results.split_off(start);
                results.push(count > 0 && children.into_iter().all(|result| result));
            }
            Visit::Meta(current) => match *current {
                syn::Meta::Path(path) => results.push(path.is_ident("test")),
                syn::Meta::NameValue(_) => results.push(false),
                syn::Meta::List(list) => {
                    let operator = list.path.get_ident().map(ToString::to_string);
                    let nested = list.parse_args_with(
                        syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
                    );
                    let Ok(nested) = nested else {
                        results.push(false);
                        continue;
                    };
                    let child_count = nested.len();
                    match operator.as_deref() {
                        Some("all") => pending.push(Visit::All(child_count)),
                        Some("any") => pending.push(Visit::Any(child_count)),
                        _ => {
                            results.push(false);
                            continue;
                        }
                    }
                    pending.extend(
                        nested
                            .into_iter()
                            .rev()
                            .map(|meta| Visit::Meta(Box::new(meta))),
                    );
                }
            },
        }
    }
    results.last().copied().unwrap_or(false)
}

#[implements("FR-356-AC-12")]
fn line_of<T: Spanned>(node: &T) -> usize {
    node.span().start().line
}

#[implements("FR-356-AC-12")]
fn is_skipped_path(path: &Path) -> bool {
    path.components().any(|component| match component {
        Component::Normal(name) => {
            let name = name.to_string_lossy();
            SKIPPED_DIRS.contains(&name.as_ref())
                || name == "tests.rs"
                || name.ends_with("_tests.rs")
        }
        _ => false,
    })
}

#[implements("FR-356-AC-12")]
fn rust_files(workspace_root: &Path) -> Result<Vec<PathBuf>> {
    walk::rs_files(workspace_root, |path, kind| {
        !is_skipped_path(path)
            && match kind {
                Kind::Dir => true,
                Kind::File => path.extension().is_some_and(|extension| extension == "rs"),
                Kind::Symlink => false,
            }
    })
    .map_err(|error| Error::io(&error.path, error.source))
}

#[implements("FR-356-AC-12")]
fn crate_module_path(workspace_root: &Path, file: &Path) -> Result<String> {
    let mut package_root = file.parent().ok_or_else(|| {
        Error::new(
            Code::RecursionScan,
            format!("source file {} has no parent", file.display()),
        )
    })?;
    let manifest = loop {
        let candidate = package_root.join("Cargo.toml");
        if candidate.is_file() {
            let contents =
                fs::read_to_string(&candidate).map_err(|source| Error::io(&candidate, source))?;
            let value: toml::Value = toml::from_str(&contents).map_err(|error| {
                Error::new(
                    Code::RecursionScan,
                    format!("cannot parse {}: {error}", candidate.display()),
                )
            })?;
            if value.get("package").is_some() {
                break candidate;
            }
        }
        if package_root == workspace_root {
            return Err(Error::new(
                Code::RecursionScan,
                format!(
                    "no package Cargo.toml owns production source {}",
                    file.display()
                ),
            ));
        }
        package_root = package_root.parent().ok_or_else(|| {
            Error::new(
                Code::RecursionScan,
                format!("source file {} is outside the workspace", file.display()),
            )
        })?;
    };
    let relative = file.strip_prefix(package_root).map_err(|_| {
        Error::new(
            Code::RecursionScan,
            format!(
                "source path {} is outside package {}",
                file.display(),
                package_root.display()
            ),
        )
    })?;
    let mut components: Vec<_> = relative
        .components()
        .filter_map(|component| match component {
            Component::Normal(component) => Some(component.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect();
    let package: toml::Value = toml::from_str(
        &fs::read_to_string(&manifest).map_err(|source| Error::io(&manifest, source))?,
    )
    .map_err(|error| {
        Error::new(
            Code::RecursionScan,
            format!("cannot parse {}: {error}", manifest.display()),
        )
    })?;
    let crate_name = package
        .get("package")
        .and_then(|package| package.get("name"))
        .and_then(toml::Value::as_str)
        .ok_or_else(|| {
            Error::new(
                Code::RecursionScan,
                format!("{} has no package name", manifest.display()),
            )
        })?
        .replace('-', "_");
    if components
        .first()
        .is_some_and(|component| component == "src")
    {
        components.remove(0);
    }
    let mut modules = vec![crate_name];
    let mut module_path = components;
    if let Some(last) = module_path.last_mut() {
        if last == "lib.rs" || last == "main.rs" || last == "mod.rs" {
            module_path.pop();
        } else if let Some(stem) = Path::new(last).file_stem() {
            *last = stem.to_string_lossy().into_owned();
        }
    }
    modules.extend(
        module_path
            .into_iter()
            .map(|component| component.replace('-', "_")),
    );
    Ok(modules.join("::"))
}

#[implements("FR-356-AC-12")]
fn load_allowlist(path: &Path) -> Result<Allowlist> {
    let text = fs::read_to_string(path).map_err(|source| Error::io(path, source))?;
    serde_json::from_str(&text).map_err(|error| {
        Error::new(
            Code::RecursionScan,
            format!("cannot parse {}: {error}", path.display()),
        )
    })
}

#[implements("FR-356-AC-12")]
fn compare_allowlist(
    findings: &[Finding],
    allowlist: &Allowlist,
) -> std::result::Result<(), String> {
    let mut actual = BTreeMap::new();
    let mut allowed = BTreeSet::new();
    let mut issues = Vec::new();
    for finding in findings {
        let identity = (
            finding.kind.as_str(),
            finding.item_path.as_str(),
            finding.source.as_str(),
        );
        if let Some(previous) = actual.insert(identity, finding) {
            issues.push(format!(
                "duplicate candidate identity {} {} in {} at lines {} and {}",
                finding.kind, finding.item_path, finding.source, previous.line, finding.line
            ));
        }
    }
    for entry in &allowlist.entries {
        let identity = entry.identity();
        if !allowed.insert(identity) {
            issues.push(format!(
                "duplicate allowlist entry {} {} in {}",
                entry.kind, entry.item_path, entry.source
            ));
        }
        if !matches!(
            entry.kind.as_str(),
            "direct-function" | "call-cycle" | "recursive-type"
        ) || entry.item_path.trim().is_empty()
            || entry.source.trim().is_empty()
            || entry.evidence.trim().is_empty()
            || !allowlist_evidence_is_typed(&entry.reason_code, &entry.evidence)
        {
            issues.push(format!(
                "malformed allowlist entry {} {} in {}: kind, item_path, source and reason-specific typed evidence are required",
                entry.kind, entry.item_path, entry.source
            ));
        }
        if !actual.contains_key(&identity) {
            issues.push(format!(
                "stale allowlist entry {} {} in {}",
                entry.kind, entry.item_path, entry.source
            ));
        }
    }
    for (identity, finding) in &actual {
        if !allowed.contains(identity) {
            issues.push(format!(
                "unallowlisted {} {} at {}:{}",
                finding.kind, finding.item_path, finding.source, finding.line
            ));
        }
    }
    if issues.is_empty() {
        Ok(())
    } else {
        issues.sort();
        Err(issues.join("\n"))
    }
}

#[implements("FR-356-AC-12")]
fn allowlist_evidence_is_typed(reason: &AllowlistReason, evidence: &str) -> bool {
    let (prefix, allow_slash) = match reason {
        AllowlistReason::DepthGuard => ("guard:", false),
        AllowlistReason::StructurallyBoundedInput => ("bound:", true),
        AllowlistReason::TailOrIterativeEquivalent => ("iterative:", true),
        AllowlistReason::TestOnly => ("test_only:", true),
    };
    let Some(identifier) = evidence.strip_prefix(prefix) else {
        return false;
    };
    !identifier.is_empty()
        && identifier.chars().all(|character| {
            character.is_ascii_alphanumeric()
                || matches!(character, '_' | ':' | '-' | '.')
                || allow_slash && character == '/'
        })
}

/// Scan every production Rust source under the FSL workspace and compare it
/// with the checked-in recursion allowlist.
#[implements("FR-356-AC-12")]
pub(crate) fn run(workspace_root: &Path) -> Result<String> {
    let mut findings = Vec::new();
    let mut types = Vec::new();
    let mut aliases = Vec::new();
    let mut functions = Vec::new();
    let files = rust_files(workspace_root)?;
    let mut inherent_methods = BTreeSet::new();
    for file in &files {
        let relative = file.strip_prefix(workspace_root).map_err(|_| {
            Error::new(
                Code::RecursionScan,
                format!("source path {} is outside the workspace", file.display()),
            )
        })?;
        let source_path = relative.to_string_lossy().replace('\\', "/");
        let text = fs::read_to_string(file).map_err(|source| Error::io(file, source))?;
        let module_path = crate_module_path(workspace_root, file)?;
        let parsed = syn::parse_file(&text).map_err(|error| {
            Error::new(
                Code::RecursionScan,
                format!("cannot parse {source_path}: {error}"),
            )
        })?;
        let mut collector = InherentMethodCollector {
            module_path: module_path.split("::").map(str::to_owned).collect(),
            methods: BTreeSet::new(),
        };
        collector.visit_file(&parsed);
        inherent_methods.extend(collector.methods);
    }
    for file in files {
        let relative = file.strip_prefix(workspace_root).map_err(|_| {
            Error::new(
                Code::RecursionScan,
                format!("source path {} is outside the workspace", file.display()),
            )
        })?;
        let source_path = relative.to_string_lossy().replace('\\', "/");
        let text = fs::read_to_string(&file).map_err(|source| Error::io(&file, source))?;
        let module_path = crate_module_path(workspace_root, &file)?;
        let syntax = syn::parse_file(&text).map_err(|error| {
            Error::new(
                Code::RecursionScan,
                format!("cannot parse {source_path}: {error}"),
            )
        })?;
        let parsed =
            collect_source_with_methods(&source_path, &module_path, &syntax, &inherent_methods)
                .map_err(|error| {
                    Error::new(
                        Code::RecursionScan,
                        format!("cannot parse {source_path}: {error}"),
                    )
                })?;
        findings.extend(parsed.findings);
        types.extend(parsed.types);
        aliases.extend(parsed.aliases);
        functions.extend(parsed.functions);
    }
    append_recursive_type_findings(&types, &aliases, &mut findings);
    append_mutual_call_findings(&functions, &mut findings);
    findings.sort();
    let allowlist_path = workspace_root.join(ALLOWLIST_PATH);
    let allowlist = load_allowlist(&allowlist_path)?;
    let direct_function_count = findings
        .iter()
        .filter(|finding| finding.kind == "direct-function")
        .count();
    let recursive_type_count = findings
        .iter()
        .filter(|finding| finding.kind == "recursive-type")
        .count();
    compare_allowlist(&findings, &allowlist).map_err(|error| {
        Error::new(Code::RecursionScan, format!(
            "candidate counts: direct-function={direct_function_count}, recursive-type={recursive_type_count}\n{error}"
        ))
    })?;
    let mut output = String::new();
    for finding in &findings {
        use std::fmt::Write as _;
        let _ = writeln!(
            output,
            "{} {} {}:{}",
            finding.kind, finding.item_path, finding.source, finding.line
        );
    }
    Ok(output)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::path::Path;

    use super::{
        append_recursive_type_findings, collect_source, compare_allowlist, is_skipped_path,
        scan_source, Allowlist, AllowlistEntry, AllowlistReason, Finding,
    };
    use ix_trace_rs::trace;

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn qualified_direct_recursion_is_not_discarded_as_a_self_edge() {
        for source in [
            "mod nested { pub fn recur() { super::nested::recur(); } }",
            "mod nested { pub fn recur() { crate::nested::recur(); } }",
            "mod nested { pub fn recur() { self::recur(); } }",
            "fn recur() { nested::step(); } mod nested { fn step() { super::recur(); } }",
        ] {
            let findings = scan_source(source, "src/lib.rs", "fixture").unwrap();
            assert!(
                !findings.is_empty(),
                "qualified recursion escaped: {source}"
            );
            let error = compare_allowlist(
                &findings,
                &Allowlist {
                    entries: Vec::new(),
                },
            )
            .unwrap_err();
            assert!(error.contains("unallowlisted"), "{error}");
            if !source.starts_with("fn recur") {
                assert_eq!(findings.len(), 1);
                assert_eq!(findings[0].kind, "direct-function");
                assert_eq!(findings[0].item_path, "fixture::nested::recur");
            }
        }
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn owning_self_paths_resolve_to_the_enclosing_struct_and_enum() {
        let findings = scan_source(
            r#"
            mod nested {
                struct Node { next: Option<Box<Self>> }
                enum Tree { Leaf, Children(Vec<Arc<Self>>) }
                struct Borrowed<'a> { next: Option<&'a Self> }
            }
        "#,
            "src/lib.rs",
            "fixture",
        )
        .unwrap();
        assert_eq!(
            findings
                .iter()
                .map(|finding| (finding.kind.as_str(), finding.item_path.as_str()))
                .collect::<Vec<_>>(),
            [
                ("recursive-type", "fixture::nested::Node"),
                ("recursive-type", "fixture::nested::Tree")
            ]
        );
        assert!(compare_allowlist(
            &findings,
            &Allowlist {
                entries: Vec::new()
            }
        )
        .unwrap_err()
        .contains("unallowlisted recursive-type fixture::nested::Node"));
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn inherent_methods_suppress_only_the_same_module_qualified_type() {
        let source = r#"
            mod first { pub struct Node; impl Node { pub fn run(&self) {} } }
            mod second {
                pub struct Node;
                pub trait Run { fn run(&self); }
                impl Run for Node { fn run(&self) { self.run(); } }
            }
            mod third {
                pub struct Node;
                pub trait Run { fn run(&self); }
                impl Run for Node { fn run(&self) { self.run(); } }
            }
            impl crate::third::Node { fn run(&self) {} }
        "#;
        let findings = scan_source(source, "src/lib.rs", "fixture").unwrap();
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert_eq!(findings[0].kind, "direct-function");
        assert_eq!(
            findings[0].item_path,
            "fixture::second::Node::impl[Run]::run"
        );
        assert!(compare_allowlist(
            &findings,
            &Allowlist {
                entries: Vec::new()
            }
        )
        .unwrap_err()
        .contains("unallowlisted direct-function fixture::second::Node::impl[Run]::run"));
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn type_identity_spelling_keeps_generic_and_container_order() {
        for (input, expected) in [
            (
                "crate::Outer<Option<(u8, u16)>>",
                "crate::Outer<Option<(u8,u16)>>",
            ),
            ("&[Vec<u8>; 32]", "&[Vec<u8>; _]"),
            ("Trait<'a, 32, Vec<u8>>", "Trait<'a,_,Vec<u8>>"),
        ] {
            let ty: syn::Type = syn::parse_str(input).unwrap();
            assert_eq!(super::quote_type(&ty), expected);
        }
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn type_identity_spelling_handles_a_directly_built_deep_tree() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut ty: syn::Type = syn::parse_str("u8").unwrap();
                for _ in 0..100_000 {
                    ty = syn::Type::Reference(syn::TypeReference {
                        and_token: Default::default(),
                        lifetime: None,
                        mutability: None,
                        elem: Box::new(ty),
                    });
                }
                let spelling = super::quote_type(&ty);
                // syn's generated Drop is outside this walk's contract.
                std::mem::forget(ty);
                assert_eq!(spelling.len(), 100_002);
                assert!(spelling[..100_000].bytes().all(|byte| byte == b'&'));
                assert!(spelling.ends_with("u8"));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn workspace_gate_rejects_unknown_stale_and_malformed_inputs() {
        let directory = tempfile::tempdir().unwrap();
        let root = directory.path();
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::create_dir_all(root.join("tools/arch-lint")).unwrap();
        std::fs::write(
            root.join("Cargo.toml"),
            "[package]\nname = 'fixture'\nversion = '0.0.0'\n",
        )
        .unwrap();
        let source = root.join("src/lib.rs");
        let allowlist = root.join(super::ALLOWLIST_PATH);
        std::fs::write(&source, "fn first() { second(); } fn second() { first(); }").unwrap();
        std::fs::write(&allowlist, r#"{"entries":[]}"#).unwrap();
        let error = super::run(root).unwrap_err().to_string();
        assert!(
            error.contains("unallowlisted call-cycle fixture::first at src/lib.rs:1"),
            "{error}"
        );
        assert!(
            error.contains("unallowlisted call-cycle fixture::second at src/lib.rs:1"),
            "{error}"
        );
        let allowed = Allowlist {
            entries: ["first", "second"]
                .into_iter()
                .map(|name| AllowlistEntry {
                    kind: "call-cycle".into(),
                    item_path: format!("fixture::{name}"),
                    source: "src/lib.rs".into(),
                    reason_code: AllowlistReason::DepthGuard,
                    evidence: "guard:MAX_DEPTH".into(),
                })
                .collect(),
        };
        std::fs::write(&allowlist, serde_json::to_string(&allowed).unwrap()).unwrap();
        let first = super::run(root).unwrap();
        assert_eq!(first, super::run(root).unwrap());
        assert_eq!(first.lines().count(), 2);
        std::fs::write(&source, "fn first() {} fn second() {}").unwrap();
        assert!(super::run(root)
            .unwrap_err()
            .to_string()
            .contains("stale allowlist entry call-cycle fixture::first"));
        std::fs::write(&source, "fn broken( {").unwrap();
        assert!(super::run(root)
            .unwrap_err()
            .to_string()
            .contains("cannot parse src/lib.rs"));
        std::fs::write(&source, "fn first() {} fn second() {}").unwrap();
        std::fs::write(&allowlist, "not json").unwrap();
        assert!(super::run(root)
            .unwrap_err()
            .to_string()
            .contains("recursion-scan-allowlist.json"));
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn mutual_calls_report_only_cycle_members_and_respect_shadowing() {
        let source = r#"
            fn first() { second(); }
            fn second() { first(); }
            fn caller() { first(); }
            fn shadowed(second: fn()) { second(); }
            struct Machine;
            impl Machine {
                fn a(&self) { self.b(); }
                fn b(&self) { Self::a(self); }
            }
        "#;
        let findings = scan_source(source, "src/lib.rs", "fixture").unwrap();
        let paths: Vec<_> = findings
            .iter()
            .filter(|finding| finding.kind == "call-cycle")
            .map(|finding| finding.item_path.as_str())
            .collect();
        assert_eq!(
            paths,
            [
                "fixture::Machine::a",
                "fixture::Machine::b",
                "fixture::first",
                "fixture::second"
            ]
        );
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn mutual_calls_cross_file_boundaries_through_qualified_paths() {
        let mut first = collect_source(
            "fn first() { crate::second::last(); }",
            "src/first.rs",
            "fixture::first",
        )
        .unwrap();
        let second = collect_source(
            "fn last() { super::first::first(); }",
            "src/second.rs",
            "fixture::second",
        )
        .unwrap();
        first.functions.extend(second.functions);
        let mut findings = Vec::new();
        super::append_mutual_call_findings(&first.functions, &mut findings);
        assert_eq!(
            findings
                .iter()
                .map(|finding| finding.item_path.as_str())
                .collect::<Vec<_>>(),
            ["fixture::first::first", "fixture::second::last"]
        );
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn cycle_classification_walks_a_deep_call_graph_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let count = 100_000;
                let mut edges: Vec<BTreeSet<usize>> = (0..count)
                    .map(|index| std::iter::once((index + 1) % count).collect())
                    .collect();
                assert!(super::cyclic_vertices(&edges)
                    .into_iter()
                    .all(|cyclic| cyclic));
                edges[count - 1].clear();
                assert!(super::cyclic_vertices(&edges)
                    .into_iter()
                    .all(|cyclic| !cyclic));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn detects_direct_recursive_function_forms() {
        let source = r#"
            fn bare(n: usize) { if n > 0 { bare(n - 1); } }
            fn shadowed() {}
            fn local_closure() { let local_closure = || {}; local_closure(); }
            fn shadowed_parameter(shadowed_parameter: fn()) { shadowed_parameter(); }
            fn closure_shadowed() { let cb = |closure_shadowed: fn()| closure_shadowed(); cb(|| {}); }
            fn for_loop_shadowed() { for for_loop_shadowed in [|| {}] { for_loop_shadowed(); } }
            fn match_shadowed() { match Some(|| {}) { Some(match_shadowed) => match_shadowed(), _ => {} } }
            fn if_let_shadowed() { if let Some(if_let_shadowed) = Some(|| {}) { if_let_shadowed(); } }
            fn while_let_shadowed() { while let Some(while_let_shadowed) = None::<fn()> { while_let_shadowed(); } }
            fn nested_item_shadowed() { fn nested_item_shadowed() {} nested_item_shadowed(); }
            fn local_use_shadowed() { use crate::other::imported as local_use_shadowed; local_use_shadowed(); }
            mod other { pub(crate) fn imported() {} }
            #[cfg(not(test))]
            fn not_test_only() { not_test_only(); }
            #[cfg(any(test, feature = "optional"))]
            fn available_outside_tests() { available_outside_tests(); }
            #[cfg(test)]
            mod test_only {
                fn hidden() { hidden(); }
                struct Hidden { next: Option<Box<Hidden>> }
            }
            struct Walker;
            impl Walker {
                fn shadowed(&self) { shadowed(); }
                fn by_self(&self, n: usize) { if n > 0 { self.by_self(n - 1); } }
                fn by_self_type(n: usize) { if n > 0 { Self::by_self_type(n - 1); } }
            }
            trait RecursiveDefault {
                fn default_walk(&self, n: usize) {
                    if n > 0 { self.default_walk(n - 1); }
                }
            }
        "#;
        let findings = scan_source(source, "src/lib.rs", "fixture").expect("source parses");
        let paths: Vec<_> = findings
            .iter()
            .map(|finding| finding.item_path.as_str())
            .collect();
        assert!(paths.contains(&"fixture::bare"));
        assert!(paths.contains(&"fixture::not_test_only"));
        assert!(paths.contains(&"fixture::available_outside_tests"));
        assert!(!paths.contains(&"fixture::local_closure"));
        assert!(!paths.contains(&"fixture::shadowed_parameter"));
        assert!(!paths.contains(&"fixture::closure_shadowed"));
        assert!(!paths.contains(&"fixture::for_loop_shadowed"));
        assert!(!paths.contains(&"fixture::match_shadowed"));
        assert!(!paths.contains(&"fixture::if_let_shadowed"));
        assert!(!paths.contains(&"fixture::while_let_shadowed"));
        assert!(!paths.contains(&"fixture::nested_item_shadowed"));
        assert!(!paths.contains(&"fixture::local_use_shadowed"));
        assert!(paths.contains(&"fixture::Walker::by_self"));
        assert!(paths.contains(&"fixture::Walker::by_self_type"));
        assert!(paths.contains(&"fixture::RecursiveDefault::default_walk"));
        assert!(!paths.contains(&"fixture::Walker::shadowed"));
        assert!(!paths
            .iter()
            .any(|path| path.starts_with("fixture::test_only::")));
        assert!(!paths.contains(&"fixture::test_only::Hidden"));
        let second = scan_source(source, "src/lib.rs", "fixture").expect("source parses");
        assert_eq!(findings, second, "unchanged scans have stable ordering");
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn trait_self_call_resolves_to_an_inherent_method_when_present() {
        let source = r#"
            struct Getter;
            impl Getter {
                fn value(&self) -> usize { 1 }
            }
            trait Value {
                fn value(&self) -> usize;
            }
            impl Value for Getter {
                fn value(&self) -> usize { Self::value(self) }
            }
            struct FieldGetter { inner: Getter }
            impl FieldGetter {
                fn value(&self) -> usize { self.inner.value() }
            }
        "#;
        let findings = scan_source(source, "src/lib.rs", "fixture").expect("source parses");
        assert!(!findings.iter().any(|finding| {
            finding.kind == "direct-function" && finding.item_path.contains("::value")
        }));

        let inherent = BTreeSet::from(["fixture::Getter::value".to_owned()]);
        let parsed = syn::parse_file(source).expect("fixture parses");
        let cross_file =
            super::collect_source_with_methods("src/trait_impl.rs", "fixture", &parsed, &inherent)
                .expect("cross-file inherent method set is accepted");
        assert!(!cross_file
            .findings
            .iter()
            .any(|finding| finding.item_path.contains("::Value::value")));
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn trait_forwarders_to_distinct_input_impls_are_not_recursion() {
        let source = r#"
            struct Destination;
            impl From<&[u8]> for Destination {
                fn from(_: &[u8]) -> Self { Self }
            }
            impl From<&Vec<u8>> for Destination {
                fn from(values: &Vec<u8>) -> Self { Self::from(values.as_slice()) }
            }
            struct Number;
            impl TryFrom<&Number> for Number {
                type Error = ();
                fn try_from(_: &Number) -> Result<Self, Self::Error> { Ok(Number) }
            }
            impl TryFrom<Number> for Number {
                type Error = ();
                fn try_from(value: Number) -> Result<Self, Self::Error> { Self::try_from(&value) }
            }
        "#;
        let findings = scan_source(source, "src/lib.rs", "fixture").expect("source parses");
        assert!(!findings.iter().any(|finding| {
            finding.kind == "direct-function"
                && (finding.item_path.contains("Destination")
                    || finding.item_path.contains("Number"))
        }));
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn serde_remote_trait_shims_are_not_recursive_candidates() {
        let source = r#"
            #[serde(remote = "Self")]
            struct Remote;
            impl Serialize for Remote {
                fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                    Self::serialize(self, serializer)
                }
            }
            impl<'de> Deserialize<'de> for Remote {
                fn deserialize<D>(deserializer: D) -> Result<Self, D::Error> {
                    Self::deserialize(deserializer)
                }
            }
        "#;
        let findings = scan_source(source, "src/lib.rs", "fixture").expect("source parses");
        assert!(!findings.iter().any(|finding| {
            finding.kind == "direct-function" && finding.item_path.contains("Remote")
        }));
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn detects_recursive_owning_type_cycles_even_with_drop_impl() {
        let source = r#"
            use std::sync::Arc;
            struct List { next: Option<Box<List>> }
            enum Tree { Branch(Vec<Arc<Tree>>) }
            struct Drain { next: Option<Box<Drain>> }
            impl Drop for Drain {
                fn drop(&mut self) {
                    let mut current = self.next.take();
                    while let Some(mut node) = current {
                        current = node.next.take();
                    }
                }
            }
            struct RefOnly<'a> { next: Option<&'a RefOnly<'a>> }
            struct Scalar { value: usize }
        "#;
        let findings = scan_source(source, "src/lib.rs", "fixture").expect("source parses");
        let paths: Vec<_> = findings
            .iter()
            .filter(|finding| finding.kind == "recursive-type")
            .map(|finding| finding.item_path.as_str())
            .collect();
        assert!(paths.contains(&"fixture::List"));
        assert!(paths.contains(&"fixture::Tree"));
        assert!(paths.contains(&"fixture::Drain"));
        assert!(!paths.contains(&"fixture::RefOnly"));
        assert!(!paths.contains(&"fixture::Scalar"));
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn detects_recursive_type_cycles_across_source_files() {
        let first = collect_source(
            "use crate::b::Beta as OtherBeta; struct Alpha { next: Option<Box<OtherBeta>> }",
            "src/a.rs",
            "fixture::a",
        )
        .expect("first source parses");
        let second = collect_source(
            "struct Beta { previous: Arc<crate::a::Alpha> }",
            "src/b.rs",
            "fixture::b",
        )
        .expect("second source parses");
        let mut findings = first.findings;
        let types = first
            .types
            .into_iter()
            .chain(second.types)
            .collect::<Vec<_>>();
        let aliases = first
            .aliases
            .into_iter()
            .chain(second.aliases)
            .collect::<Vec<_>>();
        append_recursive_type_findings(&types, &aliases, &mut findings);
        let paths: Vec<_> = findings
            .iter()
            .filter(|finding| finding.kind == "recursive-type")
            .map(|finding| finding.item_path.as_str())
            .collect();
        assert!(paths.contains(&"fixture::a::Alpha"));
        assert!(paths.contains(&"fixture::b::Beta"));
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn detects_cycles_hidden_by_type_and_use_alias_chains() {
        let source = r#"
            pub mod links {
                pub type Target = crate::Node;
                pub type Link = Box<Target>;
                pub struct Relative { next: Option<Box<Relative>> }
            }
            use links::Link as ChildLink;
            struct Node { next: Vec<Option<std::sync::Arc<ChildLink>>> }
            struct SelfQualified { next: Option<Box<self::SelfQualified>> }
        "#;
        let findings = scan_source(source, "src/lib.rs", "fixture").expect("source parses");
        assert!(findings.iter().any(|finding| {
            finding.kind == "recursive-type" && finding.item_path == "fixture::Node"
        }));
        assert!(findings.iter().any(|finding| {
            finding.kind == "recursive-type" && finding.item_path == "fixture::links::Relative"
        }));
        assert!(findings.iter().any(|finding| {
            finding.kind == "recursive-type" && finding.item_path == "fixture::SelfQualified"
        }));
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn resolves_out_of_line_module_aliases_and_repeated_super_segments() {
        let root = collect_source(
            "mod links; use links::Link as Alias; struct Node { next: Option<Box<Alias>> }",
            "src/lib.rs",
            "fixture",
        )
        .expect("root source parses");
        let links = collect_source(
            "pub type Link = crate::Node;",
            "src/links.rs",
            "fixture::links",
        )
        .expect("out-of-line module parses");
        let nested = collect_source(
            "struct Root { next: Option<Box<outer::nested::Branch>> } mod outer { mod nested { struct Branch { next: Option<Box<super::super::Root>> } } }",
            "src/nested.rs",
            "fixture",
        )
        .expect("nested source parses");
        let mut findings = root.findings;
        let types = root
            .types
            .into_iter()
            .chain(links.types)
            .chain(nested.types)
            .collect::<Vec<_>>();
        let aliases = root
            .aliases
            .into_iter()
            .chain(links.aliases)
            .chain(nested.aliases)
            .collect::<Vec<_>>();
        append_recursive_type_findings(&types, &aliases, &mut findings);
        let paths: Vec<_> = findings
            .iter()
            .filter(|finding| finding.kind == "recursive-type")
            .map(|finding| finding.item_path.as_str())
            .collect();
        assert!(paths.contains(&"fixture::Node"));
        assert!(paths.contains(&"fixture::Root"));
        assert!(paths.contains(&"fixture::outer::nested::Branch"));
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn qualified_external_error_types_do_not_match_a_local_recursive_error() {
        let source = r#"
            struct Error { next: Option<Box<Error>> }
            struct ForeignErrors { io: std::io::Error, syntax: syn::Error }
        "#;
        let findings = scan_source(source, "src/lib.rs", "fixture").expect("source parses");
        let recursive_types: Vec<_> = findings
            .iter()
            .filter(|finding| finding.kind == "recursive-type")
            .map(|finding| finding.item_path.as_str())
            .collect();
        assert_eq!(recursive_types, ["fixture::Error"]);
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn external_use_renames_do_not_create_local_type_cycles() {
        let source = r#"
            use external_crate::Other as Renamed;
            struct Node { next: Option<Box<Renamed>> }
        "#;
        let findings = scan_source(source, "src/lib.rs", "fixture").expect("source parses");
        assert!(!findings.iter().any(|finding| {
            finding.kind == "recursive-type" && finding.item_path == "fixture::Node"
        }));
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn unrelated_crates_do_not_form_recursive_type_cycles_by_name_only() {
        let first = collect_source(
            "struct Alpha { next: Box<Beta> }",
            "src/lib.rs",
            "first_crate",
        )
        .expect("first source parses");
        let second = collect_source(
            "struct Beta { previous: Box<Alpha> }",
            "src/lib.rs",
            "second_crate",
        )
        .expect("second source parses");
        let mut findings = first.findings;
        let types = first
            .types
            .into_iter()
            .chain(second.types)
            .collect::<Vec<_>>();
        let aliases = first
            .aliases
            .into_iter()
            .chain(second.aliases)
            .collect::<Vec<_>>();
        append_recursive_type_findings(&types, &aliases, &mut findings);
        assert!(!findings
            .iter()
            .any(|finding| finding.kind == "recursive-type"));
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn allowlist_must_be_exact_unique_and_justified() {
        let finding = Finding {
            kind: "direct-function".to_owned(),
            item_path: "fixture::walk".to_owned(),
            source: "src/lib.rs".to_owned(),
            line: 2,
        };
        let admitted = Allowlist {
            entries: vec![AllowlistEntry {
                kind: finding.kind.clone(),
                item_path: finding.item_path.clone(),
                source: finding.source.clone(),
                reason_code: AllowlistReason::StructurallyBoundedInput,
                evidence: "bound:MAX_NODES".to_owned(),
            }],
        };
        assert!(compare_allowlist(std::slice::from_ref(&finding), &admitted).is_ok());

        let stale = Allowlist {
            entries: vec![AllowlistEntry {
                kind: finding.kind.clone(),
                item_path: "fixture::removed".to_owned(),
                source: finding.source.clone(),
                reason_code: AllowlistReason::DepthGuard,
                evidence: "guard:MAX_DEPTH".to_owned(),
            }],
        };
        let error = compare_allowlist(std::slice::from_ref(&finding), &stale)
            .expect_err("stale and missing findings fail");
        assert!(error.contains("stale allowlist entry"));
        assert!(error.contains("unallowlisted"));

        let duplicate = Allowlist {
            entries: vec![admitted.entries[0].clone(), admitted.entries[0].clone()],
        };
        assert!(
            compare_allowlist(std::slice::from_ref(&finding), &duplicate)
                .expect_err("duplicate entries fail")
                .contains("duplicate allowlist entry")
        );

        let unmotivated = Allowlist {
            entries: vec![AllowlistEntry {
                evidence: "bounded by a finite grammar".to_owned(),
                source: "src/lib.rs".to_owned(),
                ..admitted.entries[0].clone()
            }],
        };
        assert!(
            compare_allowlist(std::slice::from_ref(&finding), &unmotivated)
                .expect_err("untyped prose evidence fails")
                .contains("evidence")
        );
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn allowlist_accepts_only_the_structured_reason_codes() {
        for reason_code in [
            "depth_guard",
            "structurally_bounded_input",
            "tail_or_iterative_equivalent",
            "test_only",
        ] {
            let evidence = match reason_code {
                "depth_guard" => "guard:MAX_DEPTH",
                "structurally_bounded_input" => "bound:MAX_NODES",
                "tail_or_iterative_equivalent" => "iterative:walk_iteratively",
                "test_only" => "test_only:tests/fixture.rs",
                _ => unreachable!(),
            };
            let json = format!(
                r#"{{"entries":[{{"kind":"direct-function","item_path":"fixture::walk","source":"src/lib.rs","reason_code":"{reason_code}","evidence":"{evidence}"}}]}}"#
            );
            assert!(serde_json::from_str::<Allowlist>(&json).is_ok());
        }
        let invalid = r#"{"entries":[{"kind":"direct-function","item_path":"fixture::walk","source":"src/lib.rs","reason_code":"legacy","evidence":"old code"}]}"#;
        assert!(serde_json::from_str::<Allowlist>(invalid).is_err());
        let prose = r#"{"entries":[{"kind":"direct-function","item_path":"fixture::walk","source":"src/lib.rs","reason_code":"depth_guard","evidence":"bounded recursion"}]}"#;
        assert!(serde_json::from_str::<Allowlist>(prose).is_ok());
        let parsed = serde_json::from_str::<Allowlist>(prose).expect("valid JSON schema");
        assert!(compare_allowlist(&[], &parsed)
            .expect_err("prose evidence fails validation")
            .contains("typed evidence"));
        let unknown_field = r#"{"entries":[{"kind":"direct-function","item_path":"fixture::walk","source":"src/lib.rs","reason_code":"depth_guard","evidence":"guard:MAX_DEPTH","justification":"free text"}]}"#;
        assert!(serde_json::from_str::<Allowlist>(unknown_field).is_err());
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn source_path_distinguishes_same_named_findings() {
        let first = scan_source("fn walk() { walk(); }", "src/first.rs", "fixture")
            .expect("first source parses");
        let second = scan_source("fn walk() { walk(); }", "src/second.rs", "fixture")
            .expect("second source parses");
        assert_eq!(first[0].item_path, second[0].item_path);
        assert_ne!(first[0].source, second[0].source);
        let findings = [first[0].clone(), second[0].clone()];
        let allowlist = Allowlist {
            entries: findings
                .iter()
                .cloned()
                .map(|finding| AllowlistEntry {
                    kind: finding.kind,
                    item_path: finding.item_path,
                    source: finding.source,
                    reason_code: AllowlistReason::StructurallyBoundedInput,
                    evidence: "bound:FIXTURE_NODE_COUNT".to_owned(),
                })
                .collect(),
        };
        assert!(compare_allowlist(&findings, &allowlist).is_ok());
        let missing_source = Allowlist {
            entries: vec![allowlist.entries[0].clone()],
        };
        let diagnostic = compare_allowlist(&findings, &missing_source)
            .expect_err("each file has its own allowlist record");
        assert!(diagnostic.contains("src/second.rs"));
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn duplicate_candidate_identity_is_not_silently_collapsed() {
        let candidate = Finding {
            kind: "direct-function".to_owned(),
            item_path: "fixture::walk".to_owned(),
            source: "src/lib.rs".to_owned(),
            line: 2,
        };
        let duplicate = Finding {
            line: 8,
            ..candidate.clone()
        };
        let diagnostic = compare_allowlist(
            &[candidate, duplicate],
            &Allowlist {
                entries: Vec::new(),
            },
        )
        .expect_err("duplicate identities are reported");
        assert!(diagnostic.contains("duplicate candidate identity"));
        assert!(diagnostic.contains("lines 2 and 8"));
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn malformed_rust_is_not_skipped() {
        let error = scan_source("fn broken( {", "src/broken.rs", "fixture")
            .expect_err("malformed Rust fails");
        assert!(!error.to_string().is_empty());
    }

    #[trace("TC-3301", "FR-356-AC-12")]
    #[test]
    fn source_selection_excludes_test_generated_and_vendor_paths() {
        for path in [
            "fsl-package/tests/it.rs",
            "fsl-package/src/tests.rs",
            "fsl-package/src/generated/ast.rs",
            "fuzz/fuzz_targets/deep_parse.rs",
            "fsl-bench/src/package.rs",
            "fsl-proptest-policy/src/value.rs",
            "fsl-certificate-mutation/src/lib.rs",
            "fsl-definitional-reference/src/lib.rs",
            "tools/fsl-hybrid-test-provider/src/main.rs",
            "tools/qsl3300-drop-profile/src/main.rs",
            "tests/fixtures/checked-closure-consumer/src/lib.rs",
            "tests/fixtures/hyper-query-consumer/src/lib.rs",
            "tests/fixtures/facade-contract-consumer/src/lib.rs",
            "tests/fixtures/smt-proof-consumer/src/lib.rs",
            "vendor/shared/src/lib.rs",
        ] {
            assert!(
                is_skipped_path(Path::new(path)),
                "{path} is outside the scan"
            );
        }
        assert!(!is_skipped_path(Path::new("fsl-package/src/checked.rs")));
    }
}
