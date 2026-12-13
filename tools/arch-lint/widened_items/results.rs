// SPDX-License-Identifier: AGPL-3.0-or-later
//! Module-qualified type aliases and function results, resolved after every
//! file is visited. A factory can supply a receiver without its caller ever
//! spelling the receiver's type.

use super::{follow, Collector};
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::Visit;

type Path = Vec<String>;

#[derive(Default)]
pub(super) struct Results {
    aliases: BTreeMap<Path, Types>,
    functions: BTreeMap<Path, Types>,
}

#[derive(Default)]
struct Types {
    owned: BTreeSet<Path>,
    borrowed: BTreeSet<Path>,
}

impl Results {
    #[implements("FR-059-AC-25")]
    pub(super) fn extend(&mut self, other: Self) {
        self.aliases.extend(other.aliases);
        self.functions.extend(other.functions);
    }

    /// Resolve aliases through the actual definition module, including
    /// private imports in sibling files. Never follow an alias cycle twice.
    #[implements("FR-059-AC-25")]
    pub(super) fn resolve(
        self,
        imports: &BTreeMap<Path, Path>,
    ) -> (BTreeSet<Path>, BTreeMap<Path, BTreeSet<Path>>) {
        let mut verdicts = BTreeSet::new();
        let mut receivers = BTreeMap::new();
        for (function, types) in self.functions {
            let mut pending = vec![(&types, true)];
            let mut seen = BTreeSet::new();
            let mut owners = BTreeSet::new();
            while let Some((next, owned)) = pending.pop() {
                for (name, value) in next
                    .owned
                    .iter()
                    .map(|p| (p, owned))
                    .chain(next.borrowed.iter().map(|p| (p, false)))
                {
                    let path = follow(imports, name);
                    if !seen.insert((path.clone(), value)) {
                        continue;
                    }
                    if let Some(alias) = self.aliases.get(&path) {
                        pending.push((alias, value));
                    }
                    if value
                        && matches!(
                            path.last().map(String::as_str),
                            Some(
                                "TerminalRecord"
                                    | "TerminalStorage"
                                    | "ModelCheckRecord"
                                    | "ZoneCheckRecord"
                                    | "StateGraphRecord"
                                    | "HyperRecord"
                                    | "StatisticalRecord"
                                    | "StepSimulationSettlement"
                            )
                        )
                    {
                        verdicts.insert(function.clone());
                    }
                    owners.insert(path);
                }
            }
            receivers.insert(function, owners);
        }
        (verdicts, receivers)
    }
}

impl Collector<'_> {
    #[implements("FR-059-AC-25")]
    pub(super) fn record_alias(&mut self, item: &syn::ItemType) {
        let mut path = self.module.clone();
        path.push(item.ident.to_string());
        let types = self.result_types(&item.ty);
        self.scan.results.aliases.insert(path, types);
    }

    #[implements("FR-059-AC-25")]
    pub(super) fn record_result(&mut self, path: Path, output: &syn::ReturnType) {
        if let syn::ReturnType::Type(_, ty) = output {
            let types = self.result_types(ty);
            let result = self.scan.results.functions.entry(path).or_default();
            result.owned.extend(types.owned);
            result.borrowed.extend(types.borrowed);
        }
    }

    #[implements("FR-059-AC-25")]
    fn result_types(&self, ty: &syn::Type) -> Types {
        let mut visitor = TypePaths {
            collector: self,
            borrowed: false,
            types: Types::default(),
        };
        visitor.visit_type(ty);
        visitor.types
    }
}

struct TypePaths<'a, 'b> {
    collector: &'a Collector<'b>,
    borrowed: bool,
    types: Types,
}

impl<'ast> Visit<'ast> for TypePaths<'_, '_> {
    #[implements("FR-059-AC-25")]
    fn visit_type_reference(&mut self, reference: &'ast syn::TypeReference) {
        let previous = std::mem::replace(&mut self.borrowed, true);
        self.visit_type(&reference.elem);
        self.borrowed = previous;
    }

    #[implements("FR-059-AC-25")]
    fn visit_type_path(&mut self, ty: &'ast syn::TypePath) {
        let c = self.collector;
        let mut written: Path = ty
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect();
        if let Some(first) = written.first_mut() {
            if first == "Self" {
                if let Some(owner) = &c.owner {
                    first.clone_from(owner);
                }
            }
            let paths = if self.borrowed {
                &mut self.types.borrowed
            } else {
                &mut self.types.owned
            };
            if matches!(first.as_str(), "crate" | "self" | "super")
                || c.externs.contains_key(first)
                || first == c.krate
            {
                paths.insert(c.absolute(&written));
            } else {
                // A private glob need not appear in the re-export index.
                // Preserve its module as a candidate owner for bare names.
                for glob in &c.bindings.globs {
                    let mut prefix = if glob.first().is_some_and(|name| {
                        matches!(name.as_str(), "crate" | "self" | "super")
                            || c.externs.contains_key(name)
                            || name == c.krate
                    }) {
                        c.absolute(glob)
                    } else {
                        c.module.iter().chain(glob).cloned().collect()
                    };
                    prefix.extend(written.iter().cloned());
                    paths.insert(prefix);
                }
                paths.insert(c.module.iter().cloned().chain(written).collect());
            }
        }
        syn::visit::visit_type_path(self, ty);
    }
}
