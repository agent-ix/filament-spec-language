// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051: every split entry reaches the one checker-side rule owner.

use std::collections::{BTreeMap, BTreeSet};

use ix_trace_rs::implements;

use super::index::{line_of, Kind, Resolved};
use super::{scan, Check, Class};

#[implements("FR-1051-AC-20", "FR-1051-AC-22")]
fn reaches(graph: &BTreeMap<String, BTreeSet<String>>, from: &str, owner: &str) -> bool {
    let mut seen = BTreeSet::new();
    let mut pending = vec![from];
    while let Some(at) = pending.pop() {
        if at == owner {
            return true;
        }
        if seen.insert(at) {
            if let Some(next) = graph.get(at) {
                pending.extend(next.iter().map(String::as_str));
            }
        }
    }
    false
}

impl Check<'_> {
    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn rule_site(&self, path: &str) -> String {
        self.index
            .values
            .iter()
            .find(|value| value.item.path == path)
            .and_then(|value| {
                value.signature.as_ref().map(|signature| {
                    format!(
                        "{path} at {}:{}",
                        self.index.file_of(value.item.module),
                        line_of(&signature.ident)
                    )
                })
            })
            .unwrap_or_else(|| format!("{path} (not defined)"))
    }

    /// Enforce function ownership without comparing source spellings or
    /// accepting an import/reference as evidence of an actual call.
    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    pub(super) fn route_rule_results(&self) -> (Vec<String>, Vec<String>) {
        if self.policy.route_rules.is_empty() {
            return (Vec::new(), Vec::new());
        }
        let mut graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for reference in scan::calls(&self.index) {
            let Resolved::Value(target) = reference.target else {
                continue;
            };
            if reference.within.is_empty() {
                continue;
            }
            let caller = format!(
                "{}::{}",
                self.index.modules[reference.module].path, reference.within
            );
            graph
                .entry(caller)
                .or_default()
                .insert(self.index.values[target].item.path.clone());
        }
        let mut findings = Vec::new();
        let mut errors = Vec::new();
        let mut ids = BTreeSet::new();
        for rule in self.policy.route_rules {
            if !ids.insert(rule.id) || rule.source.is_empty() || rule.package.is_empty() {
                errors.push(format!(
                    "route rule {} needs one id and source/package callers",
                    rule.id
                ));
                continue;
            }
            let sites: Vec<String> = rule
                .source
                .iter()
                .map(|path| format!("source {}", self.rule_site(path)))
                .chain(
                    rule.package
                        .iter()
                        .map(|path| format!("package {}", self.rule_site(path))),
                )
                .chain(
                    rule.producer
                        .iter()
                        .map(|path| format!("producer {}", self.rule_site(path))),
                )
                .collect();
            let owners: Vec<usize> = self
                .index
                .values
                .iter()
                .enumerate()
                .filter(|(_, value)| {
                    value.item.path == rule.owner && value.item.kind == Kind::Function
                })
                .map(|(id, _)| id)
                .collect();
            let [owner] = owners.as_slice() else {
                errors.push(format!(
                    "route rule {} owner {} has {} definitions, expected one; routes: {}",
                    rule.id,
                    rule.owner,
                    owners.len(),
                    sites.join("; ")
                ));
                continue;
            };
            let item = &self.index.values[*owner].item;
            let in_base = self
                .named(&Resolved::Value(*owner))
                .is_some_and(|named| self.in_base(&named));
            if self.item_class(item) != Some(Class::Checker) && !in_base {
                errors.push(format!(
                    "route rule {} owner {} is not checker code or trusted base; routes: {}",
                    rule.id,
                    rule.owner,
                    sites.join("; ")
                ));
                continue;
            }
            for caller in rule.source.iter().chain(rule.package).chain(rule.producer) {
                if !self
                    .index
                    .values
                    .iter()
                    .any(|value| value.item.path == *caller && value.item.kind == Kind::Function)
                {
                    errors.push(format!(
                        "route rule {} caller {caller} is not defined; routes: {}",
                        rule.id,
                        sites.join("; ")
                    ));
                } else if !reaches(&graph, caller, rule.owner) {
                    findings.push(format!(
                        "route rule {}: {} does not call the shared owner {}; routes: {}",
                        rule.id,
                        self.rule_site(caller),
                        rule.owner,
                        sites.join("; ")
                    ));
                }
            }
        }
        (findings, errors)
    }
}
