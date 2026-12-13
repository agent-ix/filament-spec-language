// SPDX-License-Identifier: AGPL-3.0-or-later
//! Per-crate ratchet for source-discarding `map_err(|_| ...)` closures.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use serde::Deserialize;
use syn::visit::Visit;
use syn::{Attribute, Expr, ItemFn, ItemMod, Meta, Pat};

use crate::workspace;

const BASELINE: &str = include_str!("discarded-error-ratchet.toml");

#[derive(Deserialize)]
struct Policy {
    crates: BTreeMap<String, usize>,
    #[serde(default)]
    families: BTreeMap<String, Family>,
}

#[derive(Deserialize)]
struct Family {
    crates: Vec<String>,
    limit: usize,
}

#[derive(Default)]
struct Counter {
    discarded: usize,
}

impl<'ast> Visit<'ast> for Counter {
    fn visit_item_mod(&mut self, item: &'ast ItemMod) {
        if cfg_test(&item.attrs) {
            return;
        }
        syn::visit::visit_item_mod(self, item);
    }

    fn visit_item_fn(&mut self, item: &'ast ItemFn) {
        if cfg_test(&item.attrs) {
            return;
        }
        syn::visit::visit_item_fn(self, item);
    }

    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        if cfg_test(&item.attrs) {
            return;
        }
        syn::visit::visit_impl_item_fn(self, item);
    }

    fn visit_trait_item_fn(&mut self, item: &'ast syn::TraitItemFn) {
        if cfg_test(&item.attrs) {
            return;
        }
        syn::visit::visit_trait_item_fn(self, item);
    }

    fn visit_expr_method_call(&mut self, expression: &'ast syn::ExprMethodCall) {
        if expression.method == "map_err"
            && expression.args.first().is_some_and(|argument| {
                let Expr::Closure(closure) = argument else {
                    return false;
                };
                matches!(closure.inputs.first(), Some(Pat::Wild(_)))
            })
        {
            self.discarded = self.discarded.saturating_add(1);
        }
        syn::visit::visit_expr_method_call(self, expression);
    }
}

fn cfg_test(attributes: &[Attribute]) -> bool {
    attributes.iter().any(|attribute| {
        attribute.path().is_ident("cfg")
            && attribute
                .parse_args::<Meta>()
                .is_ok_and(|meta| meta.path().is_ident("test"))
    })
}

fn crate_name(root: &Path) -> String {
    root.to_string_lossy().replace('/', "::")
}

fn collect(workspace_root: &Path) -> Result<BTreeMap<String, usize>, String> {
    let mut counts = BTreeMap::new();
    for root in workspace::crate_roots() {
        let name = crate_name(&root);
        let mut count = 0_usize;
        let files = workspace::source_files(workspace_root, &root.to_string_lossy())
            .map_err(|error| error.to_string())?;
        if files.is_empty() {
            return Err(format!("no source files read under {name}"));
        }
        for file in files {
            let syntax =
                workspace::parse_file(workspace_root, &file).map_err(|error| error.to_string())?;
            let mut counter = Counter::default();
            counter.visit_file(&syntax);
            count = count.saturating_add(counter.discarded);
        }
        counts.insert(name, count);
    }
    Ok(counts)
}

/// Scan production source files and check each crate's discarded-error count.
pub fn run(workspace_root: &Path) -> Result<(String, bool), String> {
    let policy: Policy = toml::from_str(BASELINE)
        .map_err(|error| format!("discarded-error-ratchet baseline: {error}"))?;
    let observed = collect(workspace_root)?;
    let mut report = String::new();
    let mut passed = true;
    for (crate_id, found) in &observed {
        let limit = policy.crates.get(crate_id).copied().unwrap_or(0);
        if *found > limit {
            passed = false;
            let _ = writeln!(report, "FAIL {crate_id}: {found} above ratchet {limit}");
        } else {
            let _ = writeln!(report, "{crate_id}: {found} / {limit}");
        }
    }
    for crate_id in policy.crates.keys() {
        if !workspace::crate_roots()
            .iter()
            .any(|root| crate_id == &crate_name(root))
        {
            passed = false;
            let _ = writeln!(report, "FAIL {crate_id}: baseline has no source root");
        }
    }
    for (family_name, family) in policy.families {
        let Some(total) = family_total(&observed, &family) else {
            for crate_id in &family.crates {
                if !observed.contains_key(crate_id) {
                    passed = false;
                    let _ = writeln!(
                        report,
                        "FAIL {family_name}: member {crate_id} has no measured source root"
                    );
                }
            }
            continue;
        };
        if total > family.limit {
            passed = false;
            let _ = writeln!(
                report,
                "FAIL {family_name}: {total} above aggregate ratchet {}",
                family.limit
            );
        } else {
            let _ = writeln!(
                report,
                "{family_name}: {total} / {} aggregate",
                family.limit
            );
        }
    }
    Ok((report, passed))
}

#[cfg(test)]
mod family_tests {
    use super::{family_total, Family};
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    #[trace("FR-090-AC-28")]
    #[test]
    fn family_measurement_requires_every_member_and_sums_the_full_denominator() {
        let family = Family {
            crates: vec![
                "base".into(),
                "checker".into(),
                "spine".into(),
                "upper".into(),
            ],
            limit: 1_364,
        };
        let observed = BTreeMap::from([
            ("base".into(), 157),
            ("checker".into(), 942),
            ("spine".into(), 78),
            ("upper".into(), 194),
        ]);
        assert_eq!(family_total(&observed, &family), Some(1_371));
        assert_eq!(family.limit, 1_364);
        assert_eq!(family_total(&BTreeMap::new(), &family), None);
    }
}

fn family_total(observed: &BTreeMap<String, usize>, family: &Family) -> Option<usize> {
    family.crates.iter().try_fold(0_usize, |total, crate_id| {
        observed
            .get(crate_id)
            .map(|count| total.saturating_add(*count))
    })
}

#[cfg(test)]
mod tests {
    use super::Counter;
    use ix_trace_rs::trace;
    use syn::visit::Visit;

    #[trace("FR-090-AC-28")]
    #[test]
    fn counts_production_ignored_errors_and_skips_test_modules() {
        let file = syn::parse_file(
            r#"
                fn production() { result.map_err(|_| fault()); }
                #[cfg(test)]
                mod tests {
                    fn regression() { result.map_err(|_| fault()); }
                }
            "#,
        )
        .expect("fixture parses");
        let mut counter = Counter::default();
        counter.visit_file(&file);
        assert_eq!(counter.discarded, 1);
    }
}
