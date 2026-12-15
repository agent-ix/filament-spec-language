// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shrink-only inventory of public items without a caller in another crate.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::ops::ControlFlow;
use std::path::{Path, PathBuf};

use filament_walk::{walk, Children, Walk};
use ix_trace_rs::implements;
use syn::parse::{Parse, ParseStream};
use syn::visit::Visit;
use syn::visit_mut::VisitMut;
use syn::{Attribute, Item, ItemMod, UseTree, Visibility};

const BASELINE: &str = include_str!("public-surface.baseline");
const FROZEN_ORIGIN: &str = include_str!("public-surface.origin");
const SNAPSHOT_HEADER: &str = "# Initial public items with no caller outside their crate.\n# format: section<TAB>package<TAB>kind<TAB>item-path\n# wire row: section<TAB>package<TAB>wire<TAB>enum-path::variant\n# replacement: baseline<TAB>package<TAB>kind<TAB>item-path<TAB>replaces<TAB>origin-package<TAB>origin-kind<TAB>origin-item-path\n";
const CORRECTED_INVENTORY: &str =
    "# QSL-4755: corrected scanner inventory; baseline and origin generated together.\n";
const HISTORICAL_PROVENANCE: &str =
    "# Preserved historical coordinator provenance; these comments add no exemption.\n";
const CORRECTED_UNUSED_LIMIT: usize = 13_480;
const AUTHORIZED_GLOB_ADDITIONS: &[(&str, &str, &str)] = &[
    (
        "fsl-eval",
        "method",
        "temporal::observed::SampleStop::is_empty",
    ),
    (
        "fsl-replay-base",
        "method",
        "request::ObjectEnvironmentRef::identity",
    ),
    (
        "fsl-replay-base",
        "method",
        "target::ReplayTarget::as_function",
    ),
    (
        "fsl-replay-base",
        "method",
        "target::ReplayTarget::as_state_clause",
    ),
    (
        "fsl-replay-base",
        "method",
        "target::ReplayTarget::function_owner",
    ),
    ("fsl-replay-base", "method", "target::ReplayTarget::member"),
    (
        "fsl-replay-certificate-check",
        "method",
        "probability_certificate::document::mdp::ProbabilityProofDocument::document_mut",
    ),
    (
        "fsl-replay-certificate-check",
        "method",
        "request::decoder::ReplayRequest::declared_domains",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::GuardNodes::operation",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::GuardNodes::parts",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::GuardNodes::point_anchor",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::GuardNodes::span",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::InvariantNodes::binders",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::InvariantNodes::bounds",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::InvariantNodes::predicate",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::InvariantNodes::span",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::PartNodes::binders",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::PartNodes::constraints",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::PartNodes::predicate",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::PartNodes::quantifier",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::ResetNodes::operation",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::ResetNodes::point_anchor",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::ResetNodes::span",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::ResetNodes::target",
    ),
    (
        "fsl-semantics-check",
        "field",
        "check::timed_model::ResetNodes::value",
    ),
    (
        "fsl-semantics-model",
        "method",
        "model::object_environment::StepPosition::masked",
    ),
    (
        "fsl-semantics-model",
        "method",
        "model::object_environment::StepPosition::removes",
    ),
];
const TEST_ONLY_REASON: &str = "used only by tests; gate it behind test-support";
const NO_FOREIGN_REASON: &str = "no reference from another crate";

/// Generated baseline contents.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BaselineSnapshot {
    /// The initial frozen inventory and its shrink-only active section.
    pub contents: String,
}

/// Counts from the single corrected inventory used for both metadata files.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RefreezeSummary {
    /// Canonical unused rows before metadata-dependent replacement filtering.
    pub unused: usize,
    /// Rows whose only recognized foreign references are test references.
    pub test_only: usize,
    /// Rows without a recognized foreign reference.
    pub no_foreign: usize,
}

/// Check the FSL workspace against its checked-in public-surface baseline.
#[implements("FR-060-AC-11")]
pub fn check(workspace_root: &Path) -> Result<(String, bool), String> {
    check_with_origin_and_baseline(workspace_root, FROZEN_ORIGIN, BASELINE)
}

fn check_with_origin_and_baseline(
    workspace_root: &Path,
    origin: &str,
    baseline: &str,
) -> Result<(String, bool), String> {
    if baseline.lines().any(|line| {
        !line.trim().is_empty() && !line.starts_with('#') && !line.starts_with("baseline\t")
    }) {
        return Err("public-surface: active baseline may contain baseline rows only".into());
    }
    let combined = format!(
        "{origin}{}",
        baseline
            .lines()
            .map(|line| format!("{line}\n"))
            .collect::<String>()
    );
    check_with_baseline(workspace_root, &combined)
}

/// Check a workspace using a caller-owned baseline.
///
/// The function is independent of FSL's baseline so another repository can
/// reuse the same scanner with its own inventory.
#[implements("FR-060-AC-11")]
pub fn check_with_baseline(
    workspace_root: &Path,
    baseline: &str,
) -> Result<(String, bool), String> {
    with_source_index(workspace_root, || {
        check_with_baseline_indexed(workspace_root, baseline)
    })
}

fn check_with_baseline_indexed(
    workspace_root: &Path,
    baseline: &str,
) -> Result<(String, bool), String> {
    let current = scan_public_surface(workspace_root)?;
    let mut observed = current.unused;
    let baseline = parse_baseline(baseline)?;
    let replay_assignments = replay_split_assignments(workspace_root, "replay-split.toml");
    let replay_base_split_assignments =
        replay_split_assignments(workspace_root, "replay-base-split.toml");
    let replay_base_origin_aliases = replay_base_origin_aliases(workspace_root);
    // A `pub use` that keeps an old path to a moved item is a second spelling
    // of it, not a second item: the item is counted by its replacement row.
    observed.retain(|key, _| {
        baseline.active.contains(key)
            || !current
                .aliases
                .get(key)
                .is_some_and(|target| baseline.replacements.contains_key(target))
    });
    let mut report = format!("public-surface: {} unused public items\n", observed.len());
    let mut passed = true;
    let mut replacements = BTreeSet::new();
    for key in baseline.active.difference(&baseline.origin) {
        match baseline.replacements.get(key) {
            Some(origin) if baseline.origin.contains(origin) => {
                let same_crate = key.package == origin.package;
                let planned_extraction = if origin.package == "fsl-replay" {
                    replay_replacement_is_planned(
                        key,
                        origin,
                        &current.aliases,
                        &replay_assignments,
                        &replay_base_split_assignments,
                        &replay_base_origin_aliases,
                    )
                } else {
                    source_split_replacement_is_planned(workspace_root, key, origin)
                        || engine_homes_replacement_is_planned(workspace_root, key, origin)
                };
                if !same_crate && !planned_extraction {
                    passed = false;
                    let _ = writeln!(
                        report,
                        "{key}: replacement origin row {origin} is not an allowed same-crate or planned extraction replacement"
                    );
                }
                if !same_crate
                    && !same_replacement_item(key, origin)
                    && !engine_homes_replacement_is_planned(workspace_root, key, origin)
                {
                    passed = false;
                    let _ = writeln!(
                        report,
                        "{key}: cross-crate replacement origin row {origin} must preserve kind and item path"
                    );
                }
                if !replacements.insert(origin.clone()) {
                    passed = false;
                    let _ = writeln!(
                        report,
                        "{key}: origin row {origin} is replaced more than once"
                    );
                }
                if current.items.contains(origin) {
                    passed = false;
                    let _ = writeln!(
                        report,
                        "{key}: replacement origin row {origin} still exists"
                    );
                }
            }
            _ => {
                passed = false;
                let _ = writeln!(report, "{key}: baseline entry is not in the frozen origin inventory or names an invalid replacement");
            }
        }
    }
    let active_packages = baseline
        .active
        .iter()
        .map(|key| key.package.clone())
        .collect::<BTreeSet<_>>();
    let mut checked_extractions = BTreeSet::new();
    for package in &active_packages {
        if let Some(source) = extracted_source_package(workspace_root, package) {
            if !checked_extractions.insert(source.clone()) {
                continue;
            }
            let active_count = baseline
                .active
                .iter()
                .filter(|key| key.package == source.as_str() || key.package == package.as_str())
                .count();
            let origin_count = baseline
                .origin
                .iter()
                .filter(|key| key.package == source.as_str() || key.package == package.as_str())
                .count();
            if active_count > origin_count {
                passed = false;
                let _ = writeln!(report, "{source} + {package}: active public-surface count {active_count} exceeds frozen origin count {origin_count}");
            }
            continue;
        }
        if active_packages.iter().any(|candidate| {
            extracted_source_package(workspace_root, candidate).as_deref() == Some(package.as_str())
        }) {
            continue;
        }
        let active_count = baseline
            .active
            .iter()
            .filter(|key| &key.package == package)
            .count();
        let origin_count = baseline
            .origin
            .iter()
            .filter(|key| &key.package == package)
            .count();
        if active_count > origin_count {
            passed = false;
            let _ = writeln!(report, "{package}: active public-surface count {active_count} exceeds frozen origin count {origin_count}");
        }
    }
    for (key, reason) in &observed {
        let wire_key = ApiKey {
            package: key.package.clone(),
            kind: "wire".to_owned(),
            path: key.path.clone(),
        };
        if key.kind == "variant" && baseline.active.contains(&wire_key) {
            continue;
        }
        if baseline.active.contains(key) {
            continue;
        }
        if baseline.origin.contains(key) {
            passed = false;
            let _ = writeln!(report, "{key}: restore its baseline row or add a caller");
        } else {
            passed = false;
            let _ = writeln!(report, "{key}: new unused public item ({reason})");
        }
    }
    for key in &baseline.active {
        if key.kind == "wire" {
            if !current.items.contains(key) {
                passed = false;
                let _ = writeln!(report, "{key}: wire row must name a variant of a serialized enum on the crate root surface");
                continue;
            }
            let variant = ApiKey {
                package: key.package.clone(),
                kind: "variant".to_owned(),
                path: key.path.clone(),
            };
            if !observed.contains_key(&variant) {
                passed = false;
                let _ = writeln!(
                    report,
                    "{key}: remove its wire row; the variant is no longer unused"
                );
            }
            continue;
        }
        if !observed.contains_key(key) {
            passed = false;
            let _ = writeln!(
                report,
                "{key}: remove its baseline row; it is no longer unused"
            );
        }
    }
    Ok((report, passed))
}

/// Return the frozen parent package for a destination crate.
/// A crate that is split again can also be its own plan's destination, so
/// ignore self-source entries and require a unique parent.
#[implements("FR-060-AC-11")]
fn extracted_source_package(workspace_root: &Path, package: &str) -> Option<String> {
    let parents = source_split_assignments(workspace_root)
        .into_iter()
        .filter(|assignment| assignment.package == package && assignment.source_package != package)
        .map(|assignment| assignment.source_package)
        .collect::<BTreeSet<_>>();
    if parents.len() == 1 {
        parents.into_iter().next()
    } else {
        None
    }
}

/// Read destination ownership from the checked-in source split plans.
/// Short `name` entries are expanded from the source package only when that
/// names an actual workspace crate directory.
#[implements("FR-060-AC-11")]
fn source_split_assignments(workspace_root: &Path) -> Vec<PlannedSourcePaths> {
    let architecture = workspace_root.join("spec/architecture");
    let Ok(entries) = fs::read_dir(architecture) else {
        return Vec::new();
    };
    let mut plan_paths = entries
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.ends_with("-split.toml"))
        })
        .collect::<Vec<_>>();
    plan_paths.sort();

    let mut assignments = Vec::new();
    for plan_path in plan_paths {
        let Ok(contents) = fs::read_to_string(plan_path) else {
            continue;
        };
        let Ok(plan) = contents.parse::<toml::Value>() else {
            continue;
        };
        let Some(source) = plan
            .get("source")
            .and_then(toml::Value::as_str)
            .and_then(|source| source.strip_suffix("/src"))
        else {
            continue;
        };
        let Some(crates) = plan.get("crates").and_then(toml::Value::as_array) else {
            continue;
        };
        for entry in crates {
            let Some(name) = entry
                .get("package")
                .or_else(|| entry.get("name"))
                .and_then(toml::Value::as_str)
            else {
                continue;
            };
            let package = if entry.get("package").is_some()
                || workspace_root.join(name).join("Cargo.toml").is_file()
            {
                name.to_owned()
            } else {
                let prefixed = format!("{source}-{name}");
                if workspace_root.join(&prefixed).join("Cargo.toml").is_file() {
                    prefixed
                } else {
                    name.to_owned()
                }
            };
            let paths = entry
                .get("paths")
                .and_then(toml::Value::as_array)
                .map(|paths| {
                    paths
                        .iter()
                        .filter_map(toml::Value::as_str)
                        .map(str::to_owned)
                        .collect()
                })
                .unwrap_or_default();
            assignments.push(PlannedSourcePaths {
                source_package: source.to_owned(),
                package,
                paths,
            });
        }
    }
    assignments
}

/// Accept a cross-crate replacement only when a checked-in source split plan
/// assigns the moved item's path to that destination package.
#[implements("FR-060-AC-11")]
fn source_split_replacement_is_planned(
    workspace_root: &Path,
    key: &ApiKey,
    origin: &ApiKey,
) -> bool {
    let assignments = source_split_assignments(workspace_root)
        .into_iter()
        .filter(|assignment| assignment.source_package == origin.package)
        .collect::<Vec<_>>();
    let destination_module = key
        .package
        .strip_prefix(&origin.package)
        .and_then(|suffix| suffix.strip_prefix('-'));
    planned_owner(&key.path, &assignments).is_some_and(|owner| owner.package == key.package)
        // A split plan's path names the source module moved into a destination
        // crate. Once that module becomes the destination crate root, its
        // root declarations keep their item spelling (for example `Moved`)
        // instead of acquiring the source module prefix (`base::Moved`).
        || (key.kind == origin.kind
            && key.path == origin.path
            && !key.path.contains("::")
            && destination_module.is_some_and(|module| assignments.iter().any(|assignment| {
                assignment.package == key.package
                    && assignment.paths.iter().any(|path| path == module)
            })))
}

/// Accept an exact module move only when the engine homes plan assigns that
/// module to the destination crate. The source spelling is the historical
/// fsl-command wire module path.
fn engine_homes_replacement_is_planned(
    workspace_root: &Path,
    key: &ApiKey,
    origin: &ApiKey,
) -> bool {
    if origin.package != "fsl-command"
        || origin.kind != key.kind
        || origin.path.strip_prefix("command::wire::") != Some(key.path.as_str())
    {
        return false;
    }
    let Some(module) = key.path.split("::").next() else {
        return false;
    };
    let Ok(contents) =
        fs::read_to_string(workspace_root.join("spec/architecture/engine-homes.toml"))
    else {
        return false;
    };
    let Ok(plan) = contents.parse::<toml::Value>() else {
        return false;
    };
    plan.get("crates")
        .and_then(toml::Value::as_array)
        .is_some_and(|crates| {
            crates.iter().any(|entry| {
                let package = entry
                    .get("package")
                    .or_else(|| entry.get("name"))
                    .and_then(toml::Value::as_str);
                let owns_module = entry
                    .get("paths")
                    .and_then(toml::Value::as_array)
                    .is_some_and(|paths| paths.iter().any(|path| path.as_str() == Some(module)));
                package == Some(key.package.as_str()) && owns_module
            })
        })
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct PlannedSourcePaths {
    source_package: String,
    package: String,
    paths: Vec<String>,
}

/// Read package path assignments from an architecture source-split plan.
fn replay_split_assignments(workspace_root: &Path, plan_name: &str) -> Vec<PlannedSourcePaths> {
    let Ok(contents) = fs::read_to_string(workspace_root.join("spec/architecture").join(plan_name))
    else {
        return Vec::new();
    };
    let Ok(plan) = contents.parse::<toml::Value>() else {
        return Vec::new();
    };
    let Some(source) = plan
        .get("source")
        .and_then(toml::Value::as_str)
        .and_then(|source| source.strip_suffix("/src"))
    else {
        return Vec::new();
    };
    let Some(crates) = plan.get("crates").and_then(toml::Value::as_array) else {
        return Vec::new();
    };
    crates
        .iter()
        .filter_map(|entry| {
            let package = entry
                .get("package")
                .or_else(|| entry.get("name"))
                .and_then(toml::Value::as_str)?;
            let paths = entry
                .get("paths")
                .and_then(toml::Value::as_array)
                .map(|paths| {
                    paths
                        .iter()
                        .filter_map(toml::Value::as_str)
                        .map(str::to_owned)
                        .collect()
                })?;
            Some(PlannedSourcePaths {
                source_package: source.to_owned(),
                package: package.to_owned(),
                paths,
            })
        })
        .collect()
}

/// Read exact origin re-export paths and their physical targets from the base
/// split plan. The mapping binds the frozen public spelling to the item moved.
fn replay_base_origin_aliases(workspace_root: &Path) -> BTreeMap<String, String> {
    let Ok(contents) =
        fs::read_to_string(workspace_root.join("spec/architecture/replay-base-split.toml"))
    else {
        return BTreeMap::new();
    };
    let Ok(plan) = contents.parse::<toml::Value>() else {
        return BTreeMap::new();
    };
    plan.get("origin_reexports")
        .and_then(toml::Value::as_table)
        .map(|aliases| {
            aliases
                .iter()
                .filter_map(|(origin, target)| Some((origin.clone(), target.as_str()?.to_owned())))
                .collect()
        })
        .unwrap_or_default()
}

/// Find the planned owner of an item using the most specific matching path.
/// Ambiguous duplicate paths fail closed.
fn planned_owner<'a>(
    item_path: &str,
    assignments: &'a [PlannedSourcePaths],
) -> Option<&'a PlannedSourcePaths> {
    let mut best: Option<(&PlannedSourcePaths, usize)> = None;
    let mut ambiguous = false;
    for assignment in assignments {
        for path in &assignment.paths {
            if !item_path_is_declared(item_path, std::slice::from_ref(path)) {
                continue;
            }
            match best {
                None => best = Some((assignment, path.len())),
                Some((_, best_len)) if path.len() > best_len => {
                    best = Some((assignment, path.len()));
                    ambiguous = false;
                }
                Some((best_assignment, best_len)) if path.len() == best_len => {
                    if best_assignment.package != assignment.package
                        || best_assignment.source_package != assignment.source_package
                    {
                        ambiguous = true;
                    }
                }
                Some(_) => {}
            }
        }
    }
    if ambiguous {
        None
    } else {
        best.map(|(assignment, _)| assignment)
    }
}

/// Check a replay replacement against its most-specific planned owner. A
/// re-export may use its resolved target only when the physical base-split
/// plan assigns that target to the replacement package.
#[implements("FR-060-AC-11")]
fn replay_replacement_is_planned(
    key: &ApiKey,
    origin: &ApiKey,
    aliases: &BTreeMap<ApiKey, ApiKey>,
    replay_assignments: &[PlannedSourcePaths],
    base_assignments: &[PlannedSourcePaths],
    origin_aliases: &BTreeMap<String, String>,
) -> bool {
    if planned_owner(&key.path, replay_assignments)
        .is_some_and(|owner| owner.source_package == origin.package && owner.package == key.package)
    {
        return true;
    }

    if key.kind != "reexport" {
        return false;
    }
    let Some(target) = aliases
        .get(key)
        .filter(|target| target.package == key.package)
    else {
        return false;
    };
    origin_aliases.get(&origin.path) == Some(&target.path)
        && planned_owner(&target.path, base_assignments).is_some_and(|owner| {
            owner.source_package == key.package && owner.package == key.package
        })
}

fn item_path_is_declared(item_path: &str, paths: &[String]) -> bool {
    paths.iter().any(|path| {
        item_path == path
            || item_path
                .strip_prefix(path)
                .is_some_and(|suffix| suffix.starts_with("::"))
    })
}

fn same_replacement_item(key: &ApiKey, origin: &ApiKey) -> bool {
    if key.kind != origin.kind {
        return false;
    }
    key.path == origin.path
        // This method moved from the checked_v2 module into read_limits with
        // NativeJoinLimits. Keep the one known path move explicit so a matching
        // owner/member suffix in an unrelated module or type cannot be accepted.
        || (key.kind == "method"
            && key.path == "read_limits::NativeJoinLimits::budget"
            && origin.path == "checked_v2::NativeJoinLimits::budget")
}

/// Create the initial baseline for the current unused public items.
#[implements("FR-060-AC-11")]
pub fn baseline_snapshot(workspace_root: &Path) -> Result<BaselineSnapshot, String> {
    with_source_index(workspace_root, || baseline_snapshot_indexed(workspace_root))
}

fn baseline_snapshot_indexed(workspace_root: &Path) -> Result<BaselineSnapshot, String> {
    let observed = scan_public_surface(workspace_root)?.unused;
    let mut contents = String::from(SNAPSHOT_HEADER);
    for key in observed.keys() {
        writeln!(contents, "baseline\t{key}")
            .expect("writing baseline row into String is infallible");
    }
    Ok(BaselineSnapshot { contents })
}

/// Regenerate baseline and origin under the bounded corrected-scanner exception.
///
/// Both files derive from one scan. Growth beyond the authorized old unused
/// total fails before either file is written. Existing coordinator comments
/// remain as historical provenance, rather than new usage allowances.
#[implements("FR-060-AC-11")]
pub fn refreeze(workspace_root: &Path) -> Result<RefreezeSummary, String> {
    let baseline =
        fs::read_to_string(workspace_root.join("tools/arch-lint/public-surface.baseline"))
            .map_err(|error| format!("io: {error}"))?;
    let origin = fs::read_to_string(workspace_root.join("tools/arch-lint/public-surface.origin"))
        .map_err(|error| format!("io: {error}"))?;
    if baseline != BASELINE || origin != FROZEN_ORIGIN {
        return Err("public-surface: input inventory differs from the compiled authorized snapshot; scan was not started".into());
    }
    with_source_index(workspace_root, || {
        let observed = scan_public_surface(workspace_root)?.unused;
        write_refrozen_inventory(workspace_root, &observed)
    })
}

#[implements("FR-060-AC-11")]
fn write_refrozen_inventory(
    workspace_root: &Path,
    observed: &Unused,
) -> Result<RefreezeSummary, String> {
    let test_only = observed
        .values()
        .filter(|reason| **reason == TEST_ONLY_REASON)
        .count();
    let no_foreign = observed
        .values()
        .filter(|reason| **reason == NO_FOREIGN_REASON)
        .count();
    if test_only + no_foreign != observed.len() {
        return Err("public-surface: corrected inventory contains an unknown unused category; metadata was not written".into());
    }
    let baseline_path = workspace_root.join("tools/arch-lint/public-surface.baseline");
    let origin_path = workspace_root.join("tools/arch-lint/public-surface.origin");
    let previous_baseline = fs::read_to_string(&baseline_path)
        .map_err(|error| format!("io: {error} ({})", baseline_path.display()))?;
    let previous_origin = fs::read_to_string(&origin_path)
        .map_err(|error| format!("io: {error} ({})", origin_path.display()))?;
    if previous_baseline != BASELINE || previous_origin != FROZEN_ORIGIN {
        return Err("public-surface: input inventory differs from the compiled authorized snapshot; metadata was not written".into());
    }
    let frozen = parse_baseline(&format!("{previous_origin}{previous_baseline}"))?;
    let observed_keys: BTreeSet<_> = observed.keys().cloned().collect();
    let authorized: BTreeSet<_> = AUTHORIZED_GLOB_ADDITIONS
        .iter()
        .map(|(package, kind, path)| ApiKey {
            package: (*package).into(),
            kind: (*kind).into(),
            path: (*path).into(),
        })
        .collect();
    let additions: BTreeSet<_> = observed_keys.difference(&frozen.active).cloned().collect();
    if frozen.active != frozen.origin
        || additions != authorized
        || !frozen.active.is_subset(&observed_keys)
        || observed.len() > CORRECTED_UNUSED_LIMIT
    {
        let mut message = format!("public-surface: unattributed inventory change outside the authorized 27 glob overcounts; unused={} cap={CORRECTED_UNUSED_LIMIT}; metadata was not written\n", observed.len());
        for key in &additions {
            writeln!(message, "NEW\t{key}\t{}", observed[key]).expect("String write");
        }
        for key in frozen.active.difference(&observed_keys) {
            writeln!(message, "REMOVED\t{key}").expect("String write");
        }
        for key in authorized.difference(&additions) {
            writeln!(message, "MISSING_AUTHORIZED\t{key}").expect("String write");
        }
        return Err(message);
    }
    let mut baseline = String::from(SNAPSHOT_HEADER);
    baseline.push_str(CORRECTED_INVENTORY);
    baseline.push_str(HISTORICAL_PROVENANCE);
    for comment in previous_baseline
        .lines()
        .filter(|line| line.starts_with('#'))
    {
        if !SNAPSHOT_HEADER.lines().any(|header| header == comment)
            && comment != CORRECTED_INVENTORY.trim_end()
            && comment != HISTORICAL_PROVENANCE.trim_end()
            && !comment.starts_with("# category: ")
        {
            baseline.push_str(comment);
            baseline.push('\n');
        }
    }
    for (category, count) in [
        (TEST_ONLY_REASON, test_only),
        (NO_FOREIGN_REASON, no_foreign),
    ] {
        writeln!(baseline, "# category: {category} ({count} items)")
            .expect("writing to String is infallible");
        for (key, _) in observed.iter().filter(|(_, reason)| **reason == category) {
            writeln!(baseline, "baseline\t{key}").expect("writing to String is infallible");
        }
    }
    let mut origin = String::new();
    for key in observed.keys() {
        writeln!(origin, "origin\t{key}").expect("writing to String is infallible");
    }
    if let Err(error) =
        fs::write(&baseline_path, &baseline).and_then(|_| fs::write(&origin_path, &origin))
    {
        let restore_baseline = fs::write(&baseline_path, previous_baseline);
        let restore_origin = fs::write(&origin_path, previous_origin);
        return Err(format!("public-surface: could not write corrected metadata: {error}; baseline rollback={restore_baseline:?}; origin rollback={restore_origin:?}"));
    }
    Ok(RefreezeSummary {
        unused: observed.len(),
        test_only,
        no_foreign,
    })
}

fn with_source_index<T>(
    workspace_root: &Path,
    operation: impl FnOnce() -> Result<T, String>,
) -> Result<T, String> {
    let root = absolute_root(workspace_root)?;
    if crate::workspace::shared_paths_under(&root).is_some() {
        return operation();
    }
    crate::workspace::with_shared_walk(&root, |_| operation()).map_err(|error| error.to_string())?
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct ApiKey {
    package: String,
    kind: String,
    path: String,
}

impl std::fmt::Display for ApiKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}\t{}\t{}", self.package, self.kind, self.path)
    }
}

#[derive(Clone, Debug)]
struct ApiItem {
    key: ApiKey,
    path: Vec<String>,
    test_support: bool,
    alias_of: Option<ApiKey>,
    namespaces: BindingNamespaces,
    resolution: bool,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum UseNamespace {
    Any,
    Type,
    Value,
    Macro,
}

#[derive(Clone, Copy, Debug)]
struct BindingNamespaces(u8);

impl BindingNamespaces {
    const TYPE: Self = Self(1);
    const VALUE: Self = Self(2);
    const MACRO: Self = Self(4);
    const TYPE_AND_VALUE: Self = Self(3);
    const ALL: Self = Self(7);

    #[implements("FR-060-AC-11")]
    fn for_kind(kind: &str) -> Self {
        match kind {
            "module" | "enum" | "union" | "trait" | "type" => Self::TYPE,
            "struct" | "variant" => Self::TYPE_AND_VALUE,
            "function" | "method" | "field" | "const" | "static" => Self::VALUE,
            "macro" => Self::MACRO,
            _ => Self::ALL,
        }
    }

    #[implements("FR-060-AC-11")]
    fn accepts(self, namespace: UseNamespace) -> bool {
        let mask = match namespace {
            UseNamespace::Any => Self::ALL,
            UseNamespace::Type => Self::TYPE,
            UseNamespace::Value => Self::VALUE,
            UseNamespace::Macro => Self::MACRO,
        };
        self.0 & mask.0 != 0
    }
}

#[derive(Clone, Debug)]
struct ReexportCandidate {
    item: ApiItem,
    reportable: bool,
    sources: ReexportRoute,
}

type ReexportSource = (String, Vec<String>);
type ReexportRoute = BTreeSet<ReexportSource>;
type ReexportRoutes = BTreeMap<(String, String, ApiKey), BTreeSet<ReexportRoute>>;

#[derive(Clone, Debug)]
struct Reexport {
    package: String,
    module: Vec<String>,
    source: Vec<String>,
    alias: Option<String>,
    glob: bool,
    test_support: bool,
    public: bool,
    resolution: bool,
}

#[derive(Clone, Debug)]
struct Package {
    name: String,
    library_name: String,
    root: PathBuf,
    lib_root: Option<PathBuf>,
    dependencies: BTreeMap<String, String>,
    dev_dependencies: BTreeMap<String, String>,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Reference {
    package: String,
    path: Vec<String>,
    glob: bool,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct WorkspaceUse {
    reference: Reference,
    namespace: UseNamespace,
    inferred: bool,
}

type Unused = BTreeMap<ApiKey, &'static str>;
type ItemIndex = BTreeMap<(String, String), Vec<ApiKey>>;
type ModuleIndex = BTreeSet<(String, Vec<String>)>;

struct PublicSurface {
    unused: Unused,
    items: BTreeSet<ApiKey>,
    /// Each resolved re-export and the item it names.
    aliases: BTreeMap<ApiKey, ApiKey>,
}

#[derive(Clone, Debug)]
struct PendingReachability {
    from: ApiKey,
    target_candidates: Vec<Vec<Reference>>,
}

#[derive(Clone, Debug)]
struct PendingValueType {
    function: ApiKey,
    /// The candidates of each outer `Option`/`Result` path, outermost first.
    wrappers: Vec<(Vec<Reference>, ShapeWrapper)>,
    candidates: Vec<Reference>,
}

/// A declared return or field type: how many std wrappers surround which
/// provider type.
#[derive(Clone, Debug, Default)]
struct ReturnShape {
    wrappers: Vec<ShapeWrapper>,
    payload: Option<Reference>,
}

#[derive(Clone, Copy, Debug)]
enum ShapeWrapper {
    Optional,
    Sequence,
}

#[implements("FR-060-AC-10", "FR-060-AC-11")]
fn scan_public_surface(workspace_root: &Path) -> Result<PublicSurface, String> {
    let workspace_root = absolute_root(workspace_root)?;
    let packages = packages(&workspace_root)?;
    let mut items = BTreeMap::<ApiKey, ApiItem>::new();
    let mut pending_reachability = Vec::new();
    let mut pending_value_types = Vec::new();
    let mut pending_reexports = Vec::new();
    let mut pending_wire_variants = Vec::new();
    let mut caller_aliases = ItemIndex::new();
    let mut modules = ModuleIndex::new();
    for package in &packages {
        if let Some(root) = &package.lib_root {
            collect_api_items(
                &workspace_root,
                package,
                root,
                &mut items,
                &mut pending_reachability,
                &mut pending_value_types,
                &mut pending_reexports,
                &mut pending_wire_variants,
                &mut modules,
            )?;
        }
    }
    let resolver = WorkspaceResolver::new(&packages, &pending_reexports, &items, &modules);
    resolve_reexports(
        &packages,
        &pending_reexports,
        &mut items,
        &mut caller_aliases,
        &resolver,
    );
    resolve_wire_variants(pending_wire_variants, &caller_aliases, &mut items);
    let mut item_index = index_items(&items);
    for (path, targets) in &caller_aliases {
        item_index
            .entry(path.clone())
            .or_default()
            .extend(targets.iter().cloned());
    }
    let mut reachability = resolve_reachability(&resolver, pending_reachability);
    let trait_items_by_owner = trait_items_by_owner(&item_index);

    let mut production_uses = BTreeSet::new();
    let mut test_uses = BTreeSet::new();
    let type_keys: BTreeSet<ApiKey> = items
        .values()
        .filter(|item| matches!(item.key.kind.as_str(), "struct" | "enum" | "union" | "type"))
        .map(|item| item.key.clone())
        .collect();
    let mut type_paths: BTreeSet<Reference> = items
        .values()
        .filter(|item| {
            matches!(item.key.kind.as_str(), "struct" | "enum" | "union" | "type")
                || item
                    .alias_of
                    .as_ref()
                    .is_some_and(|target| type_keys.contains(target))
        })
        .map(|item| Reference {
            package: item.key.package.clone(),
            path: item.path.clone(),
            glob: false,
        })
        .collect();
    for ((package, path), targets) in &caller_aliases {
        if targets.iter().any(|target| type_keys.contains(target)) {
            type_paths.insert(Reference {
                package: package.clone(),
                path: path.split("::").map(str::to_owned).collect(),
                glob: false,
            });
        }
    }
    let value_shapes = resolve_value_shapes(&items, pending_value_types, &type_paths, &resolver);
    let mut local_constructions = BTreeSet::new();
    for consumer in &packages {
        let mut aliases = consumer.dependencies.clone();
        aliases.extend(consumer.dev_dependencies.clone());
        let shipped = consumer
            .lib_root
            .as_ref()
            .map(|root| active_source_files(&workspace_root, root))
            .transpose()?
            .unwrap_or_default();
        let all_sources = consumer
            .lib_root
            .as_ref()
            .map(|root| active_source_files_including_tests(&workspace_root, root))
            .transpose()?
            .unwrap_or_default();
        let mut local_sources = Vec::new();
        for source in &all_sources {
            let canonical = source;
            let mut syntax = syntax_file(&workspace_root, &source)?;
            let test_references = file_uses(
                &syntax,
                &aliases,
                &type_paths,
                &item_index,
                &trait_items_by_owner,
                &value_shapes,
                &resolver,
            );
            for reference in test_references
                .into_iter()
                .filter(|usage| usage.reference.package != consumer.name)
            {
                mark_reference(&item_index, &items, &resolver, &reference, &mut test_uses);
            }
            if !shipped.contains(canonical) {
                continue;
            }
            ProductionSyntax.visit_file_mut(&mut syntax);
            let source_uses = file_uses(
                &syntax,
                &aliases,
                &type_paths,
                &item_index,
                &trait_items_by_owner,
                &value_shapes,
                &resolver,
            );
            for reference in source_uses
                .into_iter()
                .filter(|usage| usage.reference.package != consumer.name)
            {
                mark_reference(
                    &item_index,
                    &items,
                    &resolver,
                    &reference,
                    &mut production_uses,
                );
            }
            local_sources.push((module_path(&consumer.root.join("src"), &source), syntax));
        }
        local_constructions.extend(locally_constructed_variants(
            consumer,
            &local_sources,
            &resolver,
        ));
        // An integration target is a separate crate and can import its own
        // package's library as well as normal and development dependencies.
        if consumer.lib_root.is_some() {
            aliases.insert(consumer.library_name.clone(), consumer.name.clone());
        }
        for source in source_files(&workspace_root, &consumer.root.join("tests"), true)? {
            let syntax = syntax_file(&workspace_root, &source)?;
            let source_uses = file_uses(
                &syntax,
                &aliases,
                &type_paths,
                &item_index,
                &trait_items_by_owner,
                &value_shapes,
                &resolver,
            );
            for reference in source_uses {
                mark_reference(&item_index, &items, &resolver, &reference, &mut test_uses);
            }
        }
    }

    for (aliases, root, unit_only) in support_test_roots(&workspace_root)? {
        let production_files = if unit_only {
            active_source_files(&workspace_root, &root)?
        } else {
            BTreeSet::new()
        };
        for source in active_source_files_including_tests(&workspace_root, &root)? {
            let syntax = syntax_file(&workspace_root, &source)?;
            let selected = if unit_only && production_files.contains(&source) {
                unit_test_syntax(&syntax)
            } else {
                syntax.clone()
            };
            for reference in file_uses_in_context(
                (&selected, Some(&syntax)),
                &aliases,
                &type_paths,
                &item_index,
                &trait_items_by_owner,
                &value_shapes,
                &resolver,
            ) {
                mark_reference(&item_index, &items, &resolver, &reference, &mut test_uses);
            }
        }
    }

    for variant in local_constructions {
        let Some((owner, _)) = variant.path.rsplit_once("::") else {
            continue;
        };
        let parent = ApiKey {
            package: variant.package.clone(),
            kind: "enum".into(),
            path: owner.into(),
        };
        if production_uses.contains(&parent) {
            production_uses.insert(variant);
        }
    }

    // Referenced API items expose their public field and signature types.
    // Unreferenced declarations do not seed this transitive heap worklist.
    let mut test_reachability = reachability.clone();
    let mut reachable_tests: Vec<_> = test_uses.iter().cloned().collect();
    while let Some(item) = reachable_tests.pop() {
        if let Some(targets) = test_reachability.remove(&item) {
            for target in targets {
                if target.kind == "enum" {
                    let prefix = format!("{}::", target.path);
                    for variant in items.keys().filter(|key| {
                        key.kind == "variant"
                            && key.package == target.package
                            && key
                                .path
                                .strip_prefix(&prefix)
                                .is_some_and(|rest| !rest.contains("::"))
                    }) {
                        test_uses.insert(variant.clone());
                    }
                }
                if test_uses.insert(target.clone()) {
                    reachable_tests.push(target);
                }
            }
        }
    }
    let mut reachable: Vec<_> = production_uses.iter().cloned().collect();
    while let Some(item) = reachable.pop() {
        if let Some(targets) = reachability.remove(&item) {
            for target in targets {
                if target.kind == "enum" {
                    // The variants of an enum reached by a field or signature
                    // also count as referenced.
                    let prefix = format!("{}::", target.path);
                    for variant in items.keys().filter(|key| {
                        key.kind == "variant"
                            && key.package == target.package
                            && key
                                .path
                                .strip_prefix(&prefix)
                                .is_some_and(|rest| !rest.contains("::"))
                    }) {
                        production_uses.insert(variant.clone());
                    }
                }
                if production_uses.insert(target.clone()) {
                    reachable.push(target);
                }
            }
        }
    }

    // An inferred member use resolves to the canonical member, so the
    // re-exported path of a used member is a second path to it, not a new
    // unused item.
    for item in items.values() {
        let Some(target) = item.alias_of.as_ref().filter(|target| {
            item.key.kind == "reexport"
                && target.package == item.key.package
                && item.path.last().map(String::as_str) == target.path.rsplit("::").next()
        }) else {
            continue;
        };
        if production_uses.contains(target) {
            production_uses.insert(item.key.clone());
        }
        if test_uses.contains(target) {
            test_uses.insert(item.key.clone());
        }
    }

    let mut unused = Unused::new();
    for item in items.values() {
        if item.key.kind == "wire" || production_uses.contains(&item.key) {
            continue;
        }
        if gated_for_tests(&items, item) && test_uses.contains(&item.key) {
            continue;
        }
        let reason = if test_uses.contains(&item.key) {
            TEST_ONLY_REASON
        } else {
            NO_FOREIGN_REASON
        };
        unused.insert(item.key.clone(), reason);
    }
    let mut aliases: Vec<_> = items
        .values()
        .filter_map(|item| {
            item.alias_of
                .as_ref()
                .map(|target| (item.key.clone(), target.clone()))
        })
        .collect();
    aliases.extend(
        caller_aliases
            .iter()
            .flat_map(|((package, path), targets)| {
                targets.iter().map(|target| {
                    (
                        ApiKey {
                            package: package.clone(),
                            kind: "reexport".to_owned(),
                            path: path.clone(),
                        },
                        target.clone(),
                    )
                })
            }),
    );
    unused.retain(|key, _| {
        !production_uses.contains(key)
            && !(items
                .get(key)
                .is_some_and(|item| gated_for_tests(&items, item))
                && test_uses.contains(key))
    });
    Ok(PublicSurface {
        unused,
        items: items.into_keys().collect(),
        aliases: aliases.into_iter().collect(),
    })
}

/// An item is test-support gated when it is, or when the item it re-exports is.
#[implements("FR-060-AC-11")]
fn gated_for_tests(items: &BTreeMap<ApiKey, ApiItem>, item: &ApiItem) -> bool {
    item.test_support
        || item
            .alias_of
            .as_ref()
            .and_then(|target| items.get(target))
            .is_some_and(|target| target.test_support)
}

#[implements("FR-060-AC-11")]
fn resolve_value_shapes(
    items: &BTreeMap<ApiKey, ApiItem>,
    pending: Vec<PendingValueType>,
    type_paths: &BTreeSet<Reference>,
    resolver: &WorkspaceResolver<'_>,
) -> BTreeMap<Reference, ReturnShape> {
    let provider_type =
        |function: &ApiKey, candidates: &[Reference], kinds: &[&str]| -> Option<Reference> {
            let owner = function
                .path
                .rsplit_once("::")
                .map(|(owner, _)| owner.to_owned());
            candidates
                .iter()
                .flat_map(|candidate| {
                    // `Self` is the declaring owner, inside that owner's impl only.
                    let candidate = match (&owner, candidate.path.last()) {
                        (Some(owner), Some(last)) if last == "Self" => Reference {
                            package: function.package.clone(),
                            path: owner.split("::").map(str::to_owned).collect(),
                            glob: false,
                        },
                        _ => candidate.clone(),
                    };
                    resolver
                        .resolve(&candidate.package, &candidate.path, UseNamespace::Type)
                        .targets
                        .into_iter()
                        .map(|target| Reference {
                            package: target.package,
                            path: target.path.split("::").map(str::to_owned).collect(),
                            glob: false,
                        })
                })
                .find(|candidate| {
                    type_paths.contains(candidate)
                        && items.values().any(|item| {
                            item.key.package == candidate.package
                                && item.path == candidate.path
                                && kinds.contains(&item.key.kind.as_str())
                        })
                })
        };
    let mut resolved = BTreeMap::<ApiKey, ReturnShape>::new();
    for relation in pending {
        let mut wrappers = Vec::new();
        let mut payload = None;
        let mut stopped = false;
        for (layer, wrapper) in &relation.wrappers {
            // A workspace `struct Result` is a provider type, not the std one.
            if let Some(provider) = provider_type(
                &relation.function,
                layer,
                &["struct", "enum", "union", "reexport"],
            ) {
                payload = Some(provider);
                stopped = true;
                break;
            }
            if matches!(wrapper, ShapeWrapper::Sequence)
                && !layer.is_empty()
                && !resolver.standard_vec_path(&relation.function.package, layer)
            {
                stopped = true;
                break;
            }
            wrappers.push(*wrapper);
        }
        if !stopped {
            payload = provider_type(
                &relation.function,
                &relation.candidates,
                &["struct", "enum", "union", "type", "reexport"],
            );
        }
        resolved.insert(relation.function, ReturnShape { wrappers, payload });
    }
    loop {
        let mut changed = false;
        for item in items.values() {
            let Some(target) = &item.alias_of else {
                continue;
            };
            if let Some(shape) = resolved.get(target).cloned() {
                changed |= resolved.insert(item.key.clone(), shape).is_none();
            }
        }
        if !changed {
            break;
        }
    }
    resolved
        .into_iter()
        .map(|(function, shape)| {
            (
                Reference {
                    package: function.package,
                    path: function.path.split("::").map(str::to_owned).collect(),
                    glob: false,
                },
                shape,
            )
        })
        .collect()
}

fn absolute_root(path: &Path) -> Result<PathBuf, String> {
    if path.is_absolute() {
        return Ok(path.to_owned());
    }
    std::env::current_dir()
        .map(|current| current.join(path))
        .map_err(|error| format!("public-surface: cannot resolve workspace root: {error}"))
}

#[implements("FR-060-AC-11")]
fn packages(workspace_root: &Path) -> Result<Vec<Package>, String> {
    let member_roots = crate::size_ratchet::workspace_members(workspace_root)?;
    let root_manifest = read_manifest(&workspace_root.join("Cargo.toml"))?;
    let workspace_dependencies = root_manifest
        .get("workspace")
        .and_then(|workspace| workspace.get("dependencies"))
        .and_then(toml::Value::as_table);
    let mut packages = Vec::new();
    for root in member_roots {
        let relative = root.strip_prefix(workspace_root).unwrap_or(&root);
        if excluded_package_path(relative) {
            continue;
        }
        let manifest_path = root.join("Cargo.toml");
        let manifest = read_manifest(&manifest_path)?;
        let Some(name) = manifest
            .get("package")
            .and_then(|package| package.get("name"))
            .and_then(toml::Value::as_str)
        else {
            continue;
        };
        let lib = manifest.get("lib").and_then(toml::Value::as_table);
        let lib_root = lib
            .and_then(|lib| lib.get("path"))
            .and_then(toml::Value::as_str)
            .map(|path| root.join(path))
            .unwrap_or_else(|| root.join("src/lib.rs"));
        let has_lib = lib_root.is_file();
        let mut package = Package {
            name: name.to_owned(),
            library_name: lib
                .and_then(|lib| lib.get("name"))
                .and_then(toml::Value::as_str)
                .map(str::to_owned)
                .unwrap_or_else(|| name.replace('-', "_")),
            root,
            lib_root: has_lib.then_some(lib_root),
            dependencies: BTreeMap::new(),
            dev_dependencies: BTreeMap::new(),
        };
        collect_dependencies(
            &manifest,
            workspace_dependencies,
            &mut package.dependencies,
            &mut package.dev_dependencies,
        );
        packages.push(package);
    }
    Ok(packages)
}

fn excluded_package_path(path: &Path) -> bool {
    path.starts_with("tools") || path.starts_with("xtask") || path.starts_with("tests")
}

type SupportTestRoot = (BTreeMap<String, String>, PathBuf, bool);

#[implements("FR-060-AC-11")]
fn support_test_roots(workspace_root: &Path) -> Result<Vec<SupportTestRoot>, String> {
    let manifest = read_manifest(&workspace_root.join("Cargo.toml"))?;
    let workspace = manifest.get("workspace");
    let dependencies = workspace
        .and_then(|value| value.get("dependencies"))
        .and_then(toml::Value::as_table);
    let mut roots = Vec::new();
    let workspace_members = crate::size_ratchet::workspace_members(workspace_root)?;
    let mut members = workspace_members.clone();
    if let Some(excluded) = workspace
        .and_then(|value| value.get("exclude"))
        .and_then(toml::Value::as_array)
    {
        members.extend(
            excluded
                .iter()
                .filter_map(toml::Value::as_str)
                .map(|path| workspace_root.join(path)),
        );
    }
    for member in members {
        let manifest_path = member.join("Cargo.toml");
        if !manifest_path.is_file() {
            continue;
        }
        let member = fs::canonicalize(&member)
            .map_err(|error| format!("io: {error} ({})", member.display()))?;
        if !member.starts_with(workspace_root) {
            continue;
        }
        let data = read_manifest(&manifest_path)?;
        let Some(package) = data.get("package") else {
            continue;
        };
        let fuzz = package
            .get("metadata")
            .and_then(|value| value.get("cargo-fuzz"))
            .and_then(toml::Value::as_bool)
            == Some(true);
        let relative = member.strip_prefix(workspace_root).unwrap_or(&member);
        let tool = workspace_members
            .iter()
            .any(|root| fs::canonicalize(root).is_ok_and(|root| root == member))
            && (relative.starts_with("tools") || relative.starts_with("xtask"));
        if !fuzz && !tool {
            continue;
        }
        let mut target_paths = BTreeSet::new();
        let mut unit_paths = BTreeSet::new();
        if tool {
            let lib = data.get("lib");
            if (lib.is_some()
                || package.get("autolib").and_then(toml::Value::as_bool) != Some(false))
                && lib
                    .and_then(|value| value.get("test"))
                    .and_then(toml::Value::as_bool)
                    != Some(false)
            {
                unit_paths.insert(
                    member.join(
                        lib.and_then(|value| value.get("path"))
                            .and_then(toml::Value::as_str)
                            .unwrap_or("src/lib.rs"),
                    ),
                );
            }
            if package.get("autobins").and_then(toml::Value::as_bool) != Some(false) {
                unit_paths.insert(member.join("src/main.rs"));
                for pattern in ["src/bin/*.rs", "src/bin/*/main.rs"] {
                    for path in glob::glob(&member.join(pattern).to_string_lossy())
                        .map_err(|error| format!("public-surface: {error}"))?
                    {
                        unit_paths
                            .insert(path.map_err(|error| format!("public-surface: {error}"))?);
                    }
                }
            }
            if let Some(bins) = data.get("bin").and_then(toml::Value::as_array) {
                for bin in bins {
                    if let Some(path) = bin.get("path").and_then(toml::Value::as_str) {
                        if bin.get("test").and_then(toml::Value::as_bool) != Some(false) {
                            unit_paths.insert(member.join(path));
                        } else {
                            unit_paths.remove(&member.join(path));
                        }
                    }
                }
            }
        }
        if let Some(targets) = data
            .get(if fuzz { "bin" } else { "test" })
            .and_then(toml::Value::as_array)
        {
            for target in targets {
                if let Some(path) = target.get("path").and_then(toml::Value::as_str) {
                    target_paths.insert(member.join(path));
                } else if let Some(name) = target.get("name").and_then(toml::Value::as_str) {
                    target_paths.insert(member.join(if fuzz {
                        format!("src/bin/{name}.rs")
                    } else {
                        format!("tests/{name}.rs")
                    }));
                }
            }
        }
        if tool && package.get("autotests").and_then(toml::Value::as_bool) != Some(false) {
            for pattern in ["tests/*.rs", "tests/*/main.rs"] {
                let pattern = member.join(pattern).to_string_lossy().into_owned();
                for path in
                    glob::glob(&pattern).map_err(|error| format!("public-surface: {error}"))?
                {
                    target_paths.insert(path.map_err(|error| format!("public-surface: {error}"))?);
                }
            }
        }
        let mut package = Package {
            name: package
                .get("name")
                .and_then(toml::Value::as_str)
                .unwrap_or_default()
                .into(),
            library_name: String::new(),
            root: member.clone(),
            lib_root: None,
            dependencies: BTreeMap::new(),
            dev_dependencies: BTreeMap::new(),
        };
        collect_dependencies(
            &data,
            dependencies,
            &mut package.dependencies,
            &mut package.dev_dependencies,
        );
        let mut aliases = package.dependencies;
        aliases.extend(package.dev_dependencies);
        for (path, unit_only) in target_paths
            .into_iter()
            .map(|path| (path, false))
            .chain(unit_paths.into_iter().map(|path| (path, true)))
        {
            if path.is_file() {
                let path = fs::canonicalize(&path)
                    .map_err(|error| format!("io: {error} ({})", path.display()))?;
                if path.starts_with(&member) {
                    roots.push((aliases.clone(), path, unit_only));
                }
            }
        }
    }
    Ok(roots)
}

fn read_manifest(path: &Path) -> Result<toml::Value, String> {
    let text =
        fs::read_to_string(path).map_err(|error| format!("io: {error} ({})", path.display()))?;
    text.parse::<toml::Value>()
        .map_err(|error| format!("public-surface: cannot parse {}: {error}", path.display()))
}

fn collect_dependencies(
    manifest: &toml::Value,
    workspace_dependencies: Option<&toml::map::Map<String, toml::Value>>,
    normal: &mut BTreeMap<String, String>,
    dev: &mut BTreeMap<String, String>,
) {
    let Some(root) = manifest.as_table() else {
        return;
    };
    if let Some(table) = root.get("dependencies").and_then(toml::Value::as_table) {
        collect_dependency_table(table, workspace_dependencies, normal);
    }
    if let Some(table) = root.get("dev-dependencies").and_then(toml::Value::as_table) {
        collect_dependency_table(table, workspace_dependencies, dev);
    }
    if let Some(targets) = root.get("target").and_then(toml::Value::as_table) {
        for target in targets.values().filter_map(toml::Value::as_table) {
            if let Some(table) = target.get("dependencies").and_then(toml::Value::as_table) {
                collect_dependency_table(table, workspace_dependencies, normal);
            }
            if let Some(table) = target
                .get("dev-dependencies")
                .and_then(toml::Value::as_table)
            {
                collect_dependency_table(table, workspace_dependencies, dev);
            }
        }
    }
}

fn collect_dependency_table(
    dependencies: &toml::map::Map<String, toml::Value>,
    workspace_dependencies: Option<&toml::map::Map<String, toml::Value>>,
    output: &mut BTreeMap<String, String>,
) {
    for (alias, specification) in dependencies {
        let specification = if specification
            .get("workspace")
            .and_then(toml::Value::as_bool)
            == Some(true)
        {
            workspace_dependencies
                .and_then(|table| table.get(alias))
                .unwrap_or(specification)
        } else {
            specification
        };
        let package_name = specification
            .get("package")
            .and_then(toml::Value::as_str)
            .unwrap_or(alias);
        output.insert(alias.replace('-', "_"), package_name.to_owned());
    }
}

fn source_files(
    workspace_root: &Path,
    source_root: &Path,
    include_tests: bool,
) -> Result<Vec<PathBuf>, String> {
    if !source_root.is_dir() {
        return Ok(Vec::new());
    }
    let mut files = match crate::workspace::shared_paths_under(source_root) {
        Some(files) => files,
        None => crate::walk::rs_files(source_root, |path, kind| match kind {
            crate::walk::Kind::Dir => {
                include_tests || path.file_name().is_none_or(|name| name != "tests")
            }
            crate::walk::Kind::File => crate::walk::is_rs(path),
            crate::walk::Kind::Symlink => false,
        })
        .map_err(|error| format!("io: {} ({})", error.source, error.path.display()))?,
    };
    files.retain(|path| {
        if !include_tests && path.components().any(|part| part.as_os_str() == "tests") {
            return false;
        }
        if !include_tests && path.components().any(|part| part.as_os_str() == "bin") {
            return false;
        }
        if !include_tests && path.file_name().is_some_and(|name| name == "main.rs") {
            return false;
        }
        path.starts_with(source_root)
    });
    files.sort();
    files.dedup();
    if files.iter().any(|path| !path.starts_with(workspace_root)) {
        return Err("public-surface: source path escaped workspace root".into());
    }
    Ok(files)
}

fn syntax_file(workspace_root: &Path, path: &Path) -> Result<syn::File, String> {
    if let Some(parsed) = crate::workspace::shared_syntax_path(path) {
        return parsed
            .map(|parsed| (*parsed).clone())
            .map_err(|error| error.to_string());
    }
    let source =
        fs::read_to_string(path).map_err(|error| format!("io: {error} ({})", path.display()))?;
    syn::parse_file(&source).map_err(|error| {
        format!(
            "public-surface: cannot parse {}: {error}",
            path.strip_prefix(workspace_root).unwrap_or(path).display()
        )
    })
}

#[implements("FR-060-AC-11")]
fn collect_api_items(
    workspace_root: &Path,
    package: &Package,
    lib_root: &Path,
    items: &mut BTreeMap<ApiKey, ApiItem>,
    pending_reachability: &mut Vec<PendingReachability>,
    pending_value_types: &mut Vec<PendingValueType>,
    pending_reexports: &mut Vec<Reexport>,
    pending_wire_variants: &mut Vec<ApiKey>,
    modules: &mut ModuleIndex,
) -> Result<(), String> {
    let src_root = lib_root.parent().unwrap_or(&package.root);
    let active = active_source_files_with_mode(workspace_root, lib_root, false, true)?;
    let mut resolution_files = BTreeSet::new();
    let sources = source_files(workspace_root, src_root, false)?
        .into_iter()
        .map(|path| {
            let syntax = syntax_file(workspace_root, &path)?;
            let module_path = module_path(src_root, &path);
            let canonical = fs::canonicalize(&path)
                .map_err(|error| format!("io: {error} ({})", path.display()))?;
            if active.contains(&canonical) {
                resolution_files.insert(module_path.clone());
            }
            Ok((module_path, syntax))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let test_only_modules = test_only_module_prefixes(&sources);
    let wire_enum_names = wire_enum_names(&sources, &test_only_modules);
    let crate_test_support = sources
        .iter()
        .find(|(module_path, _)| module_path.is_empty())
        .is_some_and(|(_, syntax)| has_test_support(&syntax.attrs));
    let mut reexports = Vec::new();
    let mut support_modules = Vec::new();
    let mut unsupported_macro_forms = Vec::new();
    let mut wire_variants = BTreeSet::new();
    for (module_path, syntax) in sources {
        if test_only_modules
            .iter()
            .any(|prefix| module_path.starts_with(prefix))
        {
            continue;
        }
        let mut collector = ExportCollector {
            package: &package.name,
            resolution: resolution_files.contains(&module_path),
            modules,
            module_path,
            test_support: crate_test_support,
            items,
            pending_reachability,
            pending_value_types,
            dependencies: &package.dependencies,
            generic_types: Vec::new(),
            type_scopes: vec![TypeScope::from_items(true, &syntax.items)],
            reexports: &mut reexports,
            support_modules: &mut support_modules,
            unsupported_macro_forms: &mut unsupported_macro_forms,
            wire_enum_names: &wire_enum_names,
            wire_variants: &mut wire_variants,
        };
        collector.visit_file(&syntax);
    }
    if !unsupported_macro_forms.is_empty() {
        return Err(format!(
            "public-surface: unsupported test_support_public! form in {}",
            unsupported_macro_forms.join(", ")
        ));
    }
    pending_reexports.extend(reexports);
    pending_wire_variants.extend(wire_variants);

    for item in items
        .values_mut()
        .filter(|item| item.key.package == package.name)
    {
        item.test_support |= support_modules
            .iter()
            .any(|module| item.path.starts_with(module));
    }
    Ok(())
}

enum ActiveSourceNode {
    File {
        location: crate::walk::ModuleLocation,
        declared: Option<(String, PathBuf)>,
    },
    Items {
        location: crate::walk::ModuleLocation,
        items: Vec<Item>,
    },
    Item {
        location: crate::walk::ModuleLocation,
        item: Box<Item>,
    },
}

struct ActiveSources<'a> {
    root: &'a Path,
    files: BTreeSet<PathBuf>,
    open: BTreeSet<PathBuf>,
    include_tests: bool,
    include_support: bool,
}

#[implements("FR-060-AC-11", "FR-356-AC-10")]
fn active_source_files(root: &Path, target: &Path) -> Result<BTreeSet<PathBuf>, String> {
    active_source_files_with_mode(root, target, false, false)
}

#[implements("FR-060-AC-10", "FR-060-AC-11")]
fn active_source_files_including_tests(
    root: &Path,
    target: &Path,
) -> Result<BTreeSet<PathBuf>, String> {
    active_source_files_with_mode(root, target, true, true)
}

#[implements("FR-060-AC-10", "FR-060-AC-11", "FR-356-AC-10")]
fn active_source_files_with_mode(
    root: &Path,
    target: &Path,
    include_tests: bool,
    include_support: bool,
) -> Result<BTreeSet<PathBuf>, String> {
    let mut sources = ActiveSources {
        root,
        files: BTreeSet::new(),
        open: BTreeSet::new(),
        include_tests,
        include_support,
    };
    match walk(
        &mut sources,
        ActiveSourceNode::File {
            location: crate::walk::ModuleLocation::root(target),
            declared: None,
        },
    ) {
        ControlFlow::Continue(()) => Ok(sources.files),
        ControlFlow::Break(error) => Err(error),
    }
}

impl Walk for ActiveSources<'_> {
    type Node = ActiveSourceNode;
    type Frame = Option<PathBuf>;
    type Stop = String;

    #[implements("FR-060-AC-11", "FR-356-AC-10")]
    fn enter(
        &mut self,
        node: ActiveSourceNode,
        children: &mut Children<'_, ActiveSourceNode>,
    ) -> ControlFlow<String, Self::Frame> {
        match node {
            ActiveSourceNode::File { location, declared } => {
                let canonical = match fs::canonicalize(&location.source) {
                    Ok(path) => path,
                    Err(error) => {
                        return ControlFlow::Break(format!(
                            "io: {error} ({})",
                            location.source.display()
                        ))
                    }
                };
                if !self.open.insert(canonical.clone()) {
                    let (name, source) = declared
                        .unwrap_or_else(|| ("crate root".to_owned(), location.source.clone()));
                    return ControlFlow::Break(format!(
                        "public-surface: module {name} in {} closes a source-file cycle to {}",
                        source.display(),
                        location.source.display()
                    ));
                }
                self.files.insert(canonical.clone());
                let syntax = match syntax_file(self.root, &location.source) {
                    Ok(syntax) => syntax,
                    Err(error) => return ControlFlow::Break(error),
                };
                if self.include_tests
                    || (!crate::walk::has_cfg_test(&syntax.attrs)
                        && (self.include_support || !has_test_support(&syntax.attrs)))
                {
                    children.push(ActiveSourceNode::Items {
                        location,
                        items: syntax.items,
                    });
                }
                return ControlFlow::Continue(Some(canonical));
            }
            ActiveSourceNode::Items { location, items } => {
                children.extend(items.into_iter().map(|item| ActiveSourceNode::Item {
                    location: location.clone(),
                    item: Box::new(item),
                }));
            }
            ActiveSourceNode::Item { location, item } => {
                if !self.include_tests
                    && item_attributes(&item).is_some_and(|attributes| {
                        crate::walk::has_cfg_test(attributes)
                            || (!self.include_support && has_test_support(attributes))
                    })
                {
                    return ControlFlow::Continue(None);
                }
                match *item {
                    Item::Mod(mut module) => {
                        if let Some((_, items)) = module.content.take() {
                            children.push(ActiveSourceNode::Items {
                                location: location.inline(&module),
                                items,
                            });
                        } else {
                            match location.file(&module) {
                                Ok(child) => children.push(ActiveSourceNode::File {
                                    location: child,
                                    declared: Some((module.ident.to_string(), location.source)),
                                }),
                                Err(_)
                                    if module
                                        .attrs
                                        .iter()
                                        .any(|attribute| attribute.path().is_ident("cfg")) => {}
                                Err(expected) => {
                                    return ControlFlow::Break(format!(
                                        "public-surface: module {} in {} has no source at {}",
                                        module.ident,
                                        location.source.display(),
                                        expected.display()
                                    ))
                                }
                            }
                        }
                    }
                    Item::Macro(mac)
                        if mac
                            .mac
                            .path
                            .segments
                            .last()
                            .is_some_and(|segment| segment.ident == "test_support_public") =>
                    {
                        if let Ok(input) = mac.mac.parse_body::<TestSupportPublicInput>() {
                            children.push(ActiveSourceNode::Item {
                                location,
                                item: Box::new(input.item),
                            });
                        }
                    }
                    Item::Macro(mac) if mac.mac.path.is_ident("include") => {
                        if let Ok(path) = mac.mac.parse_body::<syn::LitStr>() {
                            children.push(ActiveSourceNode::File {
                                location: location.included(Path::new(&path.value())),
                                declared: Some(("include!".to_owned(), location.source)),
                            });
                        }
                    }
                    _ => {}
                }
            }
        }
        ControlFlow::Continue(None)
    }

    #[implements("FR-060-AC-11", "FR-356-AC-10")]
    fn exit(&mut self, file: Self::Frame) -> ControlFlow<String> {
        if let Some(file) = file {
            self.open.remove(&file);
        }
        ControlFlow::Continue(())
    }
}

#[implements("FR-060-AC-11")]
fn resolve_wire_variants(
    variants: Vec<ApiKey>,
    caller_aliases: &ItemIndex,
    items: &mut BTreeMap<ApiKey, ApiItem>,
) {
    for variant in variants {
        let path: Vec<String> = variant.path.split("::").map(str::to_owned).collect();
        if path.len() < 2 {
            continue;
        }
        let enum_path = &path[..path.len() - 1];
        let enum_key = ApiKey {
            package: variant.package.clone(),
            kind: "enum".to_owned(),
            path: enum_path.join("::"),
        };
        let is_root_surface = enum_path.len() == 1
            || items.values().any(|item| {
                item.key.package == variant.package
                    && item.key.kind == "reexport"
                    && item.path.len() == 1
                    && item.alias_of.as_ref() == Some(&enum_key)
            })
            || caller_aliases.iter().any(|((package, path), targets)| {
                package == &variant.package && !path.contains("::") && targets.contains(&enum_key)
            });
        if is_root_surface {
            let test_support = items.get(&variant).is_some_and(|item| item.test_support);
            let key = ApiKey {
                package: variant.package.clone(),
                kind: "wire".to_owned(),
                path: variant.path.clone(),
            };
            items.entry(key.clone()).or_insert(ApiItem {
                key,
                path,
                test_support,
                alias_of: Some(variant),
                namespaces: BindingNamespaces::ALL,
                resolution: true,
            });
        }
    }
}

#[implements("FR-060-AC-11")]
fn resolve_reachability(
    resolver: &WorkspaceResolver<'_>,
    pending: Vec<PendingReachability>,
) -> BTreeMap<ApiKey, BTreeSet<ApiKey>> {
    let mut edges = BTreeMap::<ApiKey, BTreeSet<ApiKey>>::new();
    for relation in pending {
        for candidates in relation.target_candidates {
            let actual = candidates
                .iter()
                .map(|candidate| {
                    resolver.resolve(&candidate.package, &candidate.path, UseNamespace::Type)
                })
                .find(|target| !target.targets.is_empty());
            let Some(mut actual) = actual else {
                continue;
            };
            for candidate in &candidates {
                let exposed = resolver.resolve_with_mode(
                    &candidate.package,
                    &candidate.path,
                    UseNamespace::Type,
                    ResolutionMode::Public,
                );
                if !exposed.targets.is_empty() && exposed.targets == actual.targets {
                    actual.used.extend(exposed.used);
                    break;
                }
            }
            edges
                .entry(relation.from.clone())
                .or_default()
                .extend(actual.used);
        }
    }
    edges
}

#[implements("FR-060-AC-11")]
fn local_path_candidates(module_path: &[String], path: &[String]) -> Vec<Vec<String>> {
    let Some(first) = path.first() else {
        return Vec::new();
    };
    if first == "crate" {
        return vec![path[1..].to_vec()];
    }
    if first == "self" {
        let mut candidate = module_path.to_vec();
        candidate.extend(path[1..].iter().cloned());
        return vec![candidate];
    }
    if first == "super" {
        let mut parent = module_path.to_vec();
        let mut offset = 0;
        while path.get(offset).is_some_and(|segment| segment == "super") {
            parent.pop();
            offset += 1;
        }
        parent.extend(path[offset..].iter().cloned());
        return vec![parent];
    }
    (0..=module_path.len())
        .rev()
        .map(|length| {
            module_path[..length]
                .iter()
                .chain(path.iter())
                .cloned()
                .collect()
        })
        .collect()
}

fn test_only_module_prefixes(sources: &[(Vec<String>, syn::File)]) -> BTreeSet<Vec<String>> {
    struct Modules {
        module_path: Vec<String>,
        test_only: BTreeSet<Vec<String>>,
    }
    impl<'ast> Visit<'ast> for Modules {
        fn visit_item_mod(&mut self, item: &'ast ItemMod) {
            self.module_path.push(item.ident.to_string());
            if crate::walk::has_cfg_test(&item.attrs) {
                self.test_only.insert(self.module_path.clone());
            } else if let Some((_, items)) = &item.content {
                for child in items {
                    self.visit_item(child);
                }
            }
            self.module_path.pop();
        }
    }

    let mut test_only = BTreeSet::new();
    for (module_path, syntax) in sources {
        let mut modules = Modules {
            module_path: module_path.clone(),
            test_only: BTreeSet::new(),
        };
        modules.visit_file(syntax);
        test_only.extend(modules.test_only);
    }
    test_only
}

/// Serialized enum variants can be used by a manual wire adapter that serializes
/// a separate public record, so associate enum matches inside serializable impls.
#[implements("FR-060-AC-11")]
fn wire_enum_names(
    sources: &[(Vec<String>, syn::File)],
    test_only_modules: &BTreeSet<Vec<String>>,
) -> BTreeSet<String> {
    struct WireTypes {
        enums: BTreeSet<String>,
        serialized: BTreeSet<String>,
        aliases: BTreeMap<String, String>,
        module: Vec<String>,
    }
    impl<'ast> Visit<'ast> for WireTypes {
        fn visit_item(&mut self, item: &'ast Item) {
            if item_attributes(item).is_some_and(crate::walk::has_cfg_test) {
                return;
            }
            syn::visit::visit_item(self, item);
        }

        fn visit_item_enum(&mut self, item: &'ast syn::ItemEnum) {
            let mut path = self.module.clone();
            path.push(item.ident.to_string());
            self.enums.insert(path.join("::"));
            if derives_serde_codec(&item.attrs) {
                self.serialized.insert(path.join("::"));
            }
            syn::visit::visit_item_enum(self, item);
        }

        fn visit_item_struct(&mut self, item: &'ast syn::ItemStruct) {
            if derives_serde_codec(&item.attrs) {
                let mut path = self.module.clone();
                path.push(item.ident.to_string());
                self.serialized.insert(path.join("::"));
            }
            syn::visit::visit_item_struct(self, item);
        }

        fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
            if let Some((_, items)) = &item.content {
                self.module.push(item.ident.to_string());
                for item in items {
                    self.visit_item(item);
                }
                self.module.pop();
            }
        }

        fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
            if item.trait_.as_ref().is_some_and(|(_, path, _)| {
                path.segments.last().is_some_and(|segment| {
                    matches!(
                        segment.ident.to_string().as_str(),
                        "Serialize" | "Deserialize" | "WireEncode" | "WireDecode"
                    )
                })
            }) {
                if let syn::Type::Path(ty) = item.self_ty.as_ref() {
                    let segments = ty
                        .path
                        .segments
                        .iter()
                        .map(|segment| segment.ident.to_string())
                        .collect::<Vec<_>>();
                    if segments.len() == 1 {
                        if let Some(alias) = self.aliases.get(&wire_alias_key(
                            &self.module,
                            segments.first().expect("single segment exists"),
                        )) {
                            self.serialized.insert(alias.clone());
                        } else {
                            self.serialized
                                .extend(resolved_module_paths(&self.module, &segments));
                        }
                    } else {
                        self.serialized
                            .extend(resolved_module_paths(&self.module, &segments));
                    }
                }
            }
            syn::visit::visit_item_impl(self, item);
        }
    }

    struct EnumUses {
        serialized_owners: BTreeSet<String>,
        enum_names: BTreeSet<String>,
        aliases: BTreeMap<String, String>,
        owner: Option<String>,
        names: BTreeSet<String>,
        module: Vec<String>,
    }
    impl<'ast> Visit<'ast> for EnumUses {
        fn visit_item(&mut self, item: &'ast Item) {
            if item_attributes(item).is_some_and(crate::walk::has_cfg_test) {
                return;
            }
            syn::visit::visit_item(self, item);
        }

        fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
            let prior = self.owner.clone();
            self.owner = match item.self_ty.as_ref() {
                syn::Type::Path(ty) => {
                    let segments = ty
                        .path
                        .segments
                        .iter()
                        .map(|segment| segment.ident.to_string())
                        .collect::<Vec<_>>();
                    let candidates = if segments.len() == 1 {
                        let alias = self.aliases.get(&wire_alias_key(
                            &self.module,
                            segments.first().expect("single segment exists"),
                        ));
                        alias.cloned().map_or_else(
                            || resolved_module_paths(&self.module, &segments),
                            |alias| vec![alias],
                        )
                    } else {
                        resolved_module_paths(&self.module, &segments)
                    };
                    candidates
                        .into_iter()
                        .find(|path| self.serialized_owners.contains(path))
                }
                _ => None,
            };
            if let Some(owner) = &self.owner {
                self.names.insert(owner.clone());
            }
            syn::visit::visit_item_impl(self, item);
            self.owner = prior;
        }

        fn visit_path(&mut self, path: &'ast syn::Path) {
            if self.owner.is_some() && path.segments.len() >= 2 {
                let mut segments = path.segments.iter().rev();
                let variant = segments.next().map(|segment| segment.ident.to_string());
                let enum_name = segments.next().map(|segment| segment.ident.to_string());
                if variant
                    .as_deref()
                    .is_some_and(|name| name.chars().next().is_some_and(char::is_uppercase))
                {
                    if let Some(enum_name) = enum_name.filter(|name| {
                        name == "Self" || name.chars().next().is_some_and(char::is_uppercase)
                    }) {
                        if enum_name == "Self" {
                            if let Some(owner) = &self.owner {
                                self.names.insert(owner.clone());
                            }
                        } else {
                            let prefix = path
                                .segments
                                .iter()
                                .take(path.segments.len() - 2)
                                .map(|segment| segment.ident.to_string())
                                .collect::<Vec<_>>();
                            let mut enum_path = prefix;
                            enum_path.push(enum_name);
                            let candidates = if enum_path.len() == 1 {
                                let alias = self.aliases.get(&wire_alias_key(
                                    &self.module,
                                    enum_path.first().expect("single enum segment exists"),
                                ));
                                alias.cloned().map_or_else(
                                    || resolved_module_paths(&self.module, &enum_path),
                                    |alias| vec![alias],
                                )
                            } else {
                                resolved_module_paths(&self.module, &enum_path)
                            };
                            self.names.extend(
                                candidates
                                    .into_iter()
                                    .filter(|candidate| self.enum_names.contains(candidate)),
                            );
                        }
                    }
                }
            }
            syn::visit::visit_path(self, path);
        }

        fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
            if let Some((_, items)) = &item.content {
                self.module.push(item.ident.to_string());
                for item in items {
                    self.visit_item(item);
                }
                self.module.pop();
            }
        }
    }

    let mut enums = BTreeSet::new();
    let mut serialized = BTreeSet::new();
    for (module, file) in sources {
        if test_only_modules
            .iter()
            .any(|prefix| module.starts_with(prefix))
        {
            continue;
        }
        let aliases = wire_type_aliases(module, file);
        let mut types = WireTypes {
            enums: BTreeSet::new(),
            serialized: BTreeSet::new(),
            aliases,
            module: module.clone(),
        };
        types.visit_file(file);
        enums.extend(types.enums);
        serialized.extend(types.serialized);
    }
    let mut names: BTreeSet<_> = enums.intersection(&serialized).cloned().collect();
    for (module, file) in sources {
        if test_only_modules
            .iter()
            .any(|prefix| module.starts_with(prefix))
        {
            continue;
        }
        let mut uses = EnumUses {
            serialized_owners: serialized.clone(),
            enum_names: enums.clone(),
            aliases: wire_type_aliases(module, file),
            owner: None,
            names: BTreeSet::new(),
            module: module.clone(),
        };
        uses.visit_file(file);
        names.extend(uses.names);
    }
    names
}

fn wire_alias_key(module: &[String], alias: &str) -> String {
    format!("{}::{alias}", module.join("::"))
}

fn wire_type_aliases(module: &[String], file: &syn::File) -> BTreeMap<String, String> {
    struct Aliases {
        module: Vec<String>,
        aliases: BTreeMap<String, String>,
    }
    impl<'ast> Visit<'ast> for Aliases {
        fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
            let mut entries = Vec::new();
            flatten_use(&item.tree, Vec::new(), &mut entries);
            for (path, alias, glob) in entries {
                if glob || path.is_empty() {
                    continue;
                }
                let name = alias.or_else(|| path.last().cloned());
                if let Some(name) = name {
                    let resolved = normalize_use_path(&self.module, &path);
                    self.aliases
                        .insert(wire_alias_key(&self.module, &name), resolved.join("::"));
                }
            }
            syn::visit::visit_item_use(self, item);
        }

        fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
            if let Some((_, items)) = &item.content {
                self.module.push(item.ident.to_string());
                for item in items {
                    self.visit_item(item);
                }
                self.module.pop();
            }
        }
    }
    let mut visitor = Aliases {
        module: module.to_vec(),
        aliases: BTreeMap::new(),
    };
    visitor.visit_file(file);
    visitor.aliases
}

fn resolved_module_paths(module: &[String], segments: &[String]) -> Vec<String> {
    let Some((name, prefix)) = segments.split_last() else {
        return Vec::new();
    };
    let mut candidates = BTreeSet::new();
    if prefix.is_empty() {
        let mut path = module.to_vec();
        path.push(name.clone());
        candidates.insert(path.join("::"));
        return candidates.into_iter().collect();
    }

    let mut relative = module.to_vec();
    let mut rest = prefix;
    match rest.first().map(String::as_str) {
        Some("crate") => {
            relative.clear();
            rest = &rest[1..];
        }
        Some("self") => rest = &rest[1..],
        Some("super") => {
            while rest.first().is_some_and(|part| part == "super") {
                relative.pop();
                rest = &rest[1..];
            }
        }
        _ => {}
    }
    relative.extend(rest.iter().cloned());
    relative.push(name.clone());
    candidates.insert(relative.join("::"));

    candidates.into_iter().collect()
}

fn module_path(source_root: &Path, path: &Path) -> Vec<String> {
    let relative = path.strip_prefix(source_root).unwrap_or(path);
    let mut segments: Vec<String> = relative
        .parent()
        .into_iter()
        .flat_map(Path::components)
        .filter_map(|part| part.as_os_str().to_str().map(str::to_owned))
        .collect();
    let file_name = relative.file_name().and_then(std::ffi::OsStr::to_str);
    if !matches!(file_name, Some("lib.rs" | "main.rs" | "mod.rs")) {
        if let Some(stem) = relative.file_stem().and_then(std::ffi::OsStr::to_str) {
            segments.push(stem.to_owned());
        }
    }
    segments
}

#[implements("FR-060-AC-11")]
fn resolve_reexports(
    packages: &[Package],
    reexports: &[Reexport],
    items: &mut BTreeMap<ApiKey, ApiItem>,
    caller_aliases: &mut ItemIndex,
    resolver: &WorkspaceResolver<'_>,
) {
    let reexports: Vec<_> = reexports
        .iter()
        .filter(|export| export.public)
        .cloned()
        .collect();
    let mut routes = ReexportRoutes::new();
    let mut resolved = BTreeSet::new();
    while resolve_reexports_pass(
        packages,
        &reexports,
        items,
        caller_aliases,
        &mut routes,
        &mut resolved,
        resolver,
    ) {}

    // An unresolved glob declares no item of its own. Named declarations are
    // inventoried only after all their possible workspace targets are known.
    for (index, reexport) in reexports.iter().enumerate() {
        if resolved.contains(&index) || reexport.glob {
            continue;
        }
        let Some(package) = packages
            .iter()
            .find(|package| package.name == reexport.package)
        else {
            continue;
        };
        if reexport
            .source
            .first()
            .is_some_and(|name| package.dependencies.contains_key(name))
        {
            continue;
        }
        let mut exported = reexport.module.clone();
        if let Some(name) = reexport.alias.as_ref().or_else(|| reexport.source.last()) {
            exported.push(name.clone());
            insert_reexport(items, reexport, exported, None);
        }
    }
    let known: BTreeSet<_> = items.keys().cloned().collect();
    items.retain(|key, item| {
        if item.key.kind != "reexport" {
            return true;
        }
        let visible = resolver
            .public_binding(&item.key.package, &item.path)
            .targets;
        if item
            .alias_of
            .as_ref()
            .is_some_and(|target| !visible.contains(target))
        {
            return false;
        }
        if item.alias_of.is_none() {
            item.alias_of = visible
                .iter()
                .find(|target| *target != key && known.contains(*target))
                .cloned();
        }
        let targets = caller_aliases
            .entry((item.key.package.clone(), item.key.path.clone()))
            .or_default();
        for target in visible
            .into_iter()
            .filter(|target| known.contains(target) && target != key)
        {
            if !targets.contains(&target) {
                targets.push(target);
            }
        }
        true
    });
    caller_aliases.retain(|(package, path), targets| {
        let path: Vec<_> = path.split("::").map(str::to_owned).collect();
        let visible = resolver.public_binding(package, &path).targets;
        targets.retain(|target| visible.contains(target));
        !targets.is_empty()
    });
}

#[implements("FR-060-AC-11")]
fn resolve_reexports_pass(
    packages: &[Package],
    reexports: &[Reexport],
    items: &mut BTreeMap<ApiKey, ApiItem>,
    caller_aliases: &mut ItemIndex,
    routes: &mut ReexportRoutes,
    resolved: &mut BTreeSet<usize>,
    resolver: &WorkspaceResolver<'_>,
) -> bool {
    let packages_by_name: BTreeMap<_, _> = packages
        .iter()
        .map(|package| (package.name.as_str(), package))
        .collect();
    let mut changed = false;
    for (index, reexport) in reexports.iter().enumerate() {
        let Some(package) = packages_by_name.get(reexport.package.as_str()) else {
            continue;
        };
        let dependency = reexport
            .source
            .first()
            .and_then(|name| package.dependencies.get(name));
        let (target_package, mut target) = match dependency {
            Some(package) => (package.as_str(), reexport.source[1..].to_vec()),
            None => (
                package.name.as_str(),
                normalize_use_path(&reexport.module, &reexport.source),
            ),
        };
        let mut candidates = reexport_candidates(
            items,
            caller_aliases,
            routes,
            target_package,
            &target,
            reexport.glob,
        );
        let mut relative = false;
        if candidates.is_empty() && dependency.is_none() && !reexport.module.is_empty() {
            target = reexport.module.clone();
            target.extend(reexport.source.iter().cloned());
            candidates = reexport_candidates(
                items,
                caller_aliases,
                routes,
                target_package,
                &target,
                reexport.glob,
            );
            relative = true;
        }
        if candidates.is_empty() {
            candidates = resolved_reexport_candidates(
                items,
                caller_aliases,
                routes,
                resolver,
                reexport,
                &target,
            );
        }
        if !candidates.is_empty() {
            resolved.insert(index);
        }
        let source = (target_package.to_owned(), target.clone());
        for candidate in candidates {
            if candidate.sources.contains(&source) {
                continue;
            }
            let mut exported = reexport.module.clone();
            if reexport.glob {
                exported.extend(candidate.item.path[target.len()..].iter().cloned());
            } else {
                let Some(name) = reexport.alias.as_ref().or_else(|| target.last()) else {
                    continue;
                };
                exported.push(name.clone());
                exported.extend(candidate.item.path[target.len()..].iter().cloned());
            }
            let mut sources = candidate.sources;
            sources.insert(source.clone());
            if !insert_reexport_route(
                routes,
                &reexport.package,
                &exported,
                &candidate.item.key,
                sources,
            ) {
                continue;
            }
            changed = true;
            if dependency.is_none() && !relative && candidate.reportable {
                insert_reexport(items, reexport, exported, Some(candidate.item.key));
            } else {
                insert_caller_alias(
                    caller_aliases,
                    &reexport.package,
                    exported,
                    candidate.item.key,
                );
            }
        }
    }
    changed
}

#[implements("FR-060-AC-11")]
fn resolved_reexport_candidates(
    items: &BTreeMap<ApiKey, ApiItem>,
    aliases: &ItemIndex,
    routes: &ReexportRoutes,
    resolver: &WorkspaceResolver<'_>,
    export: &Reexport,
    path: &[String],
) -> Vec<ReexportCandidate> {
    let namespace = if export.glob {
        UseNamespace::Type
    } else {
        UseNamespace::Any
    };
    let resolved = resolver.source(export, namespace, ResolutionMode::Internal);
    let mut candidates = Vec::new();
    for target in resolved.targets {
        if target.kind == "reexport" {
            continue;
        }
        let canonical: Vec<_> = if target.path.is_empty() {
            Vec::new()
        } else {
            target.path.split("::").map(str::to_owned).collect()
        };
        for mut candidate in reexport_candidates(
            items,
            aliases,
            routes,
            &target.package,
            &canonical,
            export.glob,
        ) {
            if candidate.item.path == canonical && candidate.item.key != target {
                continue;
            }
            if candidate.item.path.len() > canonical.len()
                && !matches!(
                    target.kind.as_str(),
                    "module" | "struct" | "enum" | "union" | "trait" | "type" | "variant"
                )
            {
                continue;
            }
            let mut exposed = path.to_vec();
            exposed.extend(candidate.item.path[canonical.len()..].iter().cloned());
            candidate.item.path = exposed;
            candidate.reportable &= target.package == export.package;
            candidates.push(candidate);
        }
    }
    candidates
}

#[implements("FR-060-AC-11")]
fn insert_reexport_route(
    routes: &mut ReexportRoutes,
    package: &str,
    path: &[String],
    target: &ApiKey,
    sources: ReexportRoute,
) -> bool {
    let alternatives = routes
        .entry((package.to_owned(), path.join("::"), target.clone()))
        .or_default();
    if alternatives.iter().any(|route| route.is_subset(&sources)) {
        return false;
    }
    alternatives.retain(|route| !sources.is_subset(route));
    alternatives.insert(sources)
}

#[implements("FR-060-AC-11")]
fn reexport_candidates(
    items: &BTreeMap<ApiKey, ApiItem>,
    caller_aliases: &ItemIndex,
    routes: &ReexportRoutes,
    package: &str,
    target: &[String],
    glob: bool,
) -> Vec<ReexportCandidate> {
    let matches_path =
        |path: &[String]| path.starts_with(target) && (!glob || path.len() > target.len());
    let mut candidates = BTreeMap::<(ApiKey, Vec<String>, ReexportRoute), ReexportCandidate>::new();
    let package_start = ApiKey {
        package: package.to_owned(),
        kind: String::new(),
        path: String::new(),
    };
    for (_, item) in items
        .range(package_start..)
        .take_while(|(key, _)| key.package == package)
        .filter(|(_, item)| matches_path(&item.path))
    {
        if item.key.kind == "reexport" {
            if let Some(target) = item.alias_of.as_ref().and_then(|key| items.get(key)) {
                add_reexport_candidates(&mut candidates, routes, package, &item.path, target);
            }
        } else {
            let sources = ReexportRoute::new();
            candidates.insert(
                (item.key.clone(), item.path.clone(), sources.clone()),
                ReexportCandidate {
                    item: item.clone(),
                    reportable: true,
                    sources,
                },
            );
        }
    }
    for ((_, alias_path), targets) in caller_aliases
        .range((package.to_owned(), String::new())..)
        .take_while(|((alias_package, _), _)| alias_package == package)
    {
        let path: Vec<String> = alias_path.split("::").map(str::to_owned).collect();
        if !matches_path(&path) {
            continue;
        }
        for target in targets {
            if let Some(item) = items.get(target) {
                add_reexport_candidates(&mut candidates, routes, package, &path, item);
            }
        }
    }
    candidates.into_values().collect()
}

#[implements("FR-060-AC-11")]
fn add_reexport_candidates(
    candidates: &mut BTreeMap<(ApiKey, Vec<String>, ReexportRoute), ReexportCandidate>,
    routes: &ReexportRoutes,
    package: &str,
    path: &[String],
    target: &ApiItem,
) {
    let Some(alternatives) = routes.get(&(package.to_owned(), path.join("::"), target.key.clone()))
    else {
        return;
    };
    for sources in alternatives {
        let mut item = target.clone();
        item.path = path.to_vec();
        candidates
            .entry((item.key.clone(), item.path.clone(), sources.clone()))
            .or_insert(ReexportCandidate {
                item,
                reportable: false,
                sources: sources.clone(),
            });
    }
}

#[implements("FR-060-AC-11")]
fn insert_caller_alias(aliases: &mut ItemIndex, package: &str, path: Vec<String>, target: ApiKey) {
    let targets = aliases
        .entry((package.to_owned(), path.join("::")))
        .or_default();
    if !targets.contains(&target) {
        targets.push(target);
    }
}

#[implements("FR-060-AC-11")]
fn insert_reexport(
    items: &mut BTreeMap<ApiKey, ApiItem>,
    reexport: &Reexport,
    path: Vec<String>,
    alias_of: Option<ApiKey>,
) {
    let key = ApiKey {
        package: reexport.package.clone(),
        kind: "reexport".to_owned(),
        path: path.join("::"),
    };
    let test_support = reexport.test_support
        || alias_of
            .as_ref()
            .and_then(|target| items.get(target))
            .is_some_and(|target| target.test_support);
    items.entry(key.clone()).or_insert(ApiItem {
        key,
        path,
        test_support,
        alias_of,
        namespaces: BindingNamespaces::ALL,
        resolution: reexport.resolution,
    });
}

fn normalize_use_path(module: &[String], source: &[String]) -> Vec<String> {
    let mut path = Vec::new();
    let mut rest = source;
    match rest.first().map(String::as_str) {
        Some("crate") => rest = &rest[1..],
        Some("self") => {
            path.extend(module.iter().cloned());
            rest = &rest[1..];
        }
        Some("super") => {
            path.extend(module.iter().cloned());
            while rest.first().is_some_and(|part| part == "super") {
                path.pop();
                rest = &rest[1..];
            }
        }
        _ => {}
    }
    path.extend(rest.iter().cloned());
    path
}

struct ExportCollector<'a> {
    package: &'a str,
    resolution: bool,
    modules: &'a mut ModuleIndex,
    module_path: Vec<String>,
    test_support: bool,
    items: &'a mut BTreeMap<ApiKey, ApiItem>,
    pending_reachability: &'a mut Vec<PendingReachability>,
    pending_value_types: &'a mut Vec<PendingValueType>,
    dependencies: &'a BTreeMap<String, String>,
    generic_types: Vec<BTreeSet<String>>,
    type_scopes: Vec<TypeScope>,
    reexports: &'a mut Vec<Reexport>,
    support_modules: &'a mut Vec<Vec<String>>,
    unsupported_macro_forms: &'a mut Vec<String>,
    wire_enum_names: &'a BTreeSet<String>,
    wire_variants: &'a mut BTreeSet<ApiKey>,
}

#[implements("FR-060-AC-11")]
fn generic_type_names(generics: &syn::Generics) -> BTreeSet<String> {
    generics
        .type_params()
        .map(|parameter| parameter.ident.to_string())
        .collect()
}

#[implements("FR-060-AC-11")]
fn derives_serde_codec(attributes: &[Attribute]) -> bool {
    attributes.iter().any(|attribute| {
        attribute.path().is_ident("derive")
            && attribute
                .parse_args_with(
                    syn::punctuated::Punctuated::<syn::Path, syn::Token![,]>::parse_terminated,
                )
                .is_ok_and(|paths| {
                    paths.iter().any(|path| {
                        path.segments.last().is_some_and(|segment| {
                            matches!(
                                segment.ident.to_string().as_str(),
                                "Serialize" | "Deserialize"
                            )
                        })
                    })
                })
    })
}

impl ExportCollector<'_> {
    #[implements("FR-060-AC-11")]
    fn enter_generics(&mut self, generics: &syn::Generics) {
        self.generic_types.push(generic_type_names(generics));
    }
    #[implements("FR-060-AC-11")]
    fn set_namespaces(&mut self, path: &[String], kind: &str, namespaces: BindingNamespaces) {
        let key = ApiKey {
            package: self.package.to_owned(),
            kind: kind.to_owned(),
            path: path.join("::"),
        };
        if let Some(item) = self
            .items
            .get_mut(&key)
            .filter(|item| self.resolution || !item.resolution)
        {
            item.namespaces = namespaces;
        }
    }

    fn add(&mut self, path: Vec<String>, kind: &str, test_support: bool) {
        let key = ApiKey {
            package: self.package.to_owned(),
            kind: kind.to_owned(),
            path: path.join("::"),
        };
        self.items
            .entry(key.clone())
            .and_modify(|item| {
                if self.resolution {
                    item.resolution = true;
                    item.test_support = test_support;
                }
            })
            .or_insert(ApiItem {
                key,
                path,
                test_support,
                alias_of: None,
                namespaces: BindingNamespaces::for_kind(kind),
                resolution: self.resolution,
            });
    }

    fn item_path(&self, name: &str) -> Vec<String> {
        let mut path = self.module_path.clone();
        path.push(name.to_owned());
        path
    }

    #[implements("FR-060-AC-11")]
    fn relate_type(&mut self, from: ApiKey, ty: &syn::Type) {
        if from.kind == "field" {
            self.relate_value_type(from.clone(), ty);
        }
        let mut paths = TypePathCollector::default();
        paths.visit_type(ty);
        let targets = paths
            .paths
            .into_iter()
            .map(|path| self.resolve_type_path(&path))
            .filter(|references| !references.is_empty())
            .collect::<Vec<_>>();
        if !targets.is_empty() {
            if from.kind == "field" {
                if let Some((owner, _)) = from.path.rsplit_once("::") {
                    for kind in ["struct", "union"] {
                        let key = ApiKey {
                            package: from.package.clone(),
                            kind: kind.to_owned(),
                            path: owner.to_owned(),
                        };
                        if self.items.contains_key(&key) {
                            self.pending_reachability.push(PendingReachability {
                                from: key,
                                target_candidates: targets.clone(),
                            });
                        }
                    }
                }
            }
            self.pending_reachability.push(PendingReachability {
                from,
                target_candidates: targets,
            });
        }
    }

    #[implements("FR-060-AC-11")]
    fn relate_signature(&mut self, function: ApiKey, signature: &syn::Signature) {
        self.enter_generics(&signature.generics);
        for input in &signature.inputs {
            if let syn::FnArg::Typed(argument) = input {
                if !crate::walk::has_cfg_test(&argument.attrs) {
                    self.relate_type(function.clone(), &argument.ty);
                }
            }
        }
        if let syn::ReturnType::Type(_, ty) = &signature.output {
            self.relate_type(function.clone(), ty);
            self.relate_value_type(function, ty);
        }
        self.generic_types.pop();
    }

    #[implements("FR-060-AC-11")]
    fn relate_value_type(&mut self, function: ApiKey, ty: &syn::Type) {
        let mut wrappers = Vec::new();
        let mut current = ty;
        let candidates = loop {
            let stripped = strip_type(current);
            if let syn::Type::Slice(slice) = stripped {
                wrappers.push((Vec::new(), ShapeWrapper::Sequence));
                current = &slice.elem;
                continue;
            }
            if let syn::Type::Array(array) = stripped {
                wrappers.push((Vec::new(), ShapeWrapper::Sequence));
                current = &array.elem;
                continue;
            }
            let Some(path) = outer_type_path(current) else {
                if wrappers.is_empty() {
                    return;
                }
                break Vec::new();
            };
            let segments = path
                .path
                .segments
                .iter()
                .map(|segment| segment.ident.to_string())
                .collect::<Vec<_>>();
            let candidates = self.resolve_type_path(&segments);
            match std_wrapper_argument(path) {
                Some(argument) if standard_path_unshadowed(path, &self.type_scopes) => {
                    wrappers.push((candidates, ShapeWrapper::Optional));
                    current = argument;
                }
                _ => match vec_argument(path) {
                    Some(argument) if standard_path_unshadowed(path, &self.type_scopes) => {
                        wrappers.push((candidates, ShapeWrapper::Sequence));
                        current = argument;
                    }
                    _ => break candidates,
                },
            }
        };
        self.pending_value_types.push(PendingValueType {
            function,
            wrappers,
            candidates,
        });
    }

    #[implements("FR-060-AC-11")]
    fn resolve_type_path(&self, path: &[String]) -> Vec<Reference> {
        let Some(first) = path.first() else {
            return Vec::new();
        };
        if self
            .generic_types
            .iter()
            .rev()
            .any(|scope| scope.contains(first))
        {
            return Vec::new();
        }
        if let Some(package) = self.dependencies.get(first) {
            return vec![Reference {
                package: package.clone(),
                path: path[1..].to_vec(),
                glob: false,
            }];
        }
        local_path_candidates(&self.module_path, path)
            .into_iter()
            .map(|path| Reference {
                package: self.package.to_owned(),
                path,
                glob: false,
            })
            .collect()
    }

    #[implements("FR-060-AC-11")]
    fn visit_module(&mut self, module: &ItemMod) {
        if crate::walk::has_cfg_test(&module.attrs) {
            return;
        }
        let module_path = self.item_path(&module.ident.to_string());
        if self.resolution {
            self.modules
                .insert((self.package.to_owned(), module_path.clone()));
        }
        if has_test_support(&module.attrs) {
            self.support_modules.push(module_path.clone());
        }
        if is_public(&module.vis) {
            self.add(
                module_path,
                "module",
                self.test_support || has_test_support(&module.attrs),
            );
        }
        let Some((_, items)) = &module.content else {
            return;
        };
        let prior_support = self.test_support;
        self.test_support |= has_test_support(&module.attrs);
        self.module_path.push(module.ident.to_string());
        self.type_scopes.push(TypeScope::from_items(true, items));
        for item in items {
            self.visit_item(item);
        }
        self.type_scopes.pop();
        self.module_path.pop();
        self.test_support = prior_support;
    }
}

/// The payload type of an `Option<T>` or `Result<T, E>` path, by name. Whether
/// the path really is the std wrapper is decided where it is resolved.
#[implements("FR-060-AC-11")]
fn std_wrapper_argument(path: &syn::TypePath) -> Option<&syn::Type> {
    let segment = path.path.segments.last()?;
    if !matches!(logical_name(&segment.ident).as_str(), "Option" | "Result") {
        return None;
    }
    let syn::PathArguments::AngleBracketed(arguments) = &segment.arguments else {
        return None;
    };
    arguments.args.iter().find_map(|argument| match argument {
        syn::GenericArgument::Type(ty) => Some(ty),
        _ => None,
    })
}

fn outer_type_path(ty: &syn::Type) -> Option<&syn::TypePath> {
    match ty {
        syn::Type::Path(path) if path.qself.is_none() => Some(path),
        syn::Type::Reference(reference) => outer_type_path(&reference.elem),
        syn::Type::Paren(paren) => outer_type_path(&paren.elem),
        syn::Type::Group(group) => outer_type_path(&group.elem),
        _ => None,
    }
}

fn strip_type(mut ty: &syn::Type) -> &syn::Type {
    loop {
        ty = match ty {
            syn::Type::Reference(value) => &value.elem,
            syn::Type::Paren(value) => &value.elem,
            syn::Type::Group(value) => &value.elem,
            _ => return ty,
        };
    }
}

#[implements("FR-060-AC-11")]
fn vec_argument(path: &syn::TypePath) -> Option<&syn::Type> {
    let names: Vec<_> = path
        .path
        .segments
        .iter()
        .map(|segment| logical_name(&segment.ident))
        .collect();
    if !matches!(names.as_slice(), [name] if name == "Vec")
        && !matches!(names.as_slice(), [root, module, name] if matches!(root.as_str(), "std" | "alloc") && module == "vec" && name == "Vec")
    {
        return None;
    }
    let syn::PathArguments::AngleBracketed(arguments) = &path.path.segments.last()?.arguments
    else {
        return None;
    };
    arguments.args.iter().find_map(|argument| {
        if let syn::GenericArgument::Type(ty) = argument {
            Some(ty)
        } else {
            None
        }
    })
}

#[derive(Default)]
struct TypePathCollector {
    paths: Vec<Vec<String>>,
}

impl<'ast> Visit<'ast> for TypePathCollector {
    fn visit_type_path(&mut self, ty: &'ast syn::TypePath) {
        if ty.qself.is_none() {
            self.paths.push(
                ty.path
                    .segments
                    .iter()
                    .map(|segment| segment.ident.to_string())
                    .collect(),
            );
        }
        syn::visit::visit_type_path(self, ty);
    }
}

impl<'ast> Visit<'ast> for ExportCollector<'_> {
    #[implements("FR-060-AC-10", "FR-060-AC-11")]
    fn visit_item(&mut self, item: &'ast Item) {
        if item_attributes(item).is_some_and(|attributes| {
            crate::walk::has_cfg_test(attributes)
                || attributes
                    .iter()
                    .any(|attribute| attribute.path().is_ident("test"))
        }) {
            return;
        }
        syn::visit::visit_item(self, item);
    }

    fn visit_item_mod(&mut self, item: &'ast ItemMod) {
        self.visit_module(item);
    }

    #[implements("FR-060-AC-11")]
    fn visit_block(&mut self, _block: &'ast syn::Block) {}

    #[implements("FR-060-AC-11")]
    fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
        if is_public(&item.vis) {
            let function_path = self.item_path(&item.sig.ident.to_string());
            self.add(
                function_path.clone(),
                "function",
                self.test_support || has_test_support(&item.attrs),
            );
            self.relate_signature(
                ApiKey {
                    package: self.package.to_owned(),
                    kind: "function".to_owned(),
                    path: function_path.join("::"),
                },
                &item.sig,
            );
        }
        syn::visit::visit_item_fn(self, item);
    }

    #[implements("FR-060-AC-11")]
    fn visit_item_struct(&mut self, item: &'ast syn::ItemStruct) {
        self.enter_generics(&item.generics);
        if is_public(&item.vis) {
            let type_path = self.item_path(&item.ident.to_string());
            let support = self.test_support || has_test_support(&item.attrs);
            self.add(type_path.clone(), "struct", support);
            self.set_namespaces(
                &type_path,
                "struct",
                if matches!(item.fields, syn::Fields::Named(_)) {
                    BindingNamespaces::TYPE
                } else {
                    BindingNamespaces::TYPE_AND_VALUE
                },
            );
            for (index, field) in item.fields.iter().enumerate() {
                if is_public(&field.vis) && !crate::walk::has_cfg_test(&field.attrs) {
                    let mut path = type_path.clone();
                    let name = field
                        .ident
                        .as_ref()
                        .map(ToString::to_string)
                        .unwrap_or_else(|| index.to_string());
                    path.push(name);
                    self.add(path, "field", support || has_test_support(&field.attrs));
                    let field_path = type_path
                        .iter()
                        .cloned()
                        .chain(std::iter::once(
                            field
                                .ident
                                .as_ref()
                                .map(ToString::to_string)
                                .unwrap_or_else(|| index.to_string()),
                        ))
                        .collect::<Vec<_>>();
                    let field_key = ApiKey {
                        package: self.package.to_owned(),
                        kind: "field".to_owned(),
                        path: field_path.join("::"),
                    };
                    self.relate_type(field_key, &field.ty);
                }
            }
        }
        syn::visit::visit_item_struct(self, item);
        self.generic_types.pop();
    }

    #[implements("FR-060-AC-11")]
    fn visit_item_enum(&mut self, item: &'ast syn::ItemEnum) {
        self.enter_generics(&item.generics);
        if is_public(&item.vis) {
            let type_path = self.item_path(&item.ident.to_string());
            let support = self.test_support || has_test_support(&item.attrs);
            self.add(type_path.clone(), "enum", support);
            let wire = derives_serde_codec(&item.attrs)
                || self.wire_enum_names.contains(&type_path.join("::"));
            for variant in &item.variants {
                if crate::walk::has_cfg_test(&variant.attrs) {
                    continue;
                }
                let mut path = type_path.clone();
                path.push(variant.ident.to_string());
                self.add(path.clone(), "variant", support);
                self.set_namespaces(
                    &path,
                    "variant",
                    if matches!(variant.fields, syn::Fields::Named(_)) {
                        BindingNamespaces::TYPE
                    } else {
                        BindingNamespaces::TYPE_AND_VALUE
                    },
                );
                if wire {
                    self.wire_variants.insert(ApiKey {
                        package: self.package.to_owned(),
                        kind: "variant".to_owned(),
                        path: path.join("::"),
                    });
                }
                for (index, field) in variant.fields.iter().enumerate() {
                    if !crate::walk::has_cfg_test(&field.attrs) {
                        let member = field
                            .ident
                            .as_ref()
                            .map(ToString::to_string)
                            .unwrap_or_else(|| index.to_string());
                        self.relate_value_type(
                            ApiKey {
                                package: self.package.to_owned(),
                                kind: "field".to_owned(),
                                path: format!(
                                    "{}::{}::{member}",
                                    type_path.join("::"),
                                    variant.ident
                                ),
                            },
                            &field.ty,
                        );
                        self.relate_type(
                            ApiKey {
                                package: self.package.to_owned(),
                                kind: "enum".to_owned(),
                                path: type_path.join("::"),
                            },
                            &field.ty,
                        );
                    }
                }
            }
        }
        syn::visit::visit_item_enum(self, item);
        self.generic_types.pop();
    }

    #[implements("FR-060-AC-11")]
    fn visit_item_union(&mut self, item: &'ast syn::ItemUnion) {
        self.enter_generics(&item.generics);
        if is_public(&item.vis) {
            let type_path = self.item_path(&item.ident.to_string());
            let support = self.test_support || has_test_support(&item.attrs);
            self.add(type_path.clone(), "union", support);
            for (index, field) in item.fields.named.iter().enumerate() {
                if is_public(&field.vis) && !crate::walk::has_cfg_test(&field.attrs) {
                    let field_path: Vec<_> = type_path
                        .iter()
                        .cloned()
                        .chain(std::iter::once(
                            field
                                .ident
                                .as_ref()
                                .map(ToString::to_string)
                                .unwrap_or_else(|| index.to_string()),
                        ))
                        .collect();
                    self.add(field_path.clone(), "field", support);
                    let field_key = ApiKey {
                        package: self.package.to_owned(),
                        kind: "field".to_owned(),
                        path: field_path.join("::"),
                    };
                    self.relate_type(field_key, &field.ty);
                }
            }
        }
        syn::visit::visit_item_union(self, item);
        self.generic_types.pop();
    }

    #[implements("FR-060-AC-11")]
    fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
        self.enter_generics(&item.generics);
        if is_public(&item.vis) {
            let trait_path = self.item_path(&item.ident.to_string());
            let support = self.test_support || has_test_support(&item.attrs);
            self.add(trait_path.clone(), "trait", support);
            for member in &item.items {
                let attributes = match member {
                    syn::TraitItem::Const(item) => Some(item.attrs.as_slice()),
                    syn::TraitItem::Fn(item) => Some(item.attrs.as_slice()),
                    syn::TraitItem::Type(item) => Some(item.attrs.as_slice()),
                    syn::TraitItem::Macro(item) => Some(item.attrs.as_slice()),
                    _ => None,
                };
                if attributes.is_some_and(crate::walk::has_cfg_test) {
                    continue;
                }
                let name = match member {
                    syn::TraitItem::Fn(function) => Some(function.sig.ident.to_string()),
                    syn::TraitItem::Const(constant) => Some(constant.ident.to_string()),
                    syn::TraitItem::Type(associated) => Some(associated.ident.to_string()),
                    _ => None,
                };
                if let Some(name) = name {
                    let mut path = trait_path.clone();
                    path.push(name);
                    self.add(path.clone(), "trait-item", support);
                    self.set_namespaces(
                        &path,
                        "trait-item",
                        if matches!(member, syn::TraitItem::Type(_)) {
                            BindingNamespaces::TYPE
                        } else {
                            BindingNamespaces::VALUE
                        },
                    );
                    if let syn::TraitItem::Fn(function) = member {
                        self.relate_signature(
                            ApiKey {
                                package: self.package.to_owned(),
                                kind: "trait-item".to_owned(),
                                path: path.join("::"),
                            },
                            &function.sig,
                        );
                    }
                }
            }
        }
        syn::visit::visit_item_trait(self, item);
        self.generic_types.pop();
    }

    #[implements("FR-060-AC-11")]
    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        self.enter_generics(&item.generics);
        if item.trait_.is_none() {
            let owner = type_path(&item.self_ty).map(|mut path| {
                let mut qualified = self.module_path.clone();
                qualified.append(&mut path);
                qualified
            });
            if let Some(owner) = owner {
                for member in &item.items {
                    if let syn::ImplItem::Fn(function) = member {
                        if is_public(&function.vis) && !crate::walk::has_cfg_test(&function.attrs) {
                            let mut path = owner.clone();
                            path.push(function.sig.ident.to_string());
                            self.add(
                                path.clone(),
                                "method",
                                self.test_support || has_test_support(&function.attrs),
                            );
                            self.relate_signature(
                                ApiKey {
                                    package: self.package.to_owned(),
                                    kind: "method".to_owned(),
                                    path: path.join("::"),
                                },
                                &function.sig,
                            );
                        }
                    }
                }
            }
        }
        syn::visit::visit_item_impl(self, item);
        self.generic_types.pop();
    }

    #[implements("FR-060-AC-11")]
    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        let mut entries = Vec::new();
        flatten_use(&item.tree, Vec::new(), &mut entries);
        for (path, alias, glob) in entries {
            self.reexports.push(Reexport {
                package: self.package.to_owned(),
                module: self.module_path.clone(),
                source: path,
                alias,
                glob,
                test_support: self.test_support || has_test_support(&item.attrs),
                public: is_public(&item.vis),
                resolution: self.resolution,
            });
        }
        syn::visit::visit_item_use(self, item);
    }

    fn visit_item_const(&mut self, item: &'ast syn::ItemConst) {
        if is_public(&item.vis) {
            self.add(
                self.item_path(&item.ident.to_string()),
                "const",
                self.test_support || has_test_support(&item.attrs),
            );
        }
        syn::visit::visit_item_const(self, item);
    }

    fn visit_item_static(&mut self, item: &'ast syn::ItemStatic) {
        if is_public(&item.vis) {
            self.add(
                self.item_path(&item.ident.to_string()),
                "static",
                self.test_support || has_test_support(&item.attrs),
            );
        }
        syn::visit::visit_item_static(self, item);
    }

    fn visit_item_type(&mut self, item: &'ast syn::ItemType) {
        if is_public(&item.vis) {
            self.add(
                self.item_path(&item.ident.to_string()),
                "type",
                self.test_support || has_test_support(&item.attrs),
            );
        }
        syn::visit::visit_item_type(self, item);
    }

    fn visit_item_macro(&mut self, item: &'ast syn::ItemMacro) {
        if item.mac.path.is_ident("test_support_public") {
            match syn::parse2::<TestSupportPublicInput>(item.mac.tokens.clone()) {
                Ok(mut input) => {
                    let support_only = !is_public(&input.fallback_visibility);
                    set_public_visibility(&mut input.item);
                    if support_only {
                        if let Item::Mod(module) = &input.item {
                            let mut path = self.module_path.clone();
                            path.push(module.ident.to_string());
                            self.support_modules.push(path);
                        }
                    }
                    let previous = self.test_support;
                    self.test_support |= support_only;
                    self.visit_item(&input.item);
                    self.test_support = previous;
                }
                Err(_) => self
                    .unsupported_macro_forms
                    .push(self.module_path.join("::")),
            }
        }
        if has_macro_export(&item.attrs) {
            if let Some(name) = &item.ident {
                self.add(vec![name.to_string()], "macro", self.test_support);
            }
        }
        syn::visit::visit_item_macro(self, item);
    }
}

struct TestSupportPublicInput {
    fallback_visibility: Visibility,
    item: Item,
}

impl Parse for TestSupportPublicInput {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let fallback_visibility: Visibility = input.parse()?;
        input.parse::<syn::Token![,]>()?;
        let attributes = Attribute::parse_outer(input)?;
        let mut item: Item = input.parse()?;
        match &mut item {
            Item::Enum(item) => item.attrs.splice(0..0, attributes),
            Item::Fn(item) => item.attrs.splice(0..0, attributes),
            Item::Mod(item) => item.attrs.splice(0..0, attributes),
            Item::Struct(item) => item.attrs.splice(0..0, attributes),
            Item::Trait(item) => item.attrs.splice(0..0, attributes),
            _ => return Err(input.error("unsupported test_support_public item")),
        };
        if input.peek(syn::Token![,]) {
            input.parse::<syn::Token![,]>()?;
        }
        Ok(Self {
            fallback_visibility,
            item,
        })
    }
}

fn set_public_visibility(item: &mut Item) {
    let public: Visibility = syn::parse_quote!(pub);
    match item {
        Item::Enum(item) => item.vis = public,
        Item::Fn(item) => item.vis = public,
        Item::Mod(item) => item.vis = public,
        Item::Struct(item) => item.vis = public,
        Item::Trait(item) => item.vis = public,
        _ => {}
    }
}

fn item_attributes(item: &Item) -> Option<&[Attribute]> {
    match item {
        Item::Const(item) => Some(&item.attrs),
        Item::Enum(item) => Some(&item.attrs),
        Item::Fn(item) => Some(&item.attrs),
        Item::Impl(item) => Some(&item.attrs),
        Item::Macro(item) => Some(&item.attrs),
        Item::Mod(item) => Some(&item.attrs),
        Item::Static(item) => Some(&item.attrs),
        Item::Struct(item) => Some(&item.attrs),
        Item::Trait(item) => Some(&item.attrs),
        Item::TraitAlias(item) => Some(&item.attrs),
        Item::Type(item) => Some(&item.attrs),
        Item::Union(item) => Some(&item.attrs),
        Item::Use(item) => Some(&item.attrs),
        _ => None,
    }
}

fn is_public(visibility: &Visibility) -> bool {
    matches!(visibility, Visibility::Public(_))
}

fn has_test_support(attributes: &[Attribute]) -> bool {
    fn can_be_enabled_without_test_support(meta: &syn::Meta) -> bool {
        match meta {
            syn::Meta::NameValue(value) => {
                !(value.path.is_ident("feature")
                    && matches!(
                        &value.value,
                        syn::Expr::Lit(syn::ExprLit {
                            lit: syn::Lit::Str(feature),
                            ..
                        }) if feature.value() == "test-support"
                    ))
            }
            syn::Meta::List(list) if list.path.is_ident("all") => list
                .parse_args_with(
                    syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
                )
                .is_ok_and(|nested| nested.iter().all(can_be_enabled_without_test_support)),
            syn::Meta::List(list) if list.path.is_ident("any") => list
                .parse_args_with(
                    syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
                )
                .is_ok_and(|nested| {
                    !nested.is_empty() && nested.iter().any(can_be_enabled_without_test_support)
                }),
            syn::Meta::Path(path) if path.is_ident("test") => false,
            // Other cfg values may be true without the test-support feature.
            _ => true,
        }
    }

    attributes.iter().any(|attribute| {
        attribute.path().is_ident("cfg")
            && attribute
                .parse_args_with(
                    syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
                )
                .is_ok_and(|predicates| {
                    predicates.len() == 1
                        && predicates.first().is_some_and(|predicate| {
                            !can_be_enabled_without_test_support(predicate)
                        })
                })
    })
}

fn has_macro_export(attributes: &[Attribute]) -> bool {
    attributes
        .iter()
        .any(|attribute| attribute.path().is_ident("macro_export"))
}

fn flatten_use(
    tree: &UseTree,
    prefix: Vec<String>,
    output: &mut Vec<(Vec<String>, Option<String>, bool)>,
) {
    match tree {
        UseTree::Path(path) => {
            let mut prefix = prefix;
            prefix.push(path.ident.to_string());
            flatten_use(&path.tree, prefix, output);
        }
        UseTree::Name(name) => {
            let mut path = prefix;
            if name.ident != "self" {
                path.push(name.ident.to_string());
            }
            output.push((path, None, false));
        }
        UseTree::Rename(rename) => {
            let mut path = prefix;
            if rename.ident != "self" {
                path.push(rename.ident.to_string());
            }
            output.push((path, Some(rename.rename.to_string()), false));
        }
        UseTree::Glob(_) => output.push((prefix, None, true)),
        UseTree::Group(group) => {
            for tree in &group.items {
                flatten_use(tree, prefix.clone(), output);
            }
        }
    }
}

fn type_path(ty: &syn::Type) -> Option<Vec<String>> {
    let syn::Type::Path(path) = ty else {
        return None;
    };
    Some(
        path.path
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect(),
    )
}

#[implements("FR-060-AC-11")]
fn locally_constructed_variants(
    package: &Package,
    sources: &[(Vec<String>, syn::File)],
    resolver: &WorkspaceResolver<'_>,
) -> BTreeSet<ApiKey> {
    struct Constructors<'a, 'r> {
        package: &'a str,
        resolver: &'a WorkspaceResolver<'r>,
        module: Vec<String>,
        owner: Option<Vec<String>>,
        local_types: Vec<BTreeSet<String>>,
        local_modules: usize,
        units: BTreeSet<ApiKey>,
        constructed: BTreeSet<ApiKey>,
    }
    impl Constructors<'_, '_> {
        #[implements("FR-060-AC-11")]
        fn shadowed(&self, name: &str) -> bool {
            let name = logical_name(name);
            self.local_types.iter().rev().any(|scope| {
                scope.contains(&name)
                    || (scope.contains("*")
                        && !matches!(name.as_str(), "crate" | "self" | "super" | "Self"))
            })
        }

        #[implements("FR-060-AC-11")]
        fn push_generics(&mut self, generics: &syn::Generics) {
            self.local_types.push(
                generics
                    .type_params()
                    .map(|parameter| logical_name(&parameter.ident))
                    .collect(),
            );
        }

        #[implements("FR-060-AC-11")]
        fn record(&mut self, path: &syn::Path, unit_only: bool) {
            let segments: Vec<_> = path
                .segments
                .iter()
                .map(|segment| segment.ident.to_string())
                .collect();
            let mut candidates = Vec::new();
            if segments.first().is_some_and(|first| self.shadowed(first)) {
                return;
            }
            if self.local_modules > 0
                && !matches!(segments.first().map(String::as_str), Some("crate" | "Self"))
            {
                return;
            }
            match segments.first().map(String::as_str) {
                Some("Self") => {
                    if let Some(owner) = &self.owner {
                        let mut target = owner.clone();
                        target.extend(segments[1..].iter().cloned());
                        candidates.push(target);
                    }
                }
                Some("crate" | "self" | "super") => {
                    candidates.push(normalize_use_path(&self.module, &segments))
                }
                _ => {
                    let mut relative = self.module.clone();
                    relative.extend(segments.iter().cloned());
                    candidates.push(relative);
                    candidates.push(segments);
                }
            }
            for candidate in candidates {
                let mut resolved =
                    self.resolver
                        .resolve(self.package, &candidate, UseNamespace::Any);
                if resolved.targets.is_empty() {
                    let logical: Vec<_> = candidate.iter().map(logical_name).collect();
                    if logical != candidate {
                        resolved = self
                            .resolver
                            .resolve(self.package, &logical, UseNamespace::Any);
                    }
                }
                if resolved.targets.is_empty() {
                    continue;
                }
                if resolved.targets.len() == 1 {
                    if let Some(target) = resolved.targets.into_iter().next() {
                        if target.package == self.package
                            && target.kind == "variant"
                            && (!unit_only || self.units.contains(&target))
                        {
                            self.constructed.insert(target);
                        }
                    }
                }
                break;
            }
        }
    }
    impl<'ast> Visit<'ast> for Constructors<'_, '_> {
        #[implements("FR-060-AC-11")]
        fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
            let owner = self.owner.take();
            self.push_generics(&item.sig.generics);
            syn::visit::visit_item_fn(self, item);
            self.local_types.pop();
            self.owner = owner;
        }

        #[implements("FR-060-AC-11")]
        fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
            self.push_generics(&item.sig.generics);
            syn::visit::visit_impl_item_fn(self, item);
            self.local_types.pop();
        }

        #[implements("FR-060-AC-11")]
        fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
            let owner = self.owner.take();
            self.push_generics(&item.generics);
            syn::visit::visit_item_trait(self, item);
            self.local_types.pop();
            self.owner = owner;
        }

        #[implements("FR-060-AC-11")]
        fn visit_trait_item_fn(&mut self, item: &'ast syn::TraitItemFn) {
            self.push_generics(&item.sig.generics);
            syn::visit::visit_trait_item_fn(self, item);
            self.local_types.pop();
        }

        #[implements("FR-060-AC-11")]
        fn visit_block(&mut self, block: &'ast syn::Block) {
            let mut names = BTreeSet::new();
            for statement in &block.stmts {
                if let syn::Stmt::Item(item) = statement {
                    match item {
                        Item::Enum(item) => {
                            names.insert(logical_name(&item.ident));
                        }
                        Item::Struct(item) => {
                            names.insert(logical_name(&item.ident));
                        }
                        Item::Type(item) => {
                            names.insert(logical_name(&item.ident));
                        }
                        Item::Union(item) => {
                            names.insert(logical_name(&item.ident));
                        }
                        Item::Mod(item) => {
                            names.insert(logical_name(&item.ident));
                        }
                        Item::Use(item) => {
                            let mut leaves = Vec::new();
                            flatten_use(&item.tree, Vec::new(), &mut leaves);
                            for (path, rename, glob) in leaves {
                                if glob {
                                    names.insert("*".into());
                                }
                                if let Some(name) = rename.or_else(|| path.last().cloned()) {
                                    names.insert(logical_name(name));
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            self.local_types.push(names);
            syn::visit::visit_block(self, block);
            self.local_types.pop();
        }
        #[implements("FR-060-AC-11")]
        fn visit_pat(&mut self, _pattern: &'ast syn::Pat) {}

        #[implements("FR-060-AC-11")]
        fn visit_item_mod(&mut self, item: &'ast ItemMod) {
            let local = !self.local_types.is_empty();
            if local {
                self.local_modules += 1;
            }
            self.module.push(item.ident.to_string());
            syn::visit::visit_item_mod(self, item);
            self.module.pop();
            if local {
                self.local_modules -= 1;
            }
        }
        #[implements("FR-060-AC-11")]
        fn visit_item_enum(&mut self, item: &'ast syn::ItemEnum) {
            if !self.local_types.is_empty() {
                return;
            }
            for variant in &item.variants {
                if matches!(variant.fields, syn::Fields::Unit)
                    && !crate::walk::has_cfg_test(&variant.attrs)
                {
                    let mut path = self.module.clone();
                    path.push(item.ident.to_string());
                    path.push(variant.ident.to_string());
                    self.units.insert(ApiKey {
                        package: self.package.into(),
                        kind: "variant".into(),
                        path: path.join("::"),
                    });
                }
            }
        }
        #[implements("FR-060-AC-11")]
        fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
            let owner = self.owner.take();
            self.push_generics(&item.generics);
            self.owner = type_path(&item.self_ty)
                .filter(|path| {
                    !path.first().is_some_and(|first| self.shadowed(first))
                        && (self.local_modules == 0
                            || path.first().is_some_and(|first| first == "crate"))
                })
                .map(|path| {
                    let mut candidate = self.module.clone();
                    candidate.extend(path.iter().cloned());
                    self.resolver
                        .resolve(self.package, &candidate, UseNamespace::Type)
                        .targets
                        .into_iter()
                        .next()
                        .map(|target| target.path.split("::").map(str::to_owned).collect())
                        .unwrap_or_else(|| normalize_use_path(&self.module, &path))
                });
            syn::visit::visit_item_impl(self, item);
            self.local_types.pop();
            self.owner = owner;
        }
        #[implements("FR-060-AC-11")]
        fn visit_expr_path(&mut self, expression: &'ast syn::ExprPath) {
            self.record(&expression.path, true);
            syn::visit::visit_expr_path(self, expression);
        }
        #[implements("FR-060-AC-11")]
        fn visit_expr_call(&mut self, expression: &'ast syn::ExprCall) {
            if let syn::Expr::Path(path) = expression.func.as_ref() {
                self.record(&path.path, false);
            }
            syn::visit::visit_expr_call(self, expression);
        }
        #[implements("FR-060-AC-11")]
        fn visit_expr_struct(&mut self, expression: &'ast syn::ExprStruct) {
            self.record(&expression.path, false);
            syn::visit::visit_expr_struct(self, expression);
        }
    }
    let mut collector = Constructors {
        package: &package.name,
        resolver,
        module: Vec::new(),
        owner: None,
        local_types: Vec::new(),
        local_modules: 0,
        units: BTreeSet::new(),
        constructed: BTreeSet::new(),
    };
    // Unit-variant declarations must be known before reading another file's bodies.
    for (module, syntax) in sources {
        collector.module = module.clone();
        collector.visit_file(syntax);
    }
    collector.constructed.clear();
    for (module, syntax) in sources {
        collector.module = module.clone();
        collector.visit_file(syntax);
    }
    collector.constructed
}

/// All collectors consume this same production-only syntax tree.
struct ProductionSyntax;

#[implements("FR-060-AC-11")]
fn logical_name(name: impl ToString) -> String {
    let name = name.to_string();
    name.strip_prefix("r#").unwrap_or(&name).to_owned()
}

#[implements("FR-060-AC-10", "FR-060-AC-11")]
fn test_syntax(attributes: &[Attribute]) -> bool {
    crate::walk::has_cfg_test(attributes)
        || has_test_support(attributes)
        || attributes
            .iter()
            .any(|attribute| attribute.path().is_ident("test"))
}

impl VisitMut for ProductionSyntax {
    #[implements("FR-060-AC-10", "FR-060-AC-11")]
    fn visit_local_mut(&mut self, local: &mut syn::Local) {
        if test_syntax(&local.attrs) {
            local.pat = syn::parse_quote!(_);
            local.init = None;
        } else {
            syn::visit_mut::visit_local_mut(self, local);
        }
    }

    #[implements("FR-060-AC-10", "FR-060-AC-11")]
    fn visit_file_mut(&mut self, file: &mut syn::File) {
        if test_syntax(&file.attrs) {
            file.items.clear();
        } else {
            syn::visit_mut::visit_file_mut(self, file);
        }
    }

    #[implements("FR-060-AC-10", "FR-060-AC-11")]
    fn visit_item_mut(&mut self, item: &mut Item) {
        if item_attributes(item).is_some_and(test_syntax) {
            *item = Item::Verbatim(proc_macro2::TokenStream::new());
        } else {
            syn::visit_mut::visit_item_mut(self, item);
        }
    }

    #[implements("FR-060-AC-10", "FR-060-AC-11")]
    fn visit_impl_item_mut(&mut self, item: &mut syn::ImplItem) {
        let attrs = match item {
            syn::ImplItem::Const(item) => &item.attrs,
            syn::ImplItem::Fn(item) => &item.attrs,
            syn::ImplItem::Type(item) => &item.attrs,
            syn::ImplItem::Macro(item) => &item.attrs,
            _ => return,
        };
        if test_syntax(attrs) {
            *item = syn::ImplItem::Verbatim(proc_macro2::TokenStream::new());
        } else {
            syn::visit_mut::visit_impl_item_mut(self, item);
        }
    }

    #[implements("FR-060-AC-10", "FR-060-AC-11")]
    fn visit_trait_item_mut(&mut self, item: &mut syn::TraitItem) {
        let attrs = match item {
            syn::TraitItem::Const(item) => &item.attrs,
            syn::TraitItem::Fn(item) => &item.attrs,
            syn::TraitItem::Type(item) => &item.attrs,
            syn::TraitItem::Macro(item) => &item.attrs,
            _ => return,
        };
        if test_syntax(attrs) {
            *item = syn::TraitItem::Verbatim(proc_macro2::TokenStream::new());
        } else {
            syn::visit_mut::visit_trait_item_mut(self, item);
        }
    }

    #[implements("FR-060-AC-10", "FR-060-AC-11")]
    fn visit_field_mut(&mut self, field: &mut syn::Field) {
        if test_syntax(&field.attrs) {
            field.ty = syn::parse_quote!(());
        } else {
            syn::visit_mut::visit_field_mut(self, field);
        }
    }

    #[implements("FR-060-AC-10", "FR-060-AC-11")]
    fn visit_variant_mut(&mut self, variant: &mut syn::Variant) {
        if test_syntax(&variant.attrs) {
            variant.fields = syn::Fields::Unit;
            variant.discriminant = None;
        } else {
            syn::visit_mut::visit_variant_mut(self, variant);
        }
    }

    #[implements("FR-060-AC-10", "FR-060-AC-11")]
    fn visit_fn_arg_mut(&mut self, argument: &mut syn::FnArg) {
        if let syn::FnArg::Typed(argument) = argument {
            if test_syntax(&argument.attrs) {
                *argument.ty = syn::parse_quote!(());
                return;
            }
        }
        syn::visit_mut::visit_fn_arg_mut(self, argument);
    }

    #[implements("FR-060-AC-10", "FR-060-AC-11")]
    fn visit_expr_mut(&mut self, expression: &mut syn::Expr) {
        let attrs: &[Attribute] = match expression {
            syn::Expr::Array(v) => &v.attrs,
            syn::Expr::Assign(v) => &v.attrs,
            syn::Expr::Async(v) => &v.attrs,
            syn::Expr::Await(v) => &v.attrs,
            syn::Expr::Binary(v) => &v.attrs,
            syn::Expr::Block(v) => &v.attrs,
            syn::Expr::Break(v) => &v.attrs,
            syn::Expr::Call(v) => &v.attrs,
            syn::Expr::Cast(v) => &v.attrs,
            syn::Expr::Closure(v) => &v.attrs,
            syn::Expr::Const(v) => &v.attrs,
            syn::Expr::Continue(v) => &v.attrs,
            syn::Expr::Field(v) => &v.attrs,
            syn::Expr::ForLoop(v) => &v.attrs,
            syn::Expr::Group(v) => &v.attrs,
            syn::Expr::If(v) => &v.attrs,
            syn::Expr::Index(v) => &v.attrs,
            syn::Expr::Infer(v) => &v.attrs,
            syn::Expr::Let(v) => &v.attrs,
            syn::Expr::Lit(v) => &v.attrs,
            syn::Expr::Loop(v) => &v.attrs,
            syn::Expr::Macro(v) => &v.attrs,
            syn::Expr::Match(v) => &v.attrs,
            syn::Expr::MethodCall(v) => &v.attrs,
            syn::Expr::Paren(v) => &v.attrs,
            syn::Expr::Path(v) => &v.attrs,
            syn::Expr::Range(v) => &v.attrs,
            syn::Expr::RawAddr(v) => &v.attrs,
            syn::Expr::Reference(v) => &v.attrs,
            syn::Expr::Repeat(v) => &v.attrs,
            syn::Expr::Return(v) => &v.attrs,
            syn::Expr::Struct(v) => &v.attrs,
            syn::Expr::Try(v) => &v.attrs,
            syn::Expr::TryBlock(v) => &v.attrs,
            syn::Expr::Tuple(v) => &v.attrs,
            syn::Expr::Unary(v) => &v.attrs,
            syn::Expr::Unsafe(v) => &v.attrs,
            syn::Expr::While(v) => &v.attrs,
            syn::Expr::Yield(v) => &v.attrs,
            _ => &[],
        };
        if test_syntax(attrs) {
            *expression = syn::parse_quote!(());
        } else {
            syn::visit_mut::visit_expr_mut(self, expression);
        }
    }

    #[implements("FR-060-AC-10", "FR-060-AC-11")]
    fn visit_expr_match_mut(&mut self, expression: &mut syn::ExprMatch) {
        expression.arms.retain(|arm| !test_syntax(&arm.attrs));
        syn::visit_mut::visit_expr_match_mut(self, expression);
    }

    #[implements("FR-060-AC-10", "FR-060-AC-11")]
    fn visit_expr_struct_mut(&mut self, expression: &mut syn::ExprStruct) {
        expression.fields = std::mem::take(&mut expression.fields)
            .into_iter()
            .filter(|field| !test_syntax(&field.attrs))
            .collect();
        syn::visit_mut::visit_expr_struct_mut(self, expression);
    }
}

#[implements("FR-060-AC-11")]
fn file_uses(
    syntax: &syn::File,
    aliases: &BTreeMap<String, String>,
    type_paths: &BTreeSet<Reference>,
    item_index: &ItemIndex,
    trait_items_by_owner: &BTreeMap<Reference, Vec<Reference>>,
    value_shapes: &BTreeMap<Reference, ReturnShape>,
    resolver: &WorkspaceResolver<'_>,
) -> BTreeSet<WorkspaceUse> {
    file_uses_in_context(
        (syntax, None),
        aliases,
        type_paths,
        item_index,
        trait_items_by_owner,
        value_shapes,
        resolver,
    )
}

#[implements("FR-060-AC-11")]
fn unit_test_syntax(syntax: &syn::File) -> syn::File {
    if crate::walk::has_cfg_test(&syntax.attrs) {
        return syntax.clone();
    }
    struct Tests {
        items: Vec<Item>,
    }
    impl<'ast> Visit<'ast> for Tests {
        #[implements("FR-060-AC-11")]
        fn visit_item(&mut self, item: &'ast Item) {
            if item_attributes(item).is_some_and(|attributes| {
                crate::walk::has_cfg_test(attributes)
                    || attributes
                        .iter()
                        .any(|attribute| attribute.path().is_ident("test"))
            }) {
                self.items.push(item.clone());
            } else {
                syn::visit::visit_item(self, item);
            }
        }
    }
    let mut tests = Tests { items: Vec::new() };
    tests.visit_file(syntax);
    syn::File {
        shebang: None,
        attrs: Vec::new(),
        items: tests.items,
    }
}

#[implements("FR-060-AC-11")]
fn file_uses_in_context(
    source: (&syn::File, Option<&syn::File>),
    aliases: &BTreeMap<String, String>,
    type_paths: &BTreeSet<Reference>,
    item_index: &ItemIndex,
    trait_items_by_owner: &BTreeMap<Reference, Vec<Reference>>,
    value_shapes: &BTreeMap<Reference, ReturnShape>,
    resolver: &WorkspaceResolver<'_>,
) -> BTreeSet<WorkspaceUse> {
    let (syntax, context) = source;
    let mut imports = ImportCollector {
        dependencies: aliases,
        local_aliases: BTreeMap::new(),
        references: BTreeSet::new(),
    };
    imports.visit_file(syntax);
    if let Some(context) = context {
        let mut contextual = ImportCollector {
            dependencies: aliases,
            local_aliases: BTreeMap::new(),
            references: BTreeSet::new(),
        };
        contextual.visit_file(context);
        for (name, reference) in contextual.local_aliases {
            imports.local_aliases.entry(name).or_insert(reference);
        }
    }
    let mut visitor = UseVisitor {
        dependencies: aliases,
        local_aliases: &imports.local_aliases,
        type_paths,
        item_index,
        trait_items_by_owner,
        value_shapes,
        resolver,
        generic_types: Vec::new(),
        bindings: Vec::new(),
        field_bindings: Vec::new(),
        local_types: Vec::new(),
        local_struct_fields: BTreeMap::new(),
        type_scopes: Vec::new(),
        references: imports
            .references
            .into_iter()
            .map(|reference| WorkspaceUse {
                reference,
                namespace: UseNamespace::Any,
                inferred: false,
            })
            .collect(),
    };
    LocalStructCollector { uses: &mut visitor }.visit_file(syntax);
    visitor.visit_file(syntax);
    visitor.references
}

struct ImportCollector<'a> {
    dependencies: &'a BTreeMap<String, String>,
    local_aliases: BTreeMap<String, Reference>,
    references: BTreeSet<Reference>,
}

impl ImportCollector<'_> {
    fn record_use(&mut self, tree: &UseTree, prefix: Vec<String>) {
        match tree {
            UseTree::Path(path) => {
                let mut prefix = prefix;
                prefix.push(path.ident.to_string());
                self.record_use(&path.tree, prefix);
            }
            UseTree::Name(name) => {
                let mut path = prefix;
                if name.ident != "self" {
                    path.push(name.ident.to_string());
                }
                self.record_segments(path, None, false);
            }
            UseTree::Rename(rename) => {
                let mut path = prefix;
                if rename.ident != "self" {
                    path.push(rename.ident.to_string());
                }
                self.record_segments(path, Some(rename.rename.to_string()), false);
            }
            UseTree::Glob(_) => self.record_segments(prefix, None, true),
            UseTree::Group(group) => {
                for tree in &group.items {
                    self.record_use(tree, prefix.clone());
                }
            }
        }
    }

    fn record_segments(&mut self, segments: Vec<String>, local_name: Option<String>, glob: bool) {
        let Some(first) = segments.first() else {
            return;
        };
        if let Some(package) = self.dependencies.get(first) {
            let reference = Reference {
                package: package.clone(),
                path: segments[1..].to_vec(),
                glob,
            };
            self.references.insert(reference.clone());
            if !glob {
                let name = local_name.or_else(|| segments.last().cloned());
                if let Some(name) = name {
                    self.local_aliases.insert(name, reference);
                }
            }
        } else if let Some(prefix) = self.local_aliases.get(first).cloned() {
            let mut reference = prefix;
            reference.path.extend(segments[1..].iter().cloned());
            reference.glob = glob;
            self.references.insert(reference.clone());
            if !glob {
                let name = local_name.or_else(|| segments.last().cloned());
                if let Some(name) = name {
                    self.local_aliases.insert(name, reference);
                }
            }
        }
    }
}

impl<'ast> Visit<'ast> for ImportCollector<'_> {
    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        self.record_use(&item.tree, Vec::new());
        syn::visit::visit_item_use(self, item);
    }
}

/// What one module or block binds as a type name; a name maps to whether it
/// is the std item. A module scope ends the lexical lookup.
struct TypeScope {
    module: bool,
    names: BTreeMap<String, bool>,
}

impl TypeScope {
    #[implements("FR-060-AC-11")]
    fn from_items<'i>(module: bool, items: impl IntoIterator<Item = &'i syn::Item>) -> Self {
        let items: Vec<_> = items.into_iter().collect();
        let mut names = BTreeMap::new();
        for item in &items {
            match item {
                syn::Item::Struct(item) => {
                    names.insert(logical_name(&item.ident), false);
                }
                syn::Item::Enum(item) => {
                    names.insert(logical_name(&item.ident), false);
                }
                syn::Item::Union(item) => {
                    names.insert(logical_name(&item.ident), false);
                }
                syn::Item::Type(item) => {
                    names.insert(logical_name(&item.ident), false);
                }
                syn::Item::Mod(item) => {
                    names.insert(logical_name(&item.ident), false);
                }
                syn::Item::Use(item) => {
                    let mut leaves = Vec::new();
                    flatten_use(&item.tree, Vec::new(), &mut leaves);
                    for (path, rename, glob) in leaves {
                        if !glob {
                            if let Some(bound) = rename.or_else(|| path.last().cloned()) {
                                names.insert(logical_name(bound), false);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        // Item bindings are order-independent, including a standard root
        // shadowed by a later module or import.
        for item in items {
            if let syn::Item::Use(item) = item {
                Self::bind_use(&item.tree, &mut names);
            }
        }
        Self { module, names }
    }

    /// Records only exact standard container bindings, never their namespace
    /// alone: a standard slice iterator renamed Vec is not a vector.
    #[implements("FR-060-AC-11")]
    fn bind_use(tree: &UseTree, names: &mut BTreeMap<String, bool>) {
        let mut leaves = Vec::new();
        flatten_use(tree, Vec::new(), &mut leaves);
        for (path, rename, glob) in leaves {
            let path: Vec<_> = path.into_iter().map(logical_name).collect();
            let standard_root = path.first().is_some_and(|root| {
                matches!(root.as_str(), "std" | "core" | "alloc") && names.get(root) != Some(&false)
            });
            if glob {
                let bindings: &[&str] = match path
                    .iter()
                    .map(String::as_str)
                    .collect::<Vec<_>>()
                    .as_slice()
                {
                    ["std" | "alloc", "vec"] if standard_root => &["Vec"],
                    ["std" | "core", "option"] if standard_root => &["Option"],
                    ["std" | "core", "result"] if standard_root => &["Result"],
                    ["std", "prelude", "v1" | "rust_2015" | "rust_2018" | "rust_2021" | "rust_2024"]
                        if standard_root =>
                    {
                        &["Vec", "Option", "Result"]
                    }
                    ["core", "prelude", "v1" | "rust_2015" | "rust_2018" | "rust_2021" | "rust_2024"]
                        if standard_root =>
                    {
                        &["Option", "Result"]
                    }
                    _ => &[],
                };
                if bindings.is_empty() {
                    names.insert("*".into(), false);
                } else {
                    for binding in bindings {
                        names.entry((*binding).into()).or_insert(true);
                    }
                }
                continue;
            }
            if let Some(bound) = rename.or_else(|| path.last().cloned()) {
                let bound = logical_name(bound);
                let standard = standard_root
                    && matches!(path.as_slice(), [root, module, name]
                    if name == &bound && (
                        (matches!(root.as_str(), "std" | "alloc") && module == "vec" && name == "Vec")
                        || (matches!(root.as_str(), "std" | "core") && ((module == "option" && name == "Option") || (module == "result" && name == "Result")))
                    ));
                names.insert(bound, standard);
            }
        }
    }
}

#[implements("FR-060-AC-11")]
fn standard_path_unshadowed(path: &syn::TypePath, scopes: &[TypeScope]) -> bool {
    let Some(first) = path
        .path
        .segments
        .first()
        .map(|segment| logical_name(&segment.ident))
    else {
        return false;
    };
    if path.path.segments.len() > 1 && !matches!(first.as_str(), "std" | "core" | "alloc") {
        return false;
    }
    if path.path.leading_colon.is_some() && matches!(first.as_str(), "std" | "core" | "alloc") {
        return true;
    }
    for scope in scopes.iter().rev() {
        if let Some(standard) = scope.names.get(&first) {
            return *standard;
        }
        if scope.names.contains_key("*") {
            return false;
        }
        if scope.module {
            break;
        }
    }
    true
}

struct UseVisitor<'a> {
    dependencies: &'a BTreeMap<String, String>,
    local_aliases: &'a BTreeMap<String, Reference>,
    type_paths: &'a BTreeSet<Reference>,
    item_index: &'a ItemIndex,
    trait_items_by_owner: &'a BTreeMap<Reference, Vec<Reference>>,
    value_shapes: &'a BTreeMap<Reference, ReturnShape>,
    resolver: &'a WorkspaceResolver<'a>,
    generic_types: Vec<BTreeSet<String>>,
    bindings: Vec<BTreeMap<String, Inferred>>,
    field_bindings: Vec<BTreeMap<String, Option<BTreeMap<String, Reference>>>>,
    local_types: Vec<BTreeMap<String, Option<String>>>,
    local_struct_fields: BTreeMap<String, BTreeMap<String, Reference>>,
    /// The type names each module or block scope binds, innermost last.
    type_scopes: Vec<TypeScope>,
    references: BTreeSet<WorkspaceUse>,
}

impl UseVisitor<'_> {
    #[implements("FR-060-AC-11")]
    fn enter_signature(&mut self, signature: &syn::Signature) {
        self.with_scope();
        self.generic_types
            .push(generic_type_names(&signature.generics));
        for input in &signature.inputs {
            if let syn::FnArg::Typed(argument) = input {
                if !crate::walk::has_cfg_test(&argument.attrs) {
                    self.bind_destructure(
                        &argument.pat,
                        None,
                        PatternValue {
                            shape: self.shape_of_type(&argument.ty),
                            local_type: self.local_type_from_type(&argument.ty),
                        },
                    );
                }
            }
        }
    }

    #[implements("FR-060-AC-11")]
    fn leave_signature(&mut self) {
        self.generic_types.pop();
        self.leave_scope();
    }
    #[implements("FR-060-AC-11")]
    fn projected_type(&self, owner: &Reference, member: &str) -> Inferred {
        let owners = self
            .resolver
            .resolve(&owner.package, &owner.path, UseNamespace::Type);
        owners
            .targets
            .into_iter()
            .find_map(|owner| {
                let mut path: Vec<_> = owner.path.split("::").map(str::to_owned).collect();
                path.extend(member.split("::").map(str::to_owned));
                self.value_shapes
                    .get(&Reference {
                        package: owner.package,
                        path,
                        glob: false,
                    })
                    .map(Inferred::from_return)
            })
            .unwrap_or_default()
    }

    /// Whether an `Option`/`Result` path is the std one: spelled through
    /// `std`/`core`/`alloc`, or unqualified with nothing binding that name in
    /// the use site's own module or enclosing blocks (the prelude wrapper).
    #[implements("FR-060-AC-11")]
    fn is_std_path(&self, path: &syn::TypePath) -> bool {
        standard_path_unshadowed(path, &self.type_scopes)
    }

    /// The inferred shape of a declared type: a workspace struct, enum or
    /// union named `Option` or `Result` is a provider type; any other
    /// `Option`/`Result` path is the std wrapper around its first argument.
    #[implements("FR-060-AC-11")]
    fn shape_of_type(&self, ty: &syn::Type) -> Inferred {
        match strip_type(ty) {
            syn::Type::Slice(slice) => {
                return Inferred::Sequence(Box::new(self.shape_of_type(&slice.elem)))
            }
            syn::Type::Array(array) => {
                return Inferred::Sequence(Box::new(self.shape_of_type(&array.elem)))
            }
            _ => {}
        }
        let Some(path) = outer_type_path(ty) else {
            return self
                .resolve_type(ty)
                .map_or(Inferred::Unknown, Inferred::Provider);
        };
        let provider = self.resolve_type(ty).filter(|reference| {
            self.resolver
                .resolve(&reference.package, &reference.path, UseNamespace::Type)
                .targets
                .iter()
                .any(|target| matches!(target.kind.as_str(), "struct" | "enum" | "union"))
        });
        if let Some(provider) = provider {
            return Inferred::Provider(provider);
        }
        if let Some(argument) = vec_argument(path) {
            return if self.is_std_path(path) {
                Inferred::Sequence(Box::new(self.shape_of_type(argument)))
            } else {
                Inferred::Unknown
            };
        }
        match std_wrapper_argument(path) {
            Some(argument) if self.is_std_path(path) => {
                Inferred::Std(Box::new(self.shape_of_type(argument)))
            }
            // A shadowed `Option`/`Result` has no known adapters.
            Some(_) => Inferred::Unknown,
            None => self
                .resolve_type(ty)
                .map_or(Inferred::Unknown, Inferred::Provider),
        }
    }

    #[implements("FR-060-AC-11")]
    fn binding_value(&self, expression: &syn::Expr) -> PatternValue {
        let mut local = expression;
        loop {
            local = match local {
                syn::Expr::Reference(value) => &value.expr,
                syn::Expr::Paren(value) => &value.expr,
                syn::Expr::Group(value) => &value.expr,
                _ => break,
            };
        }
        let local_type = if let syn::Expr::Path(path) = local {
            path.path.get_ident().and_then(|name| {
                self.local_types
                    .iter()
                    .rev()
                    .find_map(|scope| scope.get(&name.to_string()))
                    .cloned()
                    .flatten()
            })
        } else {
            self.local_type_from_expr(local)
        };
        PatternValue {
            shape: self.infer(expression),
            local_type,
        }
    }

    #[implements("FR-060-AC-11", "FR-356-AC-10")]
    fn bind_destructure(
        &mut self,
        pattern: &syn::Pat,
        expression: Option<&syn::Expr>,
        value: PatternValue,
    ) {
        let mut binder = PatternBindings { uses: self };
        let ControlFlow::Continue(()) = walk(
            &mut binder,
            PatternNode {
                pattern,
                expression,
                value,
            },
        );
    }

    #[implements("FR-060-AC-11")]
    fn resolve_path(&self, path: &syn::Path) -> Option<Reference> {
        let segments: Vec<String> = path
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect();
        let first = segments.first()?;
        if self
            .generic_types
            .iter()
            .rev()
            .any(|scope| scope.contains(first))
        {
            return None;
        }
        let mut reference = if let Some(reference) = self.local_aliases.get(first) {
            reference.clone()
        } else {
            Reference {
                package: self.dependencies.get(first)?.clone(),
                path: Vec::new(),
                glob: false,
            }
        };
        let rest = if self.local_aliases.contains_key(first) {
            &segments[1..]
        } else {
            &segments[1..]
        };
        reference.path.extend(rest.iter().cloned());
        reference.glob = false;
        Some(reference)
    }

    fn resolve_type(&self, ty: &syn::Type) -> Option<Reference> {
        match ty {
            syn::Type::Path(path) => self.resolve_path(&path.path),
            syn::Type::Reference(reference) => self.resolve_type(&reference.elem),
            syn::Type::Paren(paren) => self.resolve_type(&paren.elem),
            syn::Type::Group(group) => self.resolve_type(&group.elem),
            syn::Type::TraitObject(object) => object.bounds.iter().find_map(|bound| {
                let syn::TypeParamBound::Trait(bound) = bound else {
                    return None;
                };
                self.resolve_path(&bound.path)
            }),
            _ => None,
        }
    }

    fn local_type_from_type(&self, ty: &syn::Type) -> Option<String> {
        match ty {
            syn::Type::Path(path) => {
                let name = path.path.segments.last()?.ident.to_string();
                self.local_struct_fields.contains_key(&name).then_some(name)
            }
            syn::Type::Reference(reference) => self.local_type_from_type(&reference.elem),
            syn::Type::Paren(paren) => self.local_type_from_type(&paren.elem),
            syn::Type::Group(group) => self.local_type_from_type(&group.elem),
            _ => None,
        }
    }

    fn local_type_from_expr(&self, expression: &syn::Expr) -> Option<String> {
        let path = match expression {
            syn::Expr::Struct(structure) => &structure.path,
            syn::Expr::Call(call) => {
                let syn::Expr::Path(path) = call.func.as_ref() else {
                    return None;
                };
                &path.path
            }
            _ => return None,
        };
        path.segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .find(|name| self.local_struct_fields.contains_key(name))
    }

    #[implements("FR-060-AC-11")]
    fn bind_local_type(&mut self, pattern: &syn::Pat, local_type: Option<String>) {
        let (Some(name), Some(scope)) = (pattern_name(pattern), self.local_types.last_mut()) else {
            return;
        };
        scope.insert(name, local_type);
    }

    #[implements("FR-060-AC-11")]
    fn record_local_struct(&mut self, item: &syn::ItemStruct) {
        let name = item.ident.to_string();
        let fields = item
            .fields
            .iter()
            .filter_map(|field| {
                let name = field.ident.as_ref()?.to_string();
                let reference = self.resolve_type(&field.ty)?;
                self.type_paths
                    .contains(&reference)
                    .then_some((name, reference))
            })
            .collect();
        self.local_struct_fields.insert(name, fields);
    }

    #[implements("FR-060-AC-11")]
    fn bind_pattern(&mut self, pattern: &syn::Pat, shape: Inferred) {
        let Some(name) = pattern_name(pattern) else {
            return;
        };
        if let Some(scope) = self.bindings.last_mut() {
            scope.insert(name, shape);
        }
    }

    /// The provider type of an expression whose value is that type itself.
    #[implements("FR-060-AC-11")]
    fn binding(&self, expression: &syn::Expr) -> Option<Reference> {
        self.infer(expression).provider().cloned()
    }

    /// Infers an expression's value. Adapters of a std `Option`/`Result`
    /// (`unwrap`, `expect`, `ok_or`, `ok_or_else`, `map_err`, `?`) act on the
    /// wrapper; on a provider type every method is an ordinary call whose
    /// declared return type decides the result.
    #[implements("FR-060-AC-11")]
    fn infer(&self, expression: &syn::Expr) -> Inferred {
        match expression {
            syn::Expr::Path(path) if path.path.segments.len() == 1 => {
                let Some(segment) = path.path.segments.first() else {
                    return Inferred::Unknown;
                };
                let name = segment.ident.to_string();
                self.bindings
                    .iter()
                    .rev()
                    .find_map(|scope| scope.get(&name))
                    .cloned()
                    .unwrap_or_default()
            }
            syn::Expr::Field(field) => self.infer_field(field),
            syn::Expr::Reference(reference) => self.infer(&reference.expr),
            syn::Expr::Paren(paren) => self.infer(&paren.expr),
            syn::Expr::Group(group) => self.infer(&group.expr),
            syn::Expr::Try(attempt) => match self.infer(&attempt.expr) {
                Inferred::Std(payload) => *payload,
                _ => Inferred::Unknown,
            },
            syn::Expr::MethodCall(call) => {
                let method = call.method.to_string();
                match self.infer(&call.receiver) {
                    Inferred::Std(payload) => match method.as_str() {
                        "unwrap" | "expect" | "unwrap_or_default" | "unwrap_or"
                        | "unwrap_or_else" => *payload,
                        "map_err" | "ok_or" | "ok_or_else" | "ok" | "as_ref" | "as_mut"
                        | "cloned" | "copied" | "clone" => Inferred::Std(payload),
                        _ => Inferred::Unknown,
                    },
                    Inferred::Provider(owner) => self.projected_type(&owner, &method),
                    Inferred::Sequence(payload)
                        if matches!(method.as_str(), "iter" | "iter_mut" | "into_iter") =>
                    {
                        Inferred::Iterator(payload)
                    }
                    Inferred::Iterator(payload)
                        if matches!(method.as_str(), "rev" | "cloned" | "copied") =>
                    {
                        Inferred::Iterator(payload)
                    }
                    Inferred::Sequence(_) | Inferred::Iterator(_) => Inferred::Unknown,
                    Inferred::Unknown => Inferred::Unknown,
                }
            }
            syn::Expr::Call(call) => {
                let syn::Expr::Path(path) = call.func.as_ref() else {
                    return Inferred::Unknown;
                };
                let Some(reference) = self.resolve_path(&path.path) else {
                    return Inferred::Unknown;
                };
                if let Some(shape) = self.value_shapes.get(&reference) {
                    return Inferred::from_return(shape);
                }
                let declared = self
                    .resolver
                    .resolve(&reference.package, &reference.path, UseNamespace::Value)
                    .targets
                    .iter()
                    .find_map(|target| {
                        self.value_shapes.get(&Reference {
                            package: target.package.clone(),
                            path: target.path.split("::").map(str::to_owned).collect(),
                            glob: false,
                        })
                    });
                if let Some(shape) = declared {
                    return Inferred::from_return(shape);
                }
                // A tuple-struct or enum-variant constructor builds its type.
                if self.type_paths.contains(&reference) {
                    return Inferred::Provider(reference);
                }
                let mut owner = reference.clone();
                owner.path.pop();
                let targets = self
                    .resolver
                    .resolve(&reference.package, &reference.path, UseNamespace::Value)
                    .targets;
                if targets.iter().any(|target| target.kind == "variant") {
                    return if self.type_paths.contains(&owner) {
                        Inferred::Provider(owner)
                    } else {
                        Inferred::Unknown
                    };
                }
                // A declared function without a recorded shape returns unit or
                // a foreign type; only a function the workspace does not
                // declare (`Default::default`, `From::from`) builds its owner.
                if targets.is_empty() && self.type_paths.contains(&owner) {
                    Inferred::Provider(owner)
                } else {
                    Inferred::Unknown
                }
            }
            _ => Inferred::Unknown,
        }
    }

    #[implements("FR-060-AC-11")]
    fn infer_field(&self, field: &syn::ExprField) -> Inferred {
        let syn::Member::Named(member) = &field.member else {
            return Inferred::Unknown;
        };
        let syn::Expr::Path(base) = field.base.as_ref() else {
            return self
                .binding(&field.base)
                .map_or(Inferred::Unknown, |owner| {
                    self.projected_type(&owner, &member.to_string())
                });
        };
        if base.path.segments.len() != 1 {
            return Inferred::Unknown;
        }
        let Some(segment) = base.path.segments.first() else {
            return Inferred::Unknown;
        };
        let name = segment.ident.to_string();
        let member = member.to_string();
        let literal = self
            .field_bindings
            .iter()
            .rev()
            .find_map(|scope| scope.get(&name))
            .and_then(|fields| fields.as_ref()?.get(&member).cloned());
        if let Some(reference) = literal {
            return Inferred::Provider(reference);
        }
        let local = self
            .local_types
            .iter()
            .rev()
            .find_map(|scope| scope.get(&name))
            .and_then(|local_type| local_type.as_ref())
            .and_then(|local_type| self.local_struct_fields.get(local_type)?.get(&member));
        if let Some(reference) = local {
            return Inferred::Provider(reference.clone());
        }
        let owner = self
            .bindings
            .iter()
            .rev()
            .find_map(|scope| scope.get(&name))
            .and_then(Inferred::provider);
        owner.map_or(Inferred::Unknown, |owner| {
            self.projected_type(owner, &member)
        })
    }

    fn with_scope(&mut self) {
        self.bindings.push(BTreeMap::new());
        self.field_bindings.push(BTreeMap::new());
        self.local_types.push(BTreeMap::new());
    }

    fn leave_scope(&mut self) {
        self.bindings.pop();
        self.field_bindings.pop();
        self.local_types.pop();
    }

    #[implements("FR-060-AC-11")]
    fn add_member_reference(&mut self, base: &syn::Expr, member: &str) {
        if let Some(mut owner) = self.binding(base) {
            owner.path.push(member.to_owned());
            self.references.insert(WorkspaceUse {
                reference: owner,
                namespace: UseNamespace::Value,
                inferred: true,
            });
        }
    }

    #[implements("FR-060-AC-11")]
    fn record_path(&mut self, path: &syn::Path, namespace: UseNamespace) {
        if let Some(reference) = self.resolve_path(path) {
            if let Some(trait_items) = self.trait_items_by_owner.get(&reference) {
                self.references
                    .extend(trait_items.iter().cloned().map(|reference| WorkspaceUse {
                        reference,
                        namespace: UseNamespace::Any,
                        inferred: false,
                    }));
            }
            self.references.insert(WorkspaceUse {
                reference,
                namespace,
                inferred: false,
            });
        }
    }
}

/// What an expression's value is: a provider type, a std `Option`/`Result`
/// around another inferred value, or unknown.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
enum Inferred {
    #[default]
    Unknown,
    Provider(Reference),
    Std(Box<Inferred>),
    Sequence(Box<Inferred>),
    Iterator(Box<Inferred>),
}

impl Inferred {
    #[implements("FR-060-AC-11")]
    fn from_return(shape: &ReturnShape) -> Self {
        let mut inferred = shape.payload.clone().map_or(Self::Unknown, Self::Provider);
        for wrapper in shape.wrappers.iter().rev() {
            inferred = match wrapper {
                ShapeWrapper::Optional => Self::Std(Box::new(inferred)),
                ShapeWrapper::Sequence => Self::Sequence(Box::new(inferred)),
            };
        }
        inferred
    }

    fn provider(&self) -> Option<&Reference> {
        match self {
            Self::Provider(reference) => Some(reference),
            _ => None,
        }
    }
}

#[derive(Clone, Default)]
struct PatternValue {
    shape: Inferred,
    local_type: Option<String>,
}

impl PatternValue {
    fn reference(&self) -> Option<Reference> {
        self.shape.provider().cloned()
    }
}

struct PatternNode<'ast> {
    pattern: &'ast syn::Pat,
    expression: Option<&'ast syn::Expr>,
    value: PatternValue,
}

struct PatternBindings<'a, 'uses> {
    uses: &'a mut UseVisitor<'uses>,
}

impl<'ast> Walk for PatternBindings<'ast, '_> {
    type Node = PatternNode<'ast>;
    type Frame = ();
    type Stop = std::convert::Infallible;

    #[implements("FR-060-AC-11", "FR-356-AC-10")]
    fn enter(
        &mut self,
        node: Self::Node,
        children: &mut Children<'_, Self::Node>,
    ) -> ControlFlow<Self::Stop, ()> {
        let PatternNode {
            pattern,
            expression,
            value,
        } = node;
        match pattern {
            syn::Pat::Ident(ident) => {
                self.uses.bind_pattern(pattern, value.shape.clone());
                self.uses.bind_local_type(pattern, value.local_type.clone());
                if let Some((_, subpattern)) = &ident.subpat {
                    children.push(PatternNode {
                        pattern: subpattern,
                        expression,
                        value,
                    });
                }
            }
            syn::Pat::Type(typed) => children.push(PatternNode {
                pattern: &typed.pat,
                expression,
                value: PatternValue {
                    shape: match self.uses.shape_of_type(&typed.ty) {
                        Inferred::Unknown => value.shape,
                        shape => shape,
                    },
                    local_type: self
                        .uses
                        .local_type_from_type(&typed.ty)
                        .or(value.local_type),
                },
            }),
            syn::Pat::Reference(reference) => children.push(PatternNode {
                pattern: &reference.pat,
                expression,
                value,
            }),
            syn::Pat::Paren(paren) => children.push(PatternNode {
                pattern: &paren.pat,
                expression,
                value,
            }),
            syn::Pat::Tuple(tuple) => match expression {
                Some(syn::Expr::Tuple(expressions))
                    if tuple.elems.len() == expressions.elems.len() =>
                {
                    for (pattern, expression) in tuple.elems.iter().zip(&expressions.elems) {
                        children.push(PatternNode {
                            pattern,
                            expression: Some(expression),
                            value: self.uses.binding_value(expression),
                        });
                    }
                }
                _ => {
                    for pattern in &tuple.elems {
                        children.push(PatternNode {
                            pattern,
                            expression: None,
                            value: PatternValue::default(),
                        });
                    }
                }
            },
            syn::Pat::Slice(slice) => {
                for pattern in &slice.elems {
                    children.push(PatternNode {
                        pattern,
                        expression: None,
                        value: PatternValue::default(),
                    });
                }
            }
            syn::Pat::Struct(structure) => {
                let variant = value.reference().as_ref().and_then(|owner| {
                    let resolved =
                        self.uses
                            .resolver
                            .resolve(&owner.package, &owner.path, UseNamespace::Type);
                    resolved
                        .targets
                        .iter()
                        .any(|owner| owner.kind == "enum")
                        .then(|| {
                            structure
                                .path
                                .segments
                                .last()
                                .expect("struct pattern path")
                                .ident
                                .to_string()
                        })
                });
                for field in &structure.fields {
                    let member = match &field.member {
                        syn::Member::Named(name) => name.to_string(),
                        syn::Member::Unnamed(index) => index.index.to_string(),
                    };
                    let member = variant
                        .as_ref()
                        .map_or(member.clone(), |variant| format!("{variant}::{member}"));
                    let projected = if let Some(owner) = &value.reference() {
                        self.uses.projected_type(owner, &member)
                    } else {
                        value
                            .local_type
                            .as_ref()
                            .and_then(|owner| {
                                self.uses
                                    .local_struct_fields
                                    .get(owner)?
                                    .get(&member)
                                    .cloned()
                            })
                            .map_or(Inferred::Unknown, Inferred::Provider)
                    };
                    children.push(PatternNode {
                        pattern: &field.pat,
                        expression: None,
                        value: PatternValue {
                            shape: projected,
                            local_type: None,
                        },
                    });
                }
            }
            syn::Pat::TupleStruct(tuple) => {
                if let (Inferred::Std(payload), 1) = (&value.shape, tuple.elems.len()) {
                    let kind = tuple
                        .path
                        .segments
                        .last()
                        .map(|segment| segment.ident.to_string());
                    if matches!(kind.as_deref(), Some("Some" | "Ok")) {
                        for pattern in &tuple.elems {
                            children.push(PatternNode {
                                pattern,
                                expression: None,
                                value: PatternValue {
                                    shape: (**payload).clone(),
                                    local_type: None,
                                },
                            });
                        }
                        return ControlFlow::Continue(());
                    }
                }
                if let Some(owner) = value.reference().as_ref().filter(|_| {
                    !tuple
                        .elems
                        .iter()
                        .any(|pattern| matches!(pattern, syn::Pat::Rest(_)))
                }) {
                    let variant = tuple
                        .path
                        .segments
                        .last()
                        .expect("tuple pattern path")
                        .ident
                        .to_string();
                    for (index, pattern) in tuple.elems.iter().enumerate() {
                        children.push(PatternNode {
                            pattern,
                            expression: None,
                            value: PatternValue {
                                shape: self
                                    .uses
                                    .projected_type(owner, &format!("{variant}::{index}")),
                                local_type: None,
                            },
                        });
                    }
                } else {
                    for pattern in &tuple.elems {
                        children.push(PatternNode {
                            pattern,
                            expression: None,
                            value: PatternValue::default(),
                        });
                    }
                }
            }
            syn::Pat::Or(or) => {
                for pattern in &or.cases {
                    children.push(PatternNode {
                        pattern,
                        expression,
                        value: value.clone(),
                    });
                }
            }
            _ => {}
        }
        ControlFlow::Continue(())
    }

    fn exit(&mut self, (): ()) -> ControlFlow<Self::Stop> {
        ControlFlow::Continue(())
    }
}

struct LocalStructCollector<'a, 'uses> {
    uses: &'a mut UseVisitor<'uses>,
}

impl<'ast> Visit<'ast> for LocalStructCollector<'_, '_> {
    #[implements("FR-060-AC-11")]
    fn visit_item_struct(&mut self, item: &'ast syn::ItemStruct) {
        self.uses
            .generic_types
            .push(generic_type_names(&item.generics));
        self.uses.record_local_struct(item);
        self.uses.generic_types.pop();
        syn::visit::visit_item_struct(self, item);
    }
}

struct MacroUseVisitor<'a, 'uses> {
    uses: &'a mut UseVisitor<'uses>,
}

impl<'ast> Visit<'ast> for MacroUseVisitor<'_, '_> {
    fn visit_expr_method_call(&mut self, method: &'ast syn::ExprMethodCall) {
        self.uses
            .add_member_reference(&method.receiver, &method.method.to_string());
        syn::visit::visit_expr_method_call(self, method);
    }

    fn visit_expr_field(&mut self, field: &'ast syn::ExprField) {
        if let syn::Member::Named(name) = &field.member {
            self.uses
                .add_member_reference(&field.base, &name.to_string());
        }
        syn::visit::visit_expr_field(self, field);
    }
}

/// Gives the `.0` / `.field` shorthand of a thiserror format argument its
/// `self` receiver, so the argument parses as an expression.
fn thiserror_shorthand_receivers(tokens: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    use proc_macro2::{Group, Ident, Spacing, Span, TokenTree};
    let mut output = Vec::new();
    let mut at_start = true;
    let mut iterator = tokens.into_iter().peekable();
    while let Some(token) = iterator.next() {
        match &token {
            TokenTree::Punct(punct)
                if punct.as_char() == '.'
                    && punct.spacing() == Spacing::Alone
                    && at_start
                    && matches!(
                        iterator.peek(),
                        Some(TokenTree::Ident(_) | TokenTree::Literal(_))
                    ) =>
            {
                output.push(TokenTree::Ident(Ident::new("self", Span::call_site())));
                output.push(token);
                at_start = false;
            }
            TokenTree::Group(group) => {
                let mut rewritten = Group::new(
                    group.delimiter(),
                    thiserror_shorthand_receivers(group.stream()),
                );
                rewritten.set_span(group.span());
                output.push(TokenTree::Group(rewritten));
                at_start = false;
            }
            TokenTree::Punct(punct) if punct.as_char() == ',' => {
                output.push(token);
                at_start = true;
            }
            _ => {
                output.push(token);
                at_start = false;
            }
        }
    }
    output.into_iter().collect()
}

impl<'ast> Visit<'ast> for UseVisitor<'_> {
    #[implements("FR-060-AC-11")]
    fn visit_expr_for_loop(&mut self, expression: &'ast syn::ExprForLoop) {
        self.visit_expr(&expression.expr);
        let element = match self.infer(&expression.expr) {
            Inferred::Sequence(payload) | Inferred::Iterator(payload) => *payload,
            _ => Inferred::Unknown,
        };
        self.with_scope();
        self.bind_destructure(
            &expression.pat,
            None,
            PatternValue {
                shape: element,
                local_type: None,
            },
        );
        self.visit_block(&expression.body);
        self.leave_scope();
    }
    #[implements("FR-060-AC-11")]
    fn visit_attribute(&mut self, attribute: &'ast syn::Attribute) {
        use syn::parse::Parser;
        if attribute.path().is_ident("error") {
            if let syn::Meta::List(list) = &attribute.meta {
                let parser =
                    syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated;
                if let Ok(arguments) =
                    parser.parse2(thiserror_shorthand_receivers(list.tokens.clone()))
                {
                    for argument in &arguments {
                        self.visit_expr(argument);
                    }
                }
            }
        }
        syn::visit::visit_attribute(self, attribute);
    }

    #[implements("FR-060-AC-11")]
    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        use syn::parse::Parser;
        let parser = syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated;
        if let Ok(expressions) = parser.parse2(mac.tokens.clone()) {
            let mut visitor = MacroUseVisitor { uses: self };
            for expression in &expressions {
                visitor.visit_expr(expression);
            }
        }
        self.record_path(&mac.path, UseNamespace::Macro);
        syn::visit::visit_path(self, &mac.path);
    }

    #[implements("FR-060-AC-11")]
    fn visit_path(&mut self, path: &'ast syn::Path) {
        self.record_path(path, UseNamespace::Type);
        syn::visit::visit_path(self, path);
    }

    #[implements("FR-060-AC-11")]
    fn visit_expr_path(&mut self, expression: &'ast syn::ExprPath) {
        for attribute in &expression.attrs {
            self.visit_attribute(attribute);
        }
        if let Some(qself) = &expression.qself {
            self.visit_qself(qself);
        }
        self.record_path(&expression.path, UseNamespace::Value);
        syn::visit::visit_path(self, &expression.path);
    }

    #[implements("FR-060-AC-11")]
    fn visit_item_struct(&mut self, item: &'ast syn::ItemStruct) {
        self.generic_types.push(generic_type_names(&item.generics));
        self.record_local_struct(item);
        syn::visit::visit_item_struct(self, item);
        self.generic_types.pop();
    }

    #[implements("FR-060-AC-11")]
    fn visit_item_enum(&mut self, item: &'ast syn::ItemEnum) {
        self.generic_types.push(generic_type_names(&item.generics));
        syn::visit::visit_item_enum(self, item);
        self.generic_types.pop();
    }

    #[implements("FR-060-AC-11")]
    fn visit_item_union(&mut self, item: &'ast syn::ItemUnion) {
        self.generic_types.push(generic_type_names(&item.generics));
        syn::visit::visit_item_union(self, item);
        self.generic_types.pop();
    }

    #[implements("FR-060-AC-11")]
    fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
        self.generic_types.push(generic_type_names(&item.generics));
        syn::visit::visit_item_trait(self, item);
        self.generic_types.pop();
    }

    #[implements("FR-060-AC-11")]
    fn visit_item_type(&mut self, item: &'ast syn::ItemType) {
        self.generic_types.push(generic_type_names(&item.generics));
        syn::visit::visit_item_type(self, item);
        self.generic_types.pop();
    }

    #[implements("FR-060-AC-11")]
    fn visit_file(&mut self, file: &'ast syn::File) {
        self.type_scopes
            .push(TypeScope::from_items(true, &file.items));
        syn::visit::visit_file(self, file);
        self.type_scopes.pop();
    }

    #[implements("FR-060-AC-11")]
    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        let inherited = std::mem::take(&mut self.generic_types);
        let items = item.content.as_ref().map(|(_, items)| items);
        if let Some(items) = items {
            self.type_scopes.push(TypeScope::from_items(true, items));
        }
        syn::visit::visit_item_mod(self, item);
        if items.is_some() {
            self.type_scopes.pop();
        }
        self.generic_types = inherited;
    }

    #[implements("FR-060-AC-11")]
    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        self.generic_types.push(generic_type_names(&item.generics));
        if let Some((_, trait_path, _)) = &item.trait_ {
            if let Some(reference) = self.resolve_path(trait_path) {
                for member in &item.items {
                    let name = match member {
                        syn::ImplItem::Fn(function) => Some(function.sig.ident.to_string()),
                        syn::ImplItem::Const(constant) => Some(constant.ident.to_string()),
                        syn::ImplItem::Type(associated) => Some(associated.ident.to_string()),
                        _ => None,
                    };
                    if let Some(name) = name {
                        let mut member_reference = reference.clone();
                        member_reference.path.push(name);
                        let path = member_reference.path.join("::");
                        if self
                            .item_index
                            .get(&(member_reference.package.clone(), path))
                            .is_some_and(|items| items.iter().any(|item| item.kind == "trait-item"))
                        {
                            self.references.insert(WorkspaceUse {
                                reference: member_reference,
                                namespace: UseNamespace::Any,
                                inferred: false,
                            });
                        }
                    }
                }
            }
        }
        syn::visit::visit_item_impl(self, item);
        self.generic_types.pop();
    }

    #[implements("FR-060-AC-11")]
    fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
        self.enter_signature(&item.sig);
        syn::visit::visit_item_fn(self, item);
        self.leave_signature();
    }

    #[implements("FR-060-AC-11")]
    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        self.enter_signature(&item.sig);
        syn::visit::visit_impl_item_fn(self, item);
        self.leave_signature();
    }

    #[implements("FR-060-AC-11")]
    fn visit_trait_item_fn(&mut self, item: &'ast syn::TraitItemFn) {
        self.enter_signature(&item.sig);
        syn::visit::visit_trait_item_fn(self, item);
        self.leave_signature();
    }

    fn visit_block(&mut self, block: &'ast syn::Block) {
        self.with_scope();
        self.type_scopes.push(TypeScope::from_items(
            false,
            block.stmts.iter().filter_map(|statement| match statement {
                syn::Stmt::Item(item) => Some(item),
                _ => None,
            }),
        ));
        syn::visit::visit_block(self, block);
        self.type_scopes.pop();
        self.leave_scope();
    }

    #[implements("FR-060-AC-11")]
    fn visit_local(&mut self, local: &'ast syn::Local) {
        let field_bindings = local.init.as_ref().and_then(|init| {
            let syn::Expr::Struct(structure) = init.expr.as_ref() else {
                return None;
            };
            let fields: BTreeMap<_, _> = structure
                .fields
                .iter()
                .filter_map(|field| {
                    let syn::Member::Named(name) = &field.member else {
                        return None;
                    };
                    let reference = match &field.expr {
                        syn::Expr::Struct(value) => self.resolve_path(&value.path),
                        _ => self.binding(&field.expr),
                    }?;
                    self.type_paths
                        .contains(&reference)
                        .then(|| (name.to_string(), reference))
                })
                .collect();
            (!fields.is_empty()).then_some(fields)
        });
        let local_type = match &local.pat {
            syn::Pat::Type(pattern) => self.local_type_from_type(&pattern.ty),
            _ => None,
        }
        .or_else(|| {
            local
                .init
                .as_ref()
                .and_then(|init| self.binding_value(&init.expr).local_type)
        });
        let shape = match &local.pat {
            syn::Pat::Type(pattern) => self.shape_of_type(&pattern.ty),
            _ => Inferred::Unknown,
        };
        let shape = match shape {
            Inferred::Unknown => local
                .init
                .as_ref()
                .map_or(Inferred::Unknown, |init| self.infer(&init.expr)),
            shape => shape,
        };
        if let Some(init) = &local.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
        if let (Some(name), Some(scope)) =
            (pattern_name(&local.pat), self.field_bindings.last_mut())
        {
            scope.insert(name, field_bindings);
        }
        self.bind_local_type(&local.pat, local_type.clone());
        self.bind_destructure(
            &local.pat,
            local.init.as_ref().map(|init| init.expr.as_ref()),
            PatternValue { shape, local_type },
        );
        for attribute in &local.attrs {
            self.visit_attribute(attribute);
        }
        self.visit_pat(&local.pat);
    }

    #[implements("FR-060-AC-11")]
    fn visit_fn_arg(&mut self, argument: &'ast syn::FnArg) {
        let attributes = match argument {
            syn::FnArg::Typed(argument) => &argument.attrs,
            syn::FnArg::Receiver(receiver) => &receiver.attrs,
        };
        if !crate::walk::has_cfg_test(attributes) {
            syn::visit::visit_fn_arg(self, argument);
        }
    }

    #[implements("FR-060-AC-11")]
    fn visit_expr_match(&mut self, expression: &'ast syn::ExprMatch) {
        self.visit_expr(&expression.expr);
        for arm in &expression.arms {
            self.with_scope();
            self.bind_destructure(
                &arm.pat,
                Some(&expression.expr),
                self.binding_value(&expression.expr),
            );
            syn::visit::visit_arm(self, arm);
            self.leave_scope();
        }
    }

    #[implements("FR-060-AC-11")]
    fn visit_expr_let(&mut self, expression: &'ast syn::ExprLet) {
        self.bind_destructure(
            &expression.pat,
            Some(&expression.expr),
            self.binding_value(&expression.expr),
        );
        syn::visit::visit_expr_let(self, expression);
    }

    #[implements("FR-060-AC-11")]
    fn visit_expr_if(&mut self, expression: &'ast syn::ExprIf) {
        self.with_scope();
        self.visit_expr(&expression.cond);
        self.visit_block(&expression.then_branch);
        self.leave_scope();
        if let Some((_, branch)) = &expression.else_branch {
            self.visit_expr(branch);
        }
    }

    #[implements("FR-060-AC-11")]
    fn visit_expr_while(&mut self, expression: &'ast syn::ExprWhile) {
        self.with_scope();
        self.visit_expr(&expression.cond);
        self.visit_block(&expression.body);
        self.leave_scope();
    }

    fn visit_expr_method_call(&mut self, method: &'ast syn::ExprMethodCall) {
        self.add_member_reference(&method.receiver, &method.method.to_string());
        syn::visit::visit_expr_method_call(self, method);
    }

    #[implements("FR-060-AC-11")]
    fn visit_expr_struct(&mut self, structure: &'ast syn::ExprStruct) {
        if let Some(mut owner) = self.resolve_path(&structure.path) {
            for field in &structure.fields {
                if let syn::Member::Named(name) = &field.member {
                    owner.path.push(name.to_string());
                    self.references.insert(WorkspaceUse {
                        reference: owner.clone(),
                        namespace: UseNamespace::Value,
                        inferred: false,
                    });
                    owner.path.pop();
                }
            }
        }
        for attribute in &structure.attrs {
            self.visit_attribute(attribute);
        }
        if let Some(qself) = &structure.qself {
            self.visit_qself(qself);
        }
        self.record_path(&structure.path, UseNamespace::Type);
        syn::visit::visit_path(self, &structure.path);
        for field in &structure.fields {
            self.visit_field_value(field);
        }
        if let Some(rest) = &structure.rest {
            self.visit_expr(rest);
        }
    }

    fn visit_expr_field(&mut self, field: &'ast syn::ExprField) {
        if let syn::Member::Named(name) = &field.member {
            self.add_member_reference(&field.base, &name.to_string());
        }
        syn::visit::visit_expr_field(self, field);
    }
}

fn pattern_name(pattern: &syn::Pat) -> Option<String> {
    match pattern {
        syn::Pat::Ident(pattern) => Some(pattern.ident.to_string()),
        syn::Pat::Type(pattern) => pattern_name(&pattern.pat),
        syn::Pat::Reference(pattern) => pattern_name(&pattern.pat),
        _ => None,
    }
}

fn index_items(items: &BTreeMap<ApiKey, ApiItem>) -> ItemIndex {
    let mut index = ItemIndex::new();
    for item in items.values() {
        index
            .entry((item.key.package.clone(), item.key.path.clone()))
            .or_default()
            .push(item.key.clone());
    }
    index
}

fn trait_items_by_owner(index: &ItemIndex) -> BTreeMap<Reference, Vec<Reference>> {
    let mut owners = BTreeMap::<Reference, Vec<Reference>>::new();
    for ((package, path), items) in index {
        if !items.iter().any(|item| item.kind == "trait-item") {
            continue;
        }
        let Some((owner, _)) = path.rsplit_once("::") else {
            continue;
        };
        owners
            .entry(Reference {
                package: package.clone(),
                path: owner.split("::").map(str::to_owned).collect(),
                glob: false,
            })
            .or_default()
            .push(Reference {
                package: package.clone(),
                path: path.split("::").map(str::to_owned).collect(),
                glob: false,
            });
    }
    owners
}

#[derive(Default)]
struct ResolvedUse {
    targets: BTreeSet<ApiKey>,
    used: BTreeSet<ApiKey>,
}

impl ResolvedUse {
    #[implements("FR-060-AC-11")]
    fn extend(&mut self, mut other: Self) {
        self.targets.append(&mut other.targets);
        self.used.append(&mut other.used);
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum ResolutionMode {
    Public,
    Internal,
    Probe,
}

type MemberQuery = (String, Vec<String>, String, UseNamespace, ResolutionMode);

#[derive(Default)]
struct ScopeBindings<'a> {
    named: BTreeMap<String, Vec<&'a Reexport>>,
    globs: Vec<&'a Reexport>,
}

struct WorkspaceResolver<'a> {
    definitions: BTreeMap<(String, String), Vec<ApiItem>>,
    impl_owners: BTreeSet<(String, Vec<String>)>,
    modules: BTreeSet<(String, Vec<String>)>,
    exports: BTreeMap<(String, Vec<String>), ScopeBindings<'a>>,
    packages: BTreeMap<&'a str, &'a Package>,
}

impl<'a> WorkspaceResolver<'a> {
    #[implements("FR-060-AC-11")]
    fn standard_vec_path(&self, package: &str, candidates: &[Reference]) -> bool {
        let standard = |path: &[String]| {
            let path: Vec<_> = path.iter().map(logical_name).collect();
            matches!(path.as_slice(), [root, module, name]
                if matches!(root.as_str(), "std" | "alloc") && module == "vec" && name == "Vec")
        };
        for candidate in candidates {
            if candidate.package != package {
                return false;
            }
            let Some((name, module)) = candidate.path.split_last() else {
                continue;
            };
            if let Some(bindings) = self
                .exports
                .get(&(package.into(), module.to_vec()))
                .and_then(|scope| scope.named.get(name))
            {
                return bindings.len() == 1 && standard(&bindings[0].source);
            }
            if standard(&candidate.path) {
                return true;
            }
        }
        candidates.iter().all(|candidate| {
            candidate
                .path
                .last()
                .is_some_and(|name| logical_name(name) == "Vec")
        })
    }

    #[implements("FR-060-AC-11")]
    fn new(
        packages: &'a [Package],
        exports: &'a [Reexport],
        items: &BTreeMap<ApiKey, ApiItem>,
        modules: &ModuleIndex,
    ) -> Self {
        let mut definitions = BTreeMap::<_, Vec<_>>::new();
        for item in items.values().filter(|item| item.resolution) {
            definitions
                .entry((item.key.package.clone(), item.key.path.clone()))
                .or_default()
                .push(item.clone());
        }
        let mut by_module = BTreeMap::<_, ScopeBindings<'a>>::new();
        for export in exports.iter().filter(|export| export.resolution) {
            let scope = by_module
                .entry((export.package.clone(), export.module.clone()))
                .or_default();
            if export.glob {
                scope.globs.push(export);
            } else if let Some(name) = export.alias.as_ref().or_else(|| export.source.last()) {
                scope.named.entry(name.clone()).or_default().push(export);
            }
        }
        let mut resolver = Self {
            definitions,
            impl_owners: items
                .values()
                .filter(|item| item.resolution && item.key.kind == "method")
                .map(|item| {
                    (
                        item.key.package.clone(),
                        item.path[..item.path.len() - 1].to_vec(),
                    )
                })
                .collect(),
            modules: modules.clone(),
            exports: by_module,
            packages: packages
                .iter()
                .map(|package| (package.name.as_str(), package))
                .collect(),
        };
        let mut associated = Vec::new();
        for item in items
            .values()
            .filter(|item| item.resolution && item.key.kind == "method")
        {
            let (name, owner) = item.path.split_last().expect("method has an owner");
            for target in resolver
                .resolve(&item.key.package, owner, UseNamespace::Type)
                .targets
            {
                associated.push((
                    (target.package, format!("{}::{name}", target.path)),
                    item.clone(),
                ));
            }
        }
        for (lookup, item) in associated {
            resolver.definitions.entry(lookup).or_default().push(item);
        }
        resolver
    }

    #[implements("FR-060-AC-11")]
    fn resolve(&self, package: &str, path: &[String], namespace: UseNamespace) -> ResolvedUse {
        self.resolve_with_mode(package, path, namespace, ResolutionMode::Internal)
    }

    #[implements("FR-060-AC-11")]
    fn resolve_with_mode(
        &self,
        package: &str,
        path: &[String],
        namespace: UseNamespace,
        mode: ResolutionMode,
    ) -> ResolvedUse {
        self.evaluate(LookupNode::Path {
            package: package.to_owned(),
            path: path.to_vec(),
            namespace,
            mode,
        })
    }

    #[implements("FR-060-AC-11")]
    fn public_binding(&self, package: &str, path: &[String]) -> ResolvedUse {
        let Some((name, parent)) = path.split_last() else {
            return ResolvedUse::default();
        };
        let owner = self.resolve(package, parent, UseNamespace::Type);
        self.evaluate(LookupNode::Consume {
            resolution: ResolvedUse {
                targets: owner.targets,
                used: BTreeSet::new(),
            },
            path: vec![name.clone()],
            position: 0,
            namespace: UseNamespace::Any,
            mode: ResolutionMode::Public,
        })
    }

    #[implements("FR-060-AC-11")]
    fn source(
        &self,
        export: &Reexport,
        namespace: UseNamespace,
        mode: ResolutionMode,
    ) -> ResolvedUse {
        self.evaluate(LookupNode::Source {
            export: export.clone(),
            namespace,
            mode,
        })
    }

    #[implements("FR-060-AC-11", "FR-356-AC-10")]
    fn evaluate(&self, node: LookupNode) -> ResolvedUse {
        let mut lookup = LookupWalk {
            resolver: self,
            results: Vec::new(),
            visiting: BTreeSet::new(),
        };
        let ControlFlow::Continue(()) = walk(&mut lookup, node);
        lookup.pop().value
    }

    #[implements("FR-060-AC-11")]
    fn direct_binding(&self, query: &MemberQuery) -> ResolvedUse {
        let (package, module, name, namespace, mode) = query;
        let mut path = module.clone();
        path.push(name.clone());
        let mut direct = ResolvedUse::default();
        if let Some(items) = self.definitions.get(&(package.clone(), path.join("::"))) {
            direct.targets.extend(
                items
                    .iter()
                    .filter(|item| item.namespaces.accepts(*namespace))
                    .map(|item| item.key.clone()),
            );
        }
        if direct.targets.is_empty()
            && *namespace == UseNamespace::Type
            && *mode != ResolutionMode::Public
            && self.modules.contains(&(package.clone(), path.clone()))
        {
            direct.targets.insert(ApiKey {
                package: package.clone(),
                kind: "module".to_owned(),
                path: path.join("::"),
            });
        }
        direct.used.extend(direct.targets.iter().cloned());
        direct
    }
}

#[derive(Default)]
struct LookupResult {
    value: ResolvedUse,
    hidden: bool,
}

enum LookupNode {
    Path {
        package: String,
        path: Vec<String>,
        namespace: UseNamespace,
        mode: ResolutionMode,
    },
    Consume {
        resolution: ResolvedUse,
        path: Vec<String>,
        position: usize,
        namespace: UseNamespace,
        mode: ResolutionMode,
    },
    AfterMembers {
        used: BTreeSet<ApiKey>,
        path: Vec<String>,
        position: usize,
        namespace: UseNamespace,
        mode: ResolutionMode,
        count: usize,
    },
    Member(MemberQuery),
    MemberBody(MemberQuery),
    FinishMember(MemberQuery),
    Explicit {
        export: Reexport,
        alias: ApiKey,
        namespace: UseNamespace,
        mode: ResolutionMode,
    },
    AfterExplicit {
        export: Reexport,
        alias: ApiKey,
        mode: ResolutionMode,
    },
    AfterProbe {
        export: Reexport,
        alias: ApiKey,
        mode: ResolutionMode,
        target: ResolvedUse,
    },
    AfterExplicitGroup {
        query: MemberQuery,
        count: usize,
    },
    AfterGlobGroup {
        query: MemberQuery,
        count: usize,
    },
    Glob {
        export: Reexport,
        alias: ApiKey,
        namespace: UseNamespace,
        mode: ResolutionMode,
    },
    AfterGlobSource {
        alias: ApiKey,
        namespace: UseNamespace,
        mode: ResolutionMode,
    },
    AfterGlobMembers {
        used: BTreeSet<ApiKey>,
        alias: ApiKey,
        count: usize,
    },
    Source {
        export: Reexport,
        namespace: UseNamespace,
        mode: ResolutionMode,
    },
    AfterSource {
        export: Reexport,
        namespace: UseNamespace,
        mode: ResolutionMode,
    },
    Group(usize),
}

struct LookupWalk<'r, 'a> {
    resolver: &'r WorkspaceResolver<'a>,
    results: Vec<LookupResult>,
    visiting: BTreeSet<MemberQuery>,
}

impl LookupWalk<'_, '_> {
    #[implements("FR-060-AC-11")]
    fn push(&mut self, value: ResolvedUse) {
        self.results.push(LookupResult {
            value,
            hidden: false,
        });
    }

    #[implements("FR-060-AC-11")]
    fn pop(&mut self) -> LookupResult {
        // Every evaluation produces one result before its continuation runs.
        self.results
            .pop()
            .expect("resolver evaluation produces one result")
    }

    #[implements("FR-060-AC-11")]
    fn take(&mut self, count: usize) -> LookupResult {
        let start = self
            .results
            .len()
            .checked_sub(count)
            .expect("resolver children produce their results");
        let mut result = LookupResult::default();
        for child in self.results.split_off(start) {
            result.hidden |= child.hidden;
            result.value.extend(child.value);
        }
        result
    }

    #[implements("FR-060-AC-11")]
    fn finish_explicit(
        &mut self,
        export: &Reexport,
        alias: ApiKey,
        mode: ResolutionMode,
        mut target: ResolvedUse,
    ) {
        if target.targets.is_empty() {
            self.push(ResolvedUse::default());
        } else if !export.public && mode == ResolutionMode::Public {
            self.results.push(LookupResult {
                value: ResolvedUse::default(),
                hidden: true,
            });
        } else {
            target.used.insert(alias);
            self.push(target);
        }
    }

    #[implements("FR-060-AC-11")]
    fn alias(query: &MemberQuery) -> ApiKey {
        let mut path = query.1.clone();
        path.push(query.2.clone());
        ApiKey {
            package: query.0.clone(),
            kind: "reexport".to_owned(),
            path: path.join("::"),
        }
    }
}

impl Walk for LookupWalk<'_, '_> {
    type Node = LookupNode;
    type Frame = ();
    type Stop = std::convert::Infallible;

    #[implements("FR-060-AC-11", "FR-356-AC-10")]
    fn enter(
        &mut self,
        node: LookupNode,
        children: &mut Children<'_, LookupNode>,
    ) -> ControlFlow<Self::Stop, ()> {
        match node {
            LookupNode::Path {
                package,
                path,
                namespace,
                mode,
            } => {
                if path.is_empty() && matches!(namespace, UseNamespace::Value | UseNamespace::Macro)
                {
                    self.push(ResolvedUse::default());
                } else {
                    let root = ApiKey {
                        package,
                        kind: "module".to_owned(),
                        path: String::new(),
                    };
                    children.push(LookupNode::Consume {
                        resolution: ResolvedUse {
                            targets: BTreeSet::from([root]),
                            used: BTreeSet::new(),
                        },
                        path,
                        position: 0,
                        namespace,
                        mode,
                    });
                }
            }
            LookupNode::Consume {
                resolution,
                path,
                position,
                namespace,
                mode,
            } => {
                if position == path.len() {
                    self.push(resolution);
                } else {
                    let current = if position + 1 == path.len() {
                        namespace
                    } else {
                        UseNamespace::Type
                    };
                    let mut count = 0;
                    for owner in resolution.targets {
                        if matches!(
                            owner.kind.as_str(),
                            "module"
                                | "struct"
                                | "enum"
                                | "union"
                                | "type"
                                | "trait"
                                | "variant"
                                | "reexport"
                        ) {
                            let module = if owner.path.is_empty() {
                                Vec::new()
                            } else {
                                owner.path.split("::").map(str::to_owned).collect()
                            };
                            children.push(LookupNode::Member((
                                owner.package,
                                module,
                                path[position].clone(),
                                current,
                                mode,
                            )));
                            count += 1;
                        }
                    }
                    children.push(LookupNode::AfterMembers {
                        used: resolution.used,
                        path,
                        position,
                        namespace,
                        mode,
                        count,
                    });
                }
            }
            LookupNode::AfterMembers {
                mut used,
                path,
                position,
                namespace,
                mode,
                count,
            } => {
                let mut next = self.take(count).value;
                next.used.append(&mut used);
                if next.targets.is_empty() {
                    self.push(next);
                } else {
                    next.used.extend(next.targets.iter().cloned());
                    children.push(LookupNode::Consume {
                        resolution: next,
                        path,
                        position: position + 1,
                        namespace,
                        mode,
                    });
                }
            }
            LookupNode::Member(query) => {
                if query.3 == UseNamespace::Any {
                    for namespace in [UseNamespace::Type, UseNamespace::Value, UseNamespace::Macro]
                    {
                        let mut concrete = query.clone();
                        concrete.3 = namespace;
                        children.push(LookupNode::Member(concrete));
                    }
                    children.push(LookupNode::Group(3));
                } else if self.visiting.insert(query.clone()) {
                    children.push(LookupNode::MemberBody(query.clone()));
                    children.push(LookupNode::FinishMember(query));
                } else {
                    self.push(ResolvedUse::default());
                }
            }
            LookupNode::MemberBody(query) => {
                let direct = self.resolver.direct_binding(&query);
                if !direct.targets.is_empty() {
                    self.push(direct);
                } else {
                    let mut count = 0;
                    if let Some(scope) = self
                        .resolver
                        .exports
                        .get(&(query.0.clone(), query.1.clone()))
                    {
                        if let Some(exports) = scope.named.get(&query.2) {
                            for export in exports {
                                children.push(LookupNode::Explicit {
                                    export: (**export).clone(),
                                    alias: Self::alias(&query),
                                    namespace: query.3,
                                    mode: query.4,
                                });
                                count += 1;
                            }
                        }
                    }
                    children.push(LookupNode::AfterExplicitGroup { query, count });
                }
            }
            LookupNode::FinishMember(query) => {
                self.visiting.remove(&query);
            }
            LookupNode::Explicit {
                export,
                alias,
                namespace,
                mode,
            } => {
                children.push(LookupNode::Source {
                    export: export.clone(),
                    namespace,
                    mode,
                });
                children.push(LookupNode::AfterExplicit {
                    export,
                    alias,
                    mode,
                });
            }
            LookupNode::AfterExplicit {
                export,
                alias,
                mode,
            } => {
                let target = self.pop().value;
                if target.targets.is_empty() && mode != ResolutionMode::Probe {
                    children.push(LookupNode::Source {
                        export: export.clone(),
                        namespace: UseNamespace::Any,
                        mode: ResolutionMode::Probe,
                    });
                    children.push(LookupNode::AfterProbe {
                        export,
                        alias,
                        mode,
                        target,
                    });
                } else {
                    self.finish_explicit(&export, alias, mode, target);
                }
            }
            LookupNode::AfterProbe {
                export,
                alias,
                mode,
                mut target,
            } => {
                if self.pop().value.targets.is_empty() {
                    target.targets.insert(alias.clone());
                }
                self.finish_explicit(&export, alias, mode, target);
            }
            LookupNode::AfterExplicitGroup { query, count } => {
                let explicit = self.take(count);
                if explicit.hidden || !explicit.value.targets.is_empty() {
                    self.results.push(explicit);
                } else {
                    let mut count = 0;
                    if let Some(scope) = self
                        .resolver
                        .exports
                        .get(&(query.0.clone(), query.1.clone()))
                    {
                        for export in scope
                            .globs
                            .iter()
                            .filter(|export| export.public || query.4 != ResolutionMode::Public)
                        {
                            children.push(LookupNode::Glob {
                                export: (**export).clone(),
                                alias: Self::alias(&query),
                                namespace: query.3,
                                mode: query.4,
                            });
                            count += 1;
                        }
                    }
                    children.push(LookupNode::AfterGlobGroup { query, count });
                }
            }
            LookupNode::AfterGlobGroup { query, count } => {
                let mut result = self.take(count);
                if result.value.targets.is_empty()
                    && query.3 == UseNamespace::Type
                    && self.resolver.impl_owners.contains(&(
                        query.0.clone(),
                        query.1.iter().cloned().chain([query.2.clone()]).collect(),
                    ))
                {
                    let mut owner = Self::alias(&query);
                    owner.kind = "type".to_owned();
                    result.value.targets.insert(owner);
                }
                self.results.push(result);
            }
            LookupNode::Glob {
                export,
                alias,
                namespace,
                mode,
            } => {
                children.push(LookupNode::Source {
                    export,
                    namespace: UseNamespace::Type,
                    mode,
                });
                children.push(LookupNode::AfterGlobSource {
                    alias,
                    namespace,
                    mode,
                });
            }
            LookupNode::AfterGlobSource {
                alias,
                namespace,
                mode,
            } => {
                let source = self.pop().value;
                let name = alias
                    .path
                    .rsplit("::")
                    .next()
                    .expect("binding has a name")
                    .to_owned();
                let count = source.targets.len();
                for owner in source.targets {
                    let module = if owner.path.is_empty() {
                        Vec::new()
                    } else {
                        owner.path.split("::").map(str::to_owned).collect()
                    };
                    children.push(LookupNode::Member((
                        owner.package,
                        module,
                        name.clone(),
                        namespace,
                        mode,
                    )));
                }
                children.push(LookupNode::AfterGlobMembers {
                    used: source.used,
                    alias,
                    count,
                });
            }
            LookupNode::AfterGlobMembers {
                mut used,
                alias,
                count,
            } => {
                let mut target = self.take(count).value;
                if !target.targets.is_empty() {
                    target.used.append(&mut used);
                    target.used.insert(alias);
                }
                self.push(target);
            }
            LookupNode::Source {
                export,
                namespace,
                mode,
            } => {
                let mode = if mode == ResolutionMode::Probe {
                    mode
                } else {
                    ResolutionMode::Internal
                };
                if let Some(package) = self.resolver.packages.get(export.package.as_str()) {
                    if let Some(dependency) = export
                        .source
                        .first()
                        .and_then(|name| package.dependencies.get(name))
                    {
                        children.push(LookupNode::Path {
                            package: dependency.clone(),
                            path: export.source[1..].to_vec(),
                            namespace,
                            mode,
                        });
                    } else {
                        let path =
                            if export.source.first().is_some_and(|name| {
                                matches!(name.as_str(), "crate" | "self" | "super")
                            }) {
                                normalize_use_path(&export.module, &export.source)
                            } else {
                                export
                                    .module
                                    .iter()
                                    .chain(&export.source)
                                    .cloned()
                                    .collect()
                            };
                        children.push(LookupNode::Path {
                            package: export.package.clone(),
                            path,
                            namespace,
                            mode,
                        });
                        children.push(LookupNode::AfterSource {
                            export,
                            namespace,
                            mode,
                        });
                    }
                } else {
                    self.push(ResolvedUse::default());
                }
            }
            LookupNode::AfterSource {
                export,
                namespace,
                mode,
            } => {
                let target = self.pop().value;
                if !target.targets.is_empty()
                    || export.module.is_empty()
                    || export
                        .source
                        .first()
                        .is_some_and(|name| matches!(name.as_str(), "crate" | "self" | "super"))
                {
                    self.push(target);
                } else {
                    children.push(LookupNode::Path {
                        package: export.package,
                        path: export.source,
                        namespace,
                        mode,
                    });
                }
            }
            LookupNode::Group(count) => {
                let result = self.take(count);
                self.results.push(result);
            }
        }
        ControlFlow::Continue(())
    }

    fn exit(&mut self, (): ()) -> ControlFlow<Self::Stop> {
        ControlFlow::Continue(())
    }
}

#[implements("FR-060-AC-11")]
fn mark_reference(
    index: &ItemIndex,
    items: &BTreeMap<ApiKey, ApiItem>,
    resolver: &WorkspaceResolver<'_>,
    usage: &WorkspaceUse,
    used: &mut BTreeSet<ApiKey>,
) {
    let reference = &usage.reference;
    let mode = if usage.inferred {
        ResolutionMode::Internal
    } else {
        ResolutionMode::Public
    };
    if reference.glob {
        let owner = resolver.resolve_with_mode(
            &reference.package,
            &reference.path,
            UseNamespace::Type,
            mode,
        );
        used.extend(owner.used);
        let mut prefixes = BTreeSet::from([(reference.package.clone(), reference.path.join("::"))]);
        prefixes.extend(
            owner
                .targets
                .into_iter()
                .map(|owner| (owner.package, owner.path)),
        );
        for ((package, path), keys) in index {
            if prefixes.iter().any(|(owner, prefix)| {
                package == owner
                    && (prefix.is_empty()
                        || path == prefix
                        || path
                            .strip_prefix(prefix)
                            .is_some_and(|suffix| suffix.starts_with("::")))
            }) {
                used.extend(keys.iter().cloned());
            }
        }
        return;
    }
    let resolved =
        resolver.resolve_with_mode(&reference.package, &reference.path, usage.namespace, mode);
    used.extend(resolved.used);
    for length in 1..=reference.path.len() {
        let path = reference.path[..length].join("::");
        if let Some(keys) = index.get(&(reference.package.clone(), path)) {
            let namespace = if length == reference.path.len() {
                usage.namespace
            } else {
                UseNamespace::Type
            };
            let targets = resolver
                .resolve_with_mode(
                    &reference.package,
                    &reference.path[..length],
                    namespace,
                    mode,
                )
                .targets;
            for key in keys {
                if items
                    .get(key)
                    .and_then(|item| item.alias_of.as_ref())
                    .is_some_and(|target| targets.contains(target))
                {
                    used.insert(key.clone());
                }
            }
        }
    }
}

struct Baseline {
    origin: BTreeSet<ApiKey>,
    active: BTreeSet<ApiKey>,
    replacements: BTreeMap<ApiKey, ApiKey>,
}

fn parse_baseline(text: &str) -> Result<Baseline, String> {
    let mut origin = BTreeSet::new();
    let mut active = BTreeSet::new();
    let mut replacements = BTreeMap::new();
    for (line_number, line) in text.lines().enumerate() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let mut columns = line.split('\t');
        let section = columns.next().unwrap_or_default();
        let package = columns.next().filter(|value| !value.is_empty());
        let kind = columns.next().filter(|value| !value.is_empty());
        let path = columns.next().filter(|value| !value.is_empty());
        let (Some(package), Some(kind), Some(path)) = (package, kind, path) else {
            return Err(invalid_baseline(line_number + 1));
        };
        let key = ApiKey {
            package: package.to_owned(),
            kind: kind.to_owned(),
            path: path.to_owned(),
        };
        let replacement = match (section, columns.next()) {
            ("baseline", Some("replaces")) => {
                let (Some(package), Some(kind), Some(path)) =
                    (columns.next(), columns.next(), columns.next())
                else {
                    return Err(invalid_baseline(line_number + 1));
                };
                Some(ApiKey {
                    package: package.to_owned(),
                    kind: kind.to_owned(),
                    path: path.to_owned(),
                })
            }
            (_, None) => None,
            _ => return Err(invalid_baseline(line_number + 1)),
        };
        if columns.next().is_some() || (section == "origin" && replacement.is_some()) {
            return Err(invalid_baseline(line_number + 1));
        }
        let rows = match section {
            "origin" => &mut origin,
            "baseline" => &mut active,
            _ => return Err(invalid_baseline(line_number + 1)),
        };
        if !rows.insert(key.clone()) {
            return Err(invalid_baseline(line_number + 1));
        }
        if let Some(origin) = replacement {
            replacements.insert(key, origin);
        }
    }
    if replacements.keys().any(|key| origin.contains(key)) {
        return Err(
            "public-surface: an origin baseline row cannot be marked as a replacement".into(),
        );
    }
    Ok(Baseline {
        origin,
        active,
        replacements,
    })
}

fn invalid_baseline(line: usize) -> String {
    format!("public-surface: malformed or duplicate baseline row at line {line}")
}

#[cfg(test)]
mod tests {
    use super::{
        check_with_baseline, check_with_origin_and_baseline, engine_homes_replacement_is_planned,
        extracted_source_package, has_test_support, planned_owner, replay_base_origin_aliases,
        replay_replacement_is_planned, replay_split_assignments, same_replacement_item,
        scan_public_surface, source_split_replacement_is_planned, ApiItem, ApiKey,
        BindingNamespaces, ModuleIndex, Package, PlannedSourcePaths, Reexport, UseNamespace,
        WorkspaceResolver,
    };
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;
    use std::fs;
    use std::io::Write;

    #[test]
    #[trace("FR-060-AC-11")]
    fn last_replacement_refuses_unattributed_delta_before_writes() {
        let frozen =
            super::parse_baseline(&format!("{}{}", super::FROZEN_ORIGIN, super::BASELINE)).unwrap();
        let authorized: Vec<_> = super::AUTHORIZED_GLOB_ADDITIONS
            .iter()
            .map(|(package, kind, path)| ApiKey {
                package: (*package).into(),
                kind: (*kind).into(),
                path: (*path).into(),
            })
            .collect();
        for case in 0..3 {
            let root = tempfile::tempdir().unwrap();
            let metadata = root.path().join("tools/arch-lint");
            fs::create_dir_all(&metadata).unwrap();
            fs::write(metadata.join("public-surface.baseline"), super::BASELINE).unwrap();
            fs::write(metadata.join("public-surface.origin"), super::FROZEN_ORIGIN).unwrap();
            let mut observed: BTreeMap<_, _> = frozen
                .active
                .iter()
                .chain(&authorized)
                .cloned()
                .map(|key| (key, super::NO_FOREIGN_REASON))
                .collect();
            match case {
                0 => {
                    observed.remove(&authorized[0]);
                }
                1 => {
                    observed.insert(
                        ApiKey {
                            package: "unattributed".into(),
                            kind: "function".into(),
                            path: "extra".into(),
                        },
                        super::NO_FOREIGN_REASON,
                    );
                }
                _ => {
                    observed.remove(frozen.active.first().unwrap());
                }
            }
            let error = super::write_refrozen_inventory(root.path(), &observed)
                .expect_err("only the attributed27 addition is authorized");
            assert!(error.contains("unattributed inventory change"), "{error}");
            assert_eq!(
                fs::read_to_string(metadata.join("public-surface.baseline")).unwrap(),
                super::BASELINE
            );
            assert_eq!(
                fs::read_to_string(metadata.join("public-surface.origin")).unwrap(),
                super::FROZEN_ORIGIN
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-10", "FR-060-AC-11")]
    fn qsl4755_remaining_field_value_gates_preserve_only_shipped_sibling() {
        for gate in ["test", "feature = \"test-support\""] {
            let root = workspace_use_fixture(&format!("struct Local {{ #[cfg({gate})] hidden: (), live: () }} fn run() {{ let _ = Local {{ #[cfg({gate})] hidden: provider::only(), live: provider::live() }}; }}"), "");
            fs::write(
                root.path().join("provider/src/lib.rs"),
                "pub fn only() {} pub fn live() {}",
            )
            .unwrap();
            let scan = scan_public_surface(root.path()).unwrap();
            let key = ApiKey {
                package: "provider".into(),
                kind: "function".into(),
                path: "only".into(),
            };
            assert_eq!(
                scan.unused.get(&key),
                Some(&super::TEST_ONLY_REASON),
                "gated FieldValue does not seed shipped calls: {gate}"
            );
            assert!(
                !scan.unused.contains_key(&ApiKey {
                    path: "live".into(),
                    ..key
                }),
                "shipped sibling remains credited"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_remaining_local_modules_and_raw_constructor_bindings() {
        let mut failures = Vec::new();
        for (declarations, target, body) in [
            ("pub enum Cause { Dormant }", "Cause", "fn unrelated() { mod Cause { pub struct Dormant; } let _ = Cause::Dormant; }"),
            ("pub enum Cause { Dormant } mod hidden { pub enum Cause { Dormant } }", "Cause", "fn unrelated() { use crate::hidden::Cause as r#Cause; let _ = Cause::Dormant; }"),
            ("pub enum Cause { Dormant }", "Cause", "fn unrelated() { enum r#Cause { Dormant } let _ = Cause::Dormant; }"),
            ("pub mod outer { pub enum Cause { Dormant } }", "outer::Cause", "fn unrelated() { mod outer { pub enum Cause { Dormant } fn call() { let _ = Cause::Dormant; } } }"),
        ] {
            let root = workspace_use_fixture(&format!("fn inspect(_: provider::{target}) {{}}"), "");
            let key = ApiKey { package: "provider".into(), kind: "variant".into(), path: format!("{target}::Dormant") };
            fs::write(root.path().join("provider/src/lib.rs"), format!("{declarations} {body}")).unwrap();
            if !scan_public_surface(root.path()).unwrap().unused.contains_key(&key) { failures.push(format!("local binding: {body}")); }
            fs::write(root.path().join("provider/src/lib.rs"), format!("{declarations} {body} fn genuine() {{ mod local {{ fn call() {{ let _ = crate::{target}::Dormant; }} }} }}")).unwrap();
            if scan_public_surface(root.path()).unwrap().unused.contains_key(&key) { failures.push(format!("explicit crate positive: {target}")); }
        }
        assert!(
            failures.is_empty(),
            "logical constructor binding failures: {failures:#?}"
        );
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_remaining_raw_container_aliases_on_both_routes() {
        let mut failures = Vec::new();
        let unwrap_chunk = "trait UnwrapChunk<'a,T> { fn unwrap(self) -> &'a [T]; } impl<'a,T> UnwrapChunk<'a,T> for std::slice::Chunks<'a,T> { fn unwrap(mut self) -> &'a [T] { self.next().unwrap_or(&[]) } }";
        for (name, standard, operation) in [
            (
                "Vec",
                "std::vec::Vec",
                "for row in xs { let _ = row.len(); }",
            ),
            (
                "Option",
                "std::option::Option",
                "let _ = xs.unwrap().len();",
            ),
            (
                "Result",
                "std::result::Result",
                "let _ = xs.unwrap().len();",
            ),
        ] {
            let root = workspace_use_fixture(&format!("use std::slice::Chunks as r#{name}; {unwrap_chunk} fn scan(xs: {name}<'_,provider::Element>) {{ {operation} }}"), "");
            fs::write(
                root.path().join("provider/src/lib.rs"),
                "pub struct Element; impl Element { pub fn len(&self) -> usize { 0 } }",
            )
            .unwrap();
            let key = ApiKey {
                package: "provider".into(),
                kind: "method".into(),
                path: "Element::len".into(),
            };
            if !scan_public_surface(root.path())
                .unwrap()
                .unused
                .contains_key(&key)
            {
                failures.push(format!("consumer raw non-container {name}"));
            }
            let genuine = if name == "Result" {
                format!("r#{name}<provider::Element,()>")
            } else {
                format!("r#{name}<provider::Element>")
            };
            fs::write(
                root.path().join("consumer/src/lib.rs"),
                format!("use {standard} as r#{name}; fn scan(xs: {genuine}) {{ {operation} }}"),
            )
            .unwrap();
            if scan_public_surface(root.path())
                .unwrap()
                .unused
                .contains_key(&key)
            {
                failures.push(format!("consumer genuine raw {name}"));
            }
            fs::write(root.path().join("provider/src/lib.rs"), format!("use std::slice::Chunks as r#{name}; pub struct Element; impl Element {{ pub fn len(&self) -> usize {{ 0 }} }} pub fn open<'a>() -> {name}<'a,Element> {{ unimplemented!() }}")).unwrap();
            fs::write(
                root.path().join("consumer/src/lib.rs"),
                format!("{unwrap_chunk} fn scan() {{ let xs = provider::open(); {operation} }}"),
            )
            .unwrap();
            if !scan_public_surface(root.path())
                .unwrap()
                .unused
                .contains_key(&key)
            {
                failures.push(format!("provider raw non-container {name}"));
            }
            let returned = if name == "Result" {
                format!("r#{name}<Element,()>")
            } else {
                format!("r#{name}<Element>")
            };
            fs::write(root.path().join("provider/src/lib.rs"), format!("pub struct Element; impl Element {{ pub fn len(&self) -> usize {{ 0 }} }} pub fn open() -> {returned} {{ unimplemented!() }}")).unwrap();
            if scan_public_surface(root.path())
                .unwrap()
                .unused
                .contains_key(&key)
            {
                failures.push(format!("provider genuine raw {name}"));
            }
        }
        assert!(
            failures.is_empty(),
            "raw container binding failures: {failures:#?}"
        );
    }

    #[test]
    #[trace("FR-060-AC-10", "FR-060-AC-11")]
    fn qsl4755_review_fnd001_support_and_arm_syntax_is_test_only() {
        let root = workspace_use_fixture("#[cfg(feature = \"test-support\")] mod support_inline { fn call() { provider::inline_only(); } } #[cfg(feature = \"test-support\")] mod support_file; fn run(n: usize) { match n { #[cfg(test)] 0 => provider::arm_only(), _ => provider::shipped() } } fn inspect(_: provider::Cause) {}", "");
        fs::write(
            root.path().join("consumer/src/support_file.rs"),
            "fn call() { provider::file_only(); }",
        )
        .unwrap();
        fs::write(root.path().join("provider/src/lib.rs"), "pub fn inline_only() {} pub fn file_only() {} pub fn arm_only() {} pub fn shipped() {} pub enum Cause { Dormant } #[cfg(feature = \"test-support\")] fn helper() -> Cause { Cause::Dormant }").unwrap();
        let scan = scan_public_surface(root.path()).unwrap();
        for path in ["inline_only", "file_only", "arm_only"] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "function".into(),
                path: path.into(),
            };
            assert!(
                scan.unused.contains_key(&key),
                "test-only {path} must remain reported"
            );
            assert_eq!(
                scan.unused[&key],
                super::TEST_ONLY_REASON,
                "test reference retained for {path}"
            );
        }
        assert!(
            scan.unused.contains_key(&ApiKey {
                package: "provider".into(),
                kind: "variant".into(),
                path: "Cause::Dormant".into()
            }),
            "support helper cannot construct a shipped variant"
        );
        assert!(!scan.unused.contains_key(&ApiKey {
            package: "provider".into(),
            kind: "function".into(),
            path: "shipped".into()
        }));
    }

    #[test]
    #[trace("FR-060-AC-10", "FR-060-AC-11")]
    fn qsl4755_review_fnd002_reachable_src_tests_and_orphans() {
        for gated in [true, false] {
            let root = workspace_use_fixture("#[cfg(test)] mod tests;", "");
            fs::create_dir_all(root.path().join("consumer/src/tests")).unwrap();
            fs::write(
                root.path().join("consumer/src/tests/mod.rs"),
                "fn call() { provider::fixture(); }",
            )
            .unwrap();
            fs::write(
                root.path().join("consumer/src/tests/orphan.rs"),
                "fn call() { provider::orphan(); }",
            )
            .unwrap();
            fs::write(root.path().join("provider/src/lib.rs"), format!("{} pub fn fixture() {{}} #[cfg(feature = \"test-support\")] pub fn orphan() {{}}", if gated { "#[cfg(feature = \"test-support\")]" } else { "" })).unwrap();
            let scan = scan_public_surface(root.path()).unwrap();
            let key = ApiKey {
                package: "provider".into(),
                kind: "function".into(),
                path: "fixture".into(),
            };
            assert_eq!(
                scan.unused.contains_key(&key),
                !gated,
                "reachable src/tests use, gated={gated}"
            );
            assert!(
                scan.unused.contains_key(&ApiKey {
                    path: "orphan".into(),
                    ..key
                }),
                "unmounted sibling never qualifies"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_review_fnd003_block_local_enum_cannot_credit_public_variant() {
        for (binding, construction, used) in [
            ("enum Cause { Dormant }", "Cause::Dormant", false),
            ("enum Cause { Dormant }", "crate::Cause::Dormant", true),
            ("use crate::hidden::Cause;", "Cause::Dormant", false),
            ("use crate::hidden::*;", "Cause::Dormant", false),
        ] {
            let root = workspace_use_fixture("fn inspect(_: provider::Cause) {}", "");
            fs::write(root.path().join("provider/src/lib.rs"), format!("pub enum Cause {{ Dormant }} mod hidden {{ pub enum Cause {{ Dormant }} }} fn unrelated() {{ {binding} let _ = {construction}; }}")).unwrap();
            let scan = scan_public_surface(root.path()).unwrap();
            assert_eq!(
                scan.unused.contains_key(&ApiKey {
                    package: "provider".into(),
                    kind: "variant".into(),
                    path: "Cause::Dormant".into()
                }),
                !used,
                "local shadowing for {construction}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_review_fnd003_generic_and_glob_impl_owners_stay_unknown() {
        for body in [
            "fn unrelated<Cause: HasDormant>() { let _ = Cause::Dormant; }",
            "struct Holder<T>(T); impl<Cause: HasDormant> Holder<Cause> { fn unrelated() { let _ = Cause::Dormant; } }",
            "struct Holder; impl Holder { fn unrelated<Cause: HasDormant>() { let _ = Cause::Dormant; } }",
            "trait Contract<Cause: HasDormant> { fn unrelated() { let _ = Cause::Dormant; } }",
            "trait Contract { fn unrelated<Cause: HasDormant>() { let _ = Cause::Dormant; } }",
            "mod hidden { pub enum Cause { Dormant } } fn unrelated() { use crate::hidden::*; impl Cause { fn local() -> Self { Self::Dormant } } }",
        ] {
            let root = workspace_use_fixture("fn inspect(_: provider::Cause) {}", "");
            fs::write(root.path().join("provider/src/lib.rs"), format!("pub enum Cause {{ Dormant }} trait HasDormant: Sized {{ const Dormant: Self; }} {body}")).unwrap();
            let key = ApiKey { package: "provider".into(), kind: "variant".into(), path: "Cause::Dormant".into() };
            assert!(scan_public_surface(root.path()).unwrap().unused.contains_key(&key), "lexical owner remains unknown: {body}");
            fs::write(root.path().join("provider/src/lib.rs"), format!("pub enum Cause {{ Dormant }} trait HasDormant: Sized {{ const Dormant: Self; }} {body} fn genuine() {{ let _ = crate::Cause::Dormant; }}")).unwrap();
            assert!(!scan_public_surface(root.path()).unwrap().unused.contains_key(&key), "explicit crate construction remains valid");
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_review_fnd003_glob_impl_self_owner_stays_unknown() {
        let root = workspace_use_fixture("fn inspect(_: provider::Cause) {}", "");
        fs::write(root.path().join("provider/src/lib.rs"), "pub enum Cause { Dormant } mod hidden { pub enum Cause { Dormant } } fn unrelated() { use crate::hidden::*; impl Cause { fn local() -> Self { Self::Dormant } } }").unwrap();
        assert!(
            scan_public_surface(root.path())
                .unwrap()
                .unused
                .contains_key(&ApiKey {
                    package: "provider".into(),
                    kind: "variant".into(),
                    path: "Cause::Dormant".into()
                }),
            "glob-imported local impl must not assign the public enum's Self owner"
        );
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_review_fnd004_std_rename_is_not_vector_identity() {
        for (import, ty, used) in [
            (
                "use std::slice::Chunks as Vec;",
                "Vec<'_, provider::Element>",
                false,
            ),
            ("use std::vec::Vec;", "Vec<provider::Element>", true),
        ] {
            let root = workspace_use_fixture(
                &format!("{import} fn scan(xs: {ty}) {{ for row in xs {{ let _ = row.len(); }} }}"),
                "",
            );
            fs::write(
                root.path().join("provider/src/lib.rs"),
                "pub struct Element; impl Element { pub fn len(&self) -> usize { 0 } }",
            )
            .unwrap();
            let scan = scan_public_surface(root.path()).unwrap();
            assert_eq!(
                scan.unused.contains_key(&ApiKey {
                    package: "provider".into(),
                    kind: "method".into(),
                    path: "Element::len".into()
                }),
                !used,
                "exact Vec identity for {import}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_review_fnd004_glob_container_identity_is_verified_on_both_sides() {
        let mut failures = Vec::new();
        for (container, fake, argument, operation, standard_path, standard_glob) in [
            ("Vec", "pub type Vec<'a,T> = std::slice::Chunks<'a,T>;", "Vec<'_,provider::Element>", "for row in xs { let _ = row.len(); }", "std::vec::Vec", "std::vec::*"),
            ("Option", "pub struct Option<T>(std::marker::PhantomData<T>); impl<T> Option<T> { pub fn unwrap(self) -> Other { Other } } pub struct Other; impl Other { pub fn len(&self) -> usize { 0 } }", "Option<provider::Element>", "let _ = xs.unwrap().len();", "std::option::Option", "std::option::*"),
            ("Result", "pub struct Result<T,E>(std::marker::PhantomData<(T,E)>); impl<T,E> Result<T,E> { pub fn unwrap(self) -> Other { Other } } pub struct Other; impl Other { pub fn len(&self) -> usize { 0 } }", "Result<provider::Element,()>", "let _ = xs.unwrap().len();", "std::result::Result", "std::result::*"),
        ] {
            let genuine_argument = match container { "Vec" => "Vec<provider::Element>", _ => argument };
            for (imports, ty, used) in [
                (format!("mod fake {{ {fake} }} use fake::*;"), argument, false),
                (format!("mod fake {{ {fake} }} use fake::*; use {standard_path};"), genuine_argument, true),
                (format!("use {standard_glob};"), genuine_argument, true),
                (String::new(), genuine_argument, true),
            ] {
                let root = workspace_use_fixture(&format!("{imports} fn scan(xs: {ty}) {{ {operation} }}"), "");
                fs::write(root.path().join("provider/src/lib.rs"), "pub struct Element; impl Element { pub fn len(&self) -> usize { 0 } }").unwrap();
                let key = ApiKey { package: "provider".into(), kind: "method".into(), path: "Element::len".into() };
                if scan_public_surface(root.path()).unwrap().unused.contains_key(&key) == used { failures.push(format!("consumer {container}, used={used}, {imports}")); }
            }
            let provider_fake = fake.replace("provider::", "");
            let returned = match container { "Vec" => "Vec<'a,Element>", "Option" => "Option<Element>", _ => "Result<Element,()>" };
            let genuine_returned = match container { "Vec" => "Vec<Element>", _ => returned };
            for (imports, returned, used) in [
                (format!("mod fake {{ {provider_fake} }} use fake::*;"), returned, false),
                (format!("use {standard_path};"), genuine_returned, true),
            ] {
                let root = workspace_use_fixture(&format!("fn scan() {{ let xs = provider::open(); {operation} }}"), "");
                fs::write(root.path().join("provider/src/lib.rs"), format!("{imports} pub struct Element; impl Element {{ pub fn len(&self) -> usize {{ 0 }} }} pub fn open<'a>() -> {returned} {{ unimplemented!() }}")).unwrap();
                let key = ApiKey { package: "provider".into(), kind: "method".into(), path: "Element::len".into() };
                if scan_public_surface(root.path()).unwrap().unused.contains_key(&key) == used { failures.push(format!("provider {container}, used={used}, {imports}")); }
            }
        }
        for alias in ["Vec", "Option", "Result"] {
            let root = workspace_use_fixture(&format!("use std::slice::Chunks as {alias}; trait UnwrapChunk<'a,T> {{ fn unwrap(self) -> &'a [T]; }} impl<'a,T> UnwrapChunk<'a,T> for std::slice::Chunks<'a,T> {{ fn unwrap(mut self) -> &'a [T] {{ self.next().unwrap_or(&[]) }} }} fn scan(xs: {alias}<'_,provider::Element>) {{ let _ = xs.unwrap().len(); }}"), "");
            fs::write(
                root.path().join("provider/src/lib.rs"),
                "pub struct Element; impl Element { pub fn len(&self) -> usize { 0 } }",
            )
            .unwrap();
            if !scan_public_surface(root.path())
                .unwrap()
                .unused
                .contains_key(&ApiKey {
                    package: "provider".into(),
                    kind: "method".into(),
                    path: "Element::len".into(),
                })
            {
                failures.push(format!("standard non-wrapper renamed {alias}"));
            }
        }
        assert!(
            failures.is_empty(),
            "container identity mismatches: {failures:#?}"
        );
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_review_fnd005_excluded_tool_tests_do_not_qualify() {
        for included in [false, true] {
            let root = workspace_use_fixture("", "");
            fs::write(root.path().join("Cargo.toml"), if included { "[workspace]\nmembers=[\"provider\",\"consumer\",\"tools/decoy\"]\nresolver=\"2\"\n" } else { "[workspace]\nmembers=[\"provider\",\"consumer\"]\nexclude=[\"tools/decoy\"]\nresolver=\"2\"\n" }).unwrap();
            fs::create_dir_all(root.path().join("tools/decoy/tests")).unwrap();
            fs::write(root.path().join("tools/decoy/Cargo.toml"), format!("[package]\nname=\"decoy\"\nversion=\"0.1.0\"\n[dev-dependencies]\nprovider={{path=\"../../provider\",features=[\"test-support\"]}}\n{}", if included { "" } else { "[workspace]\n" })).unwrap();
            fs::write(
                root.path().join("tools/decoy/tests/probe.rs"),
                "fn call() { provider::support(); }",
            )
            .unwrap();
            fs::write(
                root.path().join("provider/src/lib.rs"),
                "#[cfg(feature=\"test-support\")] pub fn support() {}",
            )
            .unwrap();
            let scan = scan_public_surface(root.path()).unwrap();
            assert_eq!(
                scan.unused.contains_key(&ApiKey {
                    package: "provider".into(),
                    kind: "function".into(),
                    path: "support".into()
                }),
                !included,
                "workspace tool membership included={included}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11", "FR-356-AC-10")]
    fn workspace_resolution_walks_100000_imports_on_a_small_stack() {
        let used = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                const DEPTH: usize = 100_000;
                let packages = vec![Package {
                    name: "provider".into(),
                    library_name: "provider".into(),
                    root: std::path::PathBuf::new(),
                    lib_root: None,
                    dependencies: BTreeMap::new(),
                    dev_dependencies: BTreeMap::new(),
                }];
                let target = ApiKey {
                    package: "provider".into(),
                    kind: "struct".into(),
                    path: "Payload".into(),
                };
                let items = BTreeMap::from([(
                    target.clone(),
                    ApiItem {
                        key: target.clone(),
                        path: vec!["Payload".into()],
                        test_support: false,
                        alias_of: None,
                        namespaces: BindingNamespaces::TYPE_AND_VALUE,
                        resolution: true,
                    },
                )]);
                let exports: Vec<_> = (0..DEPTH)
                    .map(|index| Reexport {
                        package: "provider".into(),
                        module: Vec::new(),
                        source: vec![
                            "crate".into(),
                            if index == 0 {
                                "Payload".into()
                            } else {
                                format!("Alias{}", index - 1)
                            },
                        ],
                        alias: Some(format!("Alias{index}")),
                        glob: false,
                        test_support: false,
                        public: true,
                        resolution: true,
                    })
                    .collect();
                let resolver =
                    WorkspaceResolver::new(&packages, &exports, &items, &ModuleIndex::new());
                let result = resolver.resolve(
                    "provider",
                    &[format!("Alias{}", DEPTH - 1)],
                    UseNamespace::Type,
                );
                assert_eq!(result.targets, std::collections::BTreeSet::from([target]));
                result.used.len()
            })
            .expect("small-stack resolver thread")
            .join()
            .expect("heap walk returns normally");
        assert_eq!(
            used, 100_001,
            "the payload and every traversed import are used"
        );
    }

    #[test]
    #[trace("FR-060-AC-11", "FR-356-AC-10")]
    fn workspace_declared_source_cycles_are_reported_at_the_module() {
        let root = workspace_use_fixture("", "");
        fs::write(
            root.path().join("provider/src/lib.rs"),
            "#[path = \"lib.rs\"] mod again;",
        )
        .expect("cyclic fixture source");
        let error = scan_public_surface(root.path())
            .err()
            .expect("module cycle is refused");
        assert!(
            error.contains("again")
                && error.contains("lib.rs")
                && error.contains("source-file cycle"),
            "cycle names its declaration and file: {error}"
        );
    }

    #[test]
    #[trace("FR-060-AC-11", "FR-356-AC-10")]
    fn workspace_pattern_binding_walks_100000_nodes_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut pattern: syn::Pat = syn::parse_quote!(value);
                for _ in 0..100_000 {
                    pattern = syn::Pat::Reference(syn::PatReference {
                        attrs: Vec::new(),
                        and_token: Default::default(),
                        mutability: None,
                        pat: Box::new(pattern),
                    });
                }
                let definitions = BTreeMap::new();
                let modules = super::ModuleIndex::new();
                let resolver = super::WorkspaceResolver::new(&[], &[], &definitions, &modules);
                let dependencies = BTreeMap::new();
                let aliases = BTreeMap::new();
                let types = std::collections::BTreeSet::new();
                let index = BTreeMap::new();
                let traits = BTreeMap::new();
                let values = BTreeMap::new();
                let mut uses = super::UseVisitor {
                    dependencies: &dependencies,
                    local_aliases: &aliases,
                    type_paths: &types,
                    item_index: &index,
                    trait_items_by_owner: &traits,
                    value_shapes: &values,
                    resolver: &resolver,
                    generic_types: Vec::new(),
                    bindings: Vec::new(),
                    field_bindings: Vec::new(),
                    local_types: Vec::new(),
                    local_struct_fields: BTreeMap::new(),
                    type_scopes: Vec::new(),
                    references: std::collections::BTreeSet::new(),
                };
                uses.with_scope();
                let target = super::Reference {
                    package: "provider".into(),
                    path: vec!["Payload".into()],
                    glob: false,
                };
                uses.bind_destructure(
                    &pattern,
                    None,
                    super::PatternValue {
                        shape: super::Inferred::Provider(target.clone()),
                        local_type: None,
                    },
                );
                assert_eq!(
                    uses.bindings[0].get("value"),
                    Some(&super::Inferred::Provider(target))
                );
                while let syn::Pat::Reference(reference) = pattern {
                    pattern = *reference.pat;
                }
            })
            .expect("small-stack pattern thread")
            .join()
            .expect("heap pattern binding");
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_generic_bindings_do_not_become_concrete_signature_types() {
        let root = workspace_use_fixture("trait Local { type Input; } fn shadow<provider: Local>() { let _: Option<provider::Input> = None; } pub fn call<T: provider::Contract<u8>>(_: &provider::Envelope<u8>, _: &provider::Bag<u8>, _: &provider::Storage<u8>) { provider::consume(Some(1u8)); provider::consume_real(Some(1u8), None); provider::Service::<u8>::consume(None); provider::Service::<u8>::generic(None::<u8>); T::accept(None); }", "");
        fs::write(root.path().join("provider/src/lib.rs"), "pub struct Input; pub fn consume<Input>(_: Option<Input>) {} pub struct Payload; pub struct Envelope<Payload> { pub data: Payload } pub struct Genuine; pub fn consume_real<Input>(_: Option<Input>, _: Option<crate::Genuine>) {} pub struct ImplBound; pub struct MethodBound; pub struct Service<T>(std::marker::PhantomData<T>); impl<ImplBound> Service<ImplBound> { pub fn consume(_: Option<ImplBound>) {} pub fn generic<MethodBound>(_: Option<MethodBound>) {} } pub struct TraitBound; pub trait Contract<TraitBound> { fn accept(_: Option<TraitBound>); } pub struct EnumBound; pub enum Bag<EnumBound> { Value(EnumBound) } pub struct UnionBound; pub union Storage<UnionBound> { pub data: std::mem::ManuallyDrop<UnionBound> }").expect("generic provider");
        let scan = scan_public_surface(root.path()).expect("generic scan");
        for name in [
            "Input",
            "Payload",
            "ImplBound",
            "MethodBound",
            "TraitBound",
            "EnumBound",
            "UnionBound",
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "struct".into(),
                path: name.into(),
            };
            assert!(
                scan.items.contains(&key) && scan.unused.contains_key(&key),
                "bound generic {name} does not reference its module namesake"
            );
        }
        for name in ["Envelope", "Genuine"] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "struct".into(),
                path: name.into(),
            };
            assert!(
                !scan.unused.contains_key(&key),
                "the real concrete type {name} is referenced"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_receiver_survives_error_mapping_and_try() {
        let root = workspace_use_fixture(
            "pub fn call() -> Result<(), ()> { let held = provider::Held::open(); let held = held.map_err(|_| ())?; held.go(); Ok(()) }",
            "",
        );
        fs::write(
            root.path().join("provider/src/lib.rs"),
            "pub struct Held; impl Held { pub fn open() -> Result<Self, ()> { Ok(Self) } pub fn go(&self) {} pub fn idle(&self) {} }",
        )
        .expect("held provider");
        let scan = scan_public_surface(root.path()).expect("held scan");
        for (name, unused) in [("Held::go", false), ("Held::idle", true)] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "method".into(),
                path: name.into(),
            };
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "receiver policy for {name}"
            );
        }
    }

    fn facade_module_fixture(consumer: &str) -> tempfile::TempDir {
        let root = tempfile::tempdir().expect("fixture root");
        let write = |relative: &str, contents: &str| {
            let path = root.path().join(relative);
            fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            fs::write(path, contents).expect("fixture file");
        };
        write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"inner\", \"facade\", \"consumer\"]\nresolver = \"2\"\n",
        );
        write(
            "inner/Cargo.toml",
            "[package]\nname = \"inner\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        write("inner/src/lib.rs", "pub mod words;\n");
        write("inner/src/words.rs", "pub fn called() {}\npub fn in_error_attribute(_: u8) -> String { String::new() }\npub fn uncalled() {}\n");
        write("facade/Cargo.toml", "[package]\nname = \"facade\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\ninner = { path = \"../inner\" }\n");
        write("facade/src/lib.rs", "pub use inner::words;\n");
        write("consumer/Cargo.toml", "[package]\nname = \"consumer\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\nfacade = { path = \"../facade\" }\ninner = { path = \"../inner\" }\n");
        write("consumer/src/lib.rs", consumer);
        root
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_facade_module_reexport_and_error_attribute_calls_use_the_provider() {
        let root = facade_module_fixture(
            "pub struct Failure(pub u8);\npub enum Refusal {\n#[error(\"refused: {}\", facade::words::in_error_attribute(.0))]\nBad(u8),\n#[error(\"also: {}\", inner::words::in_error_attribute(.0), )]\nWorse(u8),\n}\npub fn run() { facade::words::called(); }\n",
        );
        let scan = scan_public_surface(root.path()).expect("facade scan");
        for (name, unused) in [
            ("words::called", false),
            ("words::in_error_attribute", false),
            ("words::uncalled", true),
        ] {
            let key = ApiKey {
                package: "inner".into(),
                kind: "function".into(),
                path: name.into(),
            };
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "facade policy for {name}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_provider_methods_and_pattern_shadowing_keep_the_right_owner() {
        let root = workspace_use_fixture(
            "pub fn chain(w: &provider::Wrapper) { let actual = w.unwrap(); actual.read(); }\npub fn init(x: &provider::Token) { let (x, _) = (0u8, x.real()); let _ = x; }\npub fn body(x: &provider::Token, pair: (u8, u8)) { let _ = x; let (x, _) = pair; let _ = x.count_ones(); }\n",
            "",
        );
        fs::write(
            root.path().join("provider/src/lib.rs"),
            "pub struct Wrapper; impl Wrapper { pub fn unwrap(&self) -> Actual { Actual } pub fn read(&self) {} }\npub struct Actual; impl Actual { pub fn read(&self) {} }\npub struct Token; impl Token { pub fn real(&self) {} pub fn count_ones(&self) -> u32 { 0 } }\n",
        )
        .expect("owner provider");
        let scan = scan_public_surface(root.path()).expect("owner scan");
        for (name, unused) in [
            ("Wrapper::unwrap", false),
            ("Wrapper::read", true),
            ("Actual::read", false),
            ("Token::real", false),
            ("Token::count_ones", true),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "method".into(),
                path: name.into(),
            };
            assert!(scan.items.contains(&key), "{name} is inventoried");
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "owner policy for {name}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_variants_of_enums_reached_by_fields_and_signatures_count_as_referenced() {
        let root = workspace_use_fixture(
            "pub fn read(error: &provider::Error) -> usize { error.code }\n",
            "",
        );
        fs::write(
            root.path().join("provider/src/lib.rs"),
            "pub struct Error { pub code: usize, pub cause: Cause }\npub enum Cause { Built, Other(Payload) }\npub enum Payload { Inner }\npub fn make() -> Error { Error { code: 0, cause: Cause::Built } }\npub fn unreferenced(_: Orphan) {}\npub enum Orphan { Lone }\n",
        )
        .expect("variant provider");
        let scan = scan_public_surface(root.path()).expect("variant scan");
        for (kind, name, unused) in [
            ("variant", "Cause::Built", false),
            ("variant", "Cause::Other", false),
            ("variant", "Payload::Inner", false),
            ("variant", "Orphan::Lone", true),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: kind.into(),
                path: name.into(),
            };
            assert!(scan.items.contains(&key), "{name} is inventoried");
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "variant policy for {name}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_gated_member_reexport_rows_follow_their_gated_target() {
        let root = workspace_use_fixture(
            "",
            "fn exercise(holder: &provider::Holder) { holder.gated(); }\n",
        );
        fs::write(
            root.path().join("provider/src/lib.rs"),
            "pub mod inner { pub struct Holder; impl Holder { #[cfg(feature = \"test-support\")] pub fn gated(&self) {} pub fn plain(&self) {} } }\npub use inner::Holder;\n",
        )
        .expect("gated provider");
        let scan = scan_public_surface(root.path()).expect("gated scan");
        for (kind, name, unused) in [
            ("method", "inner::Holder::gated", false),
            ("reexport", "Holder::gated", false),
            ("reexport", "Holder::plain", true),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: kind.into(),
                path: name.into(),
            };
            assert!(scan.items.contains(&key), "{kind} {name} is inventoried");
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "gated policy for {kind} {name}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_gated_member_through_a_facade_crate_credits_its_reexport_rows() {
        let root = facade_module_fixture("");
        let write = |relative: &str, contents: &str| {
            let path = root.path().join(relative);
            fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            fs::write(path, contents).expect("fixture file");
        };
        write("inner/Cargo.toml", "[package]\nname = \"inner\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[features]\ntest-support = []\n");
        write("inner/src/lib.rs", "pub mod sel { pub struct Holder; impl Holder { pub fn new() -> Self { Holder } #[cfg(feature = \"test-support\")] pub fn gated(&self) {} pub fn plain(&self) {} pub fn idle(&self) {} } }\npub use sel::Holder;\n");
        write("facade/src/lib.rs", "pub use inner::Holder;\n");
        write("consumer/Cargo.toml", "[package]\nname = \"consumer\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\nfacade = { path = \"../facade\" }\ninner = { path = \"../inner\", features = [\"test-support\"] }\n");
        write(
            "consumer/src/lib.rs",
            "pub fn run() { let holder = facade::Holder::new(); holder.plain(); }\n",
        );
        write(
            "consumer/tests/it/main.rs",
            "fn exercise() { let holder = facade::Holder::new(); holder.gated(); }\n",
        );
        let scan = scan_public_surface(root.path()).expect("facade gated scan");
        for (kind, name, unused) in [
            ("method", "sel::Holder::gated", false),
            ("reexport", "Holder::gated", false),
            ("reexport", "Holder::plain", false),
            ("reexport", "Holder::idle", true),
        ] {
            let key = ApiKey {
                package: "inner".into(),
                kind: kind.into(),
                path: name.into(),
            };
            assert!(scan.items.contains(&key), "{kind} {name} is inventoried");
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "facade gated policy for {kind} {name}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_wrapper_adapters_apply_to_the_wrapper_not_the_payload_provider_method() {
        let root = workspace_use_fixture(
            "pub fn chain() -> u8 { let w = provider::Wrapper::open().unwrap(); w.read() }\n",
            "",
        );
        fs::write(
            root.path().join("provider/src/lib.rs"),
            "pub struct Wrapper; pub struct Actual;\nimpl Wrapper { pub fn open() -> Result<Self, ()> { Ok(Self) } pub fn unwrap(&self) -> Actual { Actual } pub fn read(&self) -> u8 { 1 } }\nimpl Actual { pub fn read(&self) -> u16 { 2 } }\n",
        )
        .expect("wrapper provider");
        let scan = scan_public_surface(root.path()).expect("wrapper scan");
        for (name, unused) in [
            ("Wrapper::open", false),
            ("Wrapper::read", false),
            ("Wrapper::unwrap", true),
            ("Actual::read", true),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "method".into(),
                path: name.into(),
            };
            assert!(scan.items.contains(&key), "{name} is inventoried");
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "wrapper policy for {name}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_inferred_receivers_follow_declared_shapes_per_fixture() {
        // (name, provider, consumer, [(method, unused)])
        let rows: [(&str, &str, &str, &[(&str, bool)]); 11] = [
            (
                "direct provider method named unwrap",
                "pub struct Wrapper; pub struct Actual;\nimpl Wrapper { pub fn unwrap(&self) -> Actual { Actual } pub fn read(&self) {} }\nimpl Actual { pub fn read(&self) {} }\n",
                "pub fn chain(w: &provider::Wrapper) { let actual = w.unwrap(); actual.read(); }\n",
                &[("Wrapper::unwrap", false), ("Wrapper::read", true), ("Actual::read", false)],
            ),
            (
                "Result<Self, ()> constructor",
                "pub struct Wrapper; pub struct Actual;\nimpl Wrapper { pub fn open() -> Result<Self, ()> { Ok(Self) } pub fn unwrap(&self) -> Actual { Actual } pub fn read(&self) -> u8 { 1 } }\nimpl Actual { pub fn read(&self) -> u16 { 2 } }\n",
                "pub fn chain() -> u8 { let w = provider::Wrapper::open().unwrap(); w.read() }\n",
                &[("Wrapper::open", false), ("Wrapper::read", false), ("Wrapper::unwrap", true), ("Actual::read", true)],
            ),
            (
                "Result<Actual, ()> from another owner",
                "pub struct Factory; pub struct Actual;\nimpl Factory { pub fn open() -> Result<Actual, ()> { Ok(Actual) } pub fn unwrap(&self) {} pub fn read(&self) {} }\nimpl Actual { pub fn read(&self) {} }\n",
                "pub fn chain() { let a = provider::Factory::open().unwrap(); a.read(); }\n",
                &[("Factory::open", false), ("Actual::read", false), ("Factory::unwrap", true), ("Factory::read", true)],
            ),
            (
                "workspace type named Result",
                "pub struct Result; pub struct Actual;\nimpl Result { pub fn unwrap(&self) -> Actual { Actual } pub fn read(&self) {} }\nimpl Actual { pub fn read(&self) {} }\n",
                "pub fn chain(x: &provider::Result) { x.unwrap().read(); }\n",
                &[("Result::unwrap", false), ("Actual::read", false), ("Result::read", true)],
            ),
            (
                "Option<Actual> with expect",
                "pub struct Holder; pub struct Actual;\nimpl Holder { pub fn find(&self) -> Option<Actual> { None } pub fn expect(&self) {} pub fn read(&self) {} }\nimpl Actual { pub fn read(&self) {} }\n",
                "pub fn chain(h: &provider::Holder) { h.find().expect(\"present\").read(); }\n",
                &[("Holder::find", false), ("Actual::read", false), ("Holder::expect", true), ("Holder::read", true)],
            ),
            (
                "undeclared Default::default builds its owner",
                "#[derive(Default)] pub struct Limits;\nimpl Limits { pub fn with_bytes(self) -> Self { self } pub fn idle(&self) {} }\n",
                "pub fn chain() { let _ = provider::Limits::default().with_bytes(); }\n",
                &[("Limits::with_bytes", false), ("Limits::idle", true)],
            ),
            (
                "consumer-local Result shadows std",
                "pub struct Decoy; impl Decoy { pub fn count_ones(&self) -> u16 { 2 } }\n",
                "pub struct Result<T>(pub T); impl<T> Result<T> { pub fn unwrap(self) -> u8 { 1 } } pub fn bits(x: Result<provider::Decoy>) -> u32 { x.unwrap().count_ones() }\n",
                &[("Decoy::count_ones", true)],
            ),
            (
                "explicit std Result beside a consumer-local Result",
                "pub struct Decoy; impl Decoy { pub fn count_ones(&self) -> u16 { 2 } }\n",
                "pub struct Result<T>(pub T); impl<T> Result<T> { pub fn unwrap(self) -> u8 { 1 } } pub fn bits(x: std::result::Result<provider::Decoy, ()>) -> u16 { x.unwrap().count_ones() }\n",
                &[("Decoy::count_ones", false)],
            ),
            (
                "a Result in an unrelated module does not shadow the prelude",
                "pub struct Decoy; impl Decoy { pub fn count_ones(&self) -> u16 { 2 } }\n",
                "pub mod unrelated { pub struct Result<T>(pub T); } pub fn bits(x: Result<provider::Decoy, ()>) -> u16 { x.unwrap().count_ones() }\n",
                &[("Decoy::count_ones", false)],
            ),
            (
                "a crate-local import renamed to Result shadows the prelude",
                "pub struct Decoy; impl Decoy { pub fn count_ones(&self) -> u16 { 2 } }\n",
                "mod local { pub struct Reply<T>(pub T); impl<T> Reply<T> { pub fn unwrap(self) -> u8 { 1 } } } use crate::local::Reply as Result; pub fn bits(x: Result<provider::Decoy>) -> u32 { x.unwrap().count_ones() }\n",
                &[("Decoy::count_ones", true)],
            ),
            (
                "map_err then ? on Result<Actual, E>",
                "pub struct Factory; pub struct Actual;\nimpl Factory { pub fn open() -> Result<Actual, u8> { Ok(Actual) } pub fn read(&self) {} }\nimpl Actual { pub fn read(&self) {} }\n",
                "pub fn chain() -> Result<(), ()> { let a = provider::Factory::open().map_err(|_| ())?; a.read(); Ok(()) }\n",
                &[("Factory::open", false), ("Actual::read", false), ("Factory::read", true)],
            ),
        ];
        for (name, provider, consumer, expectations) in rows {
            let root = workspace_use_fixture(consumer, "");
            fs::write(root.path().join("provider/src/lib.rs"), provider).expect("provider");
            let scan = scan_public_surface(root.path()).expect("shape scan");
            for (method, unused) in expectations {
                let key = ApiKey {
                    package: "provider".into(),
                    kind: "method".into(),
                    path: (*method).into(),
                };
                assert!(scan.items.contains(&key), "{name}: {method} is inventoried");
                assert_eq!(
                    scan.unused.contains_key(&key),
                    *unused,
                    "{name}: policy for {method}"
                );
            }
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_test_only_arguments_do_not_create_production_type_edges() {
        let root = workspace_use_fixture(
            "pub fn call() { provider::work(); provider::live(None); }",
            "",
        );
        fs::write(root.path().join("provider/src/lib.rs"), "pub struct OnlyForTests; pub fn work(#[cfg(test)] _: OnlyForTests) {} pub struct Live; pub fn live(_: Option<Live>) {}").expect("argument provider");
        let scan = scan_public_surface(root.path()).expect("argument scan");
        for (name, unused) in [("OnlyForTests", true), ("Live", false)] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "struct".into(),
                path: name.into(),
            };
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "argument policy for {name}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_enum_payload_patterns_resolve_only_the_actual_receiver_methods() {
        let root = workspace_use_fixture("use provider::Decision::Accepted; fn inspect(a: &provider::Decision, b: &provider::Decision, wrong: &provider::WrongDecision) { let (Accepted(a), Accepted(b)) = (a,b) else { return; }; a.bound(); b.counterpart(a); { let a = 1u8; let _ = a.count_ones(); } if let provider::WrongDecision::Accepted(value) = wrong { value.bound(); } match wrong { provider::WrongDecision::Accepted(value) => { value.other(); }, _ => {} } }", "");
        fs::write(root.path().join("provider/src/lib.rs"), "pub struct Token; impl Token { pub fn bound(&self) {} pub fn counterpart(&self, _: &Self) {} pub fn other(&self) {} pub fn unused(&self) {} pub fn count_ones(&self) -> u32 { 0 } } pub enum Decision { Accepted(Token), Rejected } pub struct Wrong; impl Wrong { pub fn bound(&self) {} pub fn other(&self) {} pub fn counterpart(&self, _: &Self) {} } pub enum WrongDecision { Accepted(Wrong), Rejected }").expect("payload provider");
        let scan = scan_public_surface(root.path()).expect("payload method scan");
        for (path, unused) in [
            ("Token::bound", false),
            ("Token::counterpart", false),
            ("Token::other", true),
            ("Token::unused", true),
            ("Token::count_ones", true),
            ("Wrong::bound", false),
            ("Wrong::other", false),
            ("Wrong::counterpart", true),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "method".into(),
                path: path.into(),
            };
            assert!(scan.items.contains(&key));
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "exact payload receiver for {path}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_destructured_context_preserves_external_field_receiver_types() {
        let root = workspace_use_fixture("struct Context<'a> { graph: &'a provider::Graph } struct OtherContext<'a> { graph: &'a provider::OtherGraph } fn make_other() -> OtherContext<'static> { loop {} } fn inspect(cx: Context<'_>, wrong: OtherContext<'_>) { let Context { graph } = cx; graph.retained_key(); let OtherContext { graph } = wrong; graph.other(); let cx = make_other(); let OtherContext { graph } = cx; graph.other(); }", "");
        fs::write(root.path().join("provider/src/lib.rs"), "pub struct Graph; impl Graph { pub fn retained_key(&self) {} pub fn other(&self) {} pub fn unused(&self) {} } pub struct OtherGraph; impl OtherGraph { pub fn retained_key(&self) {} pub fn other(&self) {} }").expect("context provider");
        let scan = scan_public_surface(root.path()).expect("context scan");
        for (path, unused) in [
            ("Graph::retained_key", false),
            ("Graph::other", true),
            ("Graph::unused", true),
            ("OtherGraph::retained_key", true),
            ("OtherGraph::other", false),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "method".into(),
                path: path.into(),
            };
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "destructured context receiver for {path}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_block_imports_do_not_change_module_payload_bindings() {
        let mut inventories = Vec::new();
        for helper in [
            "",
            "fn inner() { use crate::local::Record; let _ = Record; }",
        ] {
            let root = workspace_use_fixture("fn inspect(v: &provider::Envelope) { let _ = &v.payload; } fn scoped() { use provider::Scoped; let _ = Scoped; }", "");
            fs::write(root.path().join("provider/src/lib.rs"), format!("pub mod expected {{ pub struct Record; }} pub mod local {{ pub struct Record; }} mod facade {{ use crate::expected::Record; pub struct Envelope {{ pub payload: Record }} {helper} }} pub use facade::Envelope; pub struct Scoped;")).expect("scoped provider");
            let scan = scan_public_surface(root.path()).expect("scoped scan");
            let used_types: std::collections::BTreeSet<_> = scan
                .items
                .iter()
                .filter(|key| {
                    key.package == "provider"
                        && key.kind == "struct"
                        && !scan.unused.contains_key(*key)
                })
                .map(|key| key.path.as_str())
                .collect();
            assert_eq!(
                used_types,
                std::collections::BTreeSet::from([
                    "Scoped",
                    "expected::Record",
                    "facade::Envelope"
                ]),
                "only the actual payload binding and genuine external scoped use count"
            );
            inventories.push(scan.unused);
        }
        assert_eq!(
            inventories[0], inventories[1],
            "a function-local import cannot change the public payload type set"
        );
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_referenced_signatures_and_fields_reach_types_transitively() {
        let root = workspace_use_fixture("fn inspect<T: provider::Contract>(_: &provider::Outer, _: &provider::Choice, _: &provider::Union) { provider::consume(None); provider::Service::consume(None); T::accept(None); }", "");
        fs::write(root.path().join("provider/src/lib.rs"), "pub struct Input; pub fn consume(_: Option<Input>) {} pub struct Outer { pub middle: Middle, hidden: PrivatePayload } pub struct Middle { pub leaf: Leaf } pub struct Leaf { pub cycle: Option<Box<Outer>> } pub struct Dormant; pub fn unused() -> Dormant { Dormant } pub struct PrivatePayload; pub struct Service; pub struct MethodInput; pub struct MethodDormant; impl Service { pub fn consume(_: Option<MethodInput>) {} pub fn unused() -> MethodDormant { MethodDormant } } pub struct TraitInput; pub trait Contract { fn accept(_: Option<TraitInput>); } pub struct VariantPayload; pub enum Choice { Value(VariantPayload) } pub struct UnionPayload; pub union Union { pub value: std::mem::ManuallyDrop<UnionPayload> }").expect("signature provider");
        let scan = scan_public_surface(root.path()).expect("signature scan");
        for name in [
            "Input",
            "Outer",
            "Middle",
            "Leaf",
            "MethodInput",
            "TraitInput",
            "VariantPayload",
            "UnionPayload",
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "struct".into(),
                path: name.into(),
            };
            assert!(
                !scan.unused.contains_key(&key),
                "referenced API types reach {name}"
            );
        }
        for name in ["Dormant", "MethodDormant", "PrivatePayload"] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "struct".into(),
                path: name.into(),
            };
            assert!(
                scan.unused.contains_key(&key),
                "unreferenced signatures and private fields do not seed {name}"
            );
        }
        let field = ApiKey {
            package: "provider".into(),
            kind: "field".into(),
            path: "Outer::middle".into(),
        };
        assert!(
            scan.unused.contains_key(&field),
            "type reachability does not invent a field access"
        );
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_associated_members_follow_canonical_and_opaque_type_owners() {
        let root = workspace_use_fixture(
            "fn consume(value: &provider::Opaque) { provider::Record::new(); provider::GlobRecord::new(); provider::Opaque::used(); value.by_ref(); }",
            "",
        );
        fs::write(root.path().join("provider/src/lib.rs"), "mod defs { pub struct Record; pub struct GlobRecord; } mod implementation { use crate::defs::Record; impl Record { pub fn new() -> Self { Self } pub fn unused() {} } } mod glob_implementation { use crate::defs::*; impl GlobRecord { pub fn new() -> Self { Self } pub fn unused() {} } } pub use defs::{Record, GlobRecord}; macro_rules! opaque { () => { pub struct Opaque; } } opaque!(); impl Opaque { pub fn used() {} pub fn by_ref(&self) {} pub fn unused() {} }").expect("associated member provider");
        let scan = scan_public_surface(root.path()).expect("associated member scan");
        for (path, used) in [
            ("implementation::Record::new", true),
            ("implementation::Record::unused", false),
            ("glob_implementation::GlobRecord::new", true),
            ("glob_implementation::GlobRecord::unused", false),
            ("Opaque::used", true),
            ("Opaque::by_ref", true),
            ("Opaque::unused", false),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "method".into(),
                path: path.into(),
            };
            assert!(scan.items.contains(&key), "method is inventoried: {key}");
            assert_eq!(
                !scan.unused.contains_key(&key),
                used,
                "only the consumed associated member is used: {key}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_nested_glob_resolves_its_lexical_module_before_the_root() {
        let root = workspace_use_fixture("pub use provider::facade::Actual;", "");
        fs::write(root.path().join("provider/src/lib.rs"), "mod wrong { pub struct Unused; } use wrong as payloads; pub mod facade { pub mod payloads { pub struct Actual; } pub use payloads::*; }").expect("lexical glob provider");
        let scan = scan_public_surface(root.path()).expect("lexical glob scan");
        let actual = ApiKey {
            package: "provider".into(),
            kind: "struct".into(),
            path: "facade::payloads::Actual".into(),
        };
        let unused = ApiKey {
            package: "provider".into(),
            kind: "struct".into(),
            path: "wrong::Unused".into(),
        };
        assert!(
            !scan.unused.contains_key(&actual),
            "the lexical child supplies the glob member"
        );
        assert!(
            scan.unused.contains_key(&unused),
            "the unrelated root binding stays unused"
        );
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_inferred_payload_use_marks_only_the_matching_public_type_path() {
        for (source, public_payload_used) in [
            ("mod defs { pub struct Payload; } mod contract { use crate::defs::Payload; pub struct Envelope { pub payload: Payload } } pub use contract::Envelope; pub use defs::Payload; pub use defs::Payload as UnusedAlias;", true),
            ("mod defs { pub struct Payload; } mod contract { use crate::defs::Payload; pub struct Envelope { pub payload: Payload } } pub use contract::Envelope; pub struct Payload; pub use defs::Payload as UnusedAlias;", false),
        ] {
            let root = workspace_use_fixture("fn inspect(value: &provider::Envelope) { let _ = &value.payload; }", "");
            fs::write(root.path().join("provider/src/lib.rs"), source).expect("payload provider");
            let scan = scan_public_surface(root.path()).expect("payload scan");
            let actual = ApiKey { package: "provider".into(), kind: "struct".into(), path: "defs::Payload".into() };
            assert!(!scan.unused.contains_key(&actual), "inferred field use reaches its actual payload type");
            let published = ApiKey { package: "provider".into(), kind: if public_payload_used { "reexport".into() } else { "struct".into() }, path: "Payload".into() };
            assert_eq!(scan.unused.contains_key(&published), !public_payload_used, "only the public spelling of the same type is credited");
            let unused = ApiKey { package: "provider".into(), kind: "reexport".into(), path: "UnusedAlias".into() };
            assert!(scan.items.contains(&unused) && scan.unused.contains_key(&unused), "an unrelated alias remains unused");
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_cause1_cfg_test_file_is_not_production_use() {
        let root = workspace_use_fixture("#[cfg(test)] mod checks;", "");
        fs::write(
            root.path().join("provider/src/lib.rs"),
            "pub struct Report { pub value: usize } pub fn parse() {}",
        )
        .expect("provider");
        fs::write(
            root.path().join("consumer/src/checks.rs"),
            "fn check() { let _ = provider::Report { value: 1 }; provider::parse(); }",
        )
        .expect("test module");
        let scan = scan_public_surface(root.path()).expect("test-only scan");
        for (kind, path) in [("field", "Report::value"), ("function", "parse")] {
            let key = ApiKey {
                package: "provider".into(),
                kind: kind.into(),
                path: path.into(),
            };
            assert!(
                scan.unused.contains_key(&key),
                "test-only file must not credit production use of {path}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_cause2_inferred_iterator_receiver_preserves_field_use() {
        let root = workspace_use_fixture("fn inspect(part: &provider::Part) { for family in part.families.iter().rev() { let _ = family.domain; } }", "");
        fs::write(
            root.path().join("provider/src/lib.rs"),
            "pub struct Family { pub domain: usize } pub struct Part { pub families: Vec<Family> }",
        )
        .expect("provider");
        let scan = scan_public_surface(root.path()).expect("receiver scan");
        let key = ApiKey {
            package: "provider".into(),
            kind: "field".into(),
            path: "Family::domain".into(),
        };
        assert!(
            !scan.unused.contains_key(&key),
            "declared Vec element through iter/rev must retain its exact field owner"
        );
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_cause3_gated_module_keeps_foreign_support_consumers() {
        let root = workspace_use_fixture(
            "",
            "fn test_helper() { let _ = provider::support::fixture(); }",
        );
        fs::write(
            root.path().join("provider/src/lib.rs"),
            "#[cfg(any(feature = \"test-support\", test))] pub mod support;",
        )
        .expect("provider");
        fs::write(root.path().join("provider/src/support.rs"), "pub enum Cause { Built } pub fn fixture() -> Cause { Cause::Built } pub fn unused() {}").expect("support module");
        let scan = scan_public_surface(root.path()).expect("gated scan");
        let unused = ApiKey {
            package: "provider".into(),
            kind: "function".into(),
            path: "support::unused".into(),
        };
        assert!(
            scan.unused.contains_key(&unused),
            "genuinely unused gated item remains reported"
        );
        for (kind, path) in [
            ("enum", "support::Cause"),
            ("variant", "support::Cause::Built"),
            ("function", "support::fixture"),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: kind.into(),
                path: path.into(),
            };
            assert!(
                !scan.unused.contains_key(&key),
                "foreign test consumer of gated API must retain {path}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_cause3_excluded_non_fuzz_binary_never_credits_support_use() {
        let root = workspace_use_fixture("", "");
        fs::write(root.path().join("Cargo.toml"), "[workspace]\nmembers = [\"provider\", \"consumer\"]\nexclude = [\"fuzz\"]\nresolver = \"2\"\n").expect("workspace");
        fs::write(root.path().join("provider/src/lib.rs"), "#[cfg(any(feature = \"test-support\", test))] pub mod support { pub fn fuzzed() {} pub fn unused() {} }").expect("provider");
        fs::create_dir_all(root.path().join("fuzz/src")).expect("fuzz directory");
        fs::write(root.path().join("fuzz/Cargo.toml"), "[package]\nname = \"fuzz\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\nprovider = { path = \"../provider\", features = [\"test-support\"] }\n[[bin]]\nname = \"ordinary\"\npath = \"src/main.rs\"\n").expect("non-fuzz manifest");
        fs::write(
            root.path().join("fuzz/src/main.rs"),
            "fn main() { provider::support::fuzzed(); }",
        )
        .expect("fuzz consumer");
        let scan = scan_public_surface(root.path()).expect("excluded fuzz scan");
        for path in ["support::fuzzed", "support::unused"] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "function".into(),
                path: path.into(),
            };
            assert!(
                scan.unused.contains_key(&key),
                "current product-workspace boundary excludes fuzz support use of {path}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_cause4_locally_constructed_foreign_consumed_enum_variant_is_used() {
        let root = workspace_use_fixture("fn inspect(_: &provider::Cause) {}", "");
        fs::write(
            root.path().join("provider/src/lib.rs"),
            "pub enum Cause { Built, Dormant } pub fn make() -> Cause { Cause::Built }",
        )
        .expect("provider");
        let scan = scan_public_surface(root.path()).expect("enum scan");
        let key = ApiKey {
            package: "provider".into(),
            kind: "variant".into(),
            path: "Cause::Built".into(),
        };
        assert!(
            !scan.unused.contains_key(&key),
            "locally constructed variant of a foreign-consumed enum is used"
        );
    }

    #[test]
    #[trace("FR-060-AC-10", "FR-060-AC-11")]
    fn qsl4755_cause1_test_imports_and_types_never_seed_production_use() {
        let root = workspace_use_fixture("#[cfg(test)] use provider::Only; #[cfg(test)] struct Context { value: provider::Only } #[cfg(test)] mod checks { use provider::Support; fn exercise() { let _ = Support; } } fn shipped() { provider::live(); }", "");
        fs::write(root.path().join("provider/src/lib.rs"), "pub struct Only; #[cfg(feature = \"test-support\")] pub struct Support; pub fn live() {}").expect("provider");
        let scan = scan_public_surface(root.path()).expect("channel scan");
        for (kind, path, unused) in [
            ("struct", "Only", true),
            ("struct", "Support", false),
            ("function", "live", false),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: kind.into(),
                path: path.into(),
            };
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "production/test channel for {path}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_cause4_requires_real_local_construction_and_foreign_enum_use() {
        let root = workspace_use_fixture("fn inspect(_: &provider::Cause) {}", "");
        fs::write(root.path().join("provider/src/lib.rs"), "pub enum Cause { Built, Dormant, PatternOnly, TestOnly, Tuple(usize), Named { value: usize } } pub enum Local { Built } fn produce() { let _ = Cause::Built; let _ = Cause::Tuple(1); let _ = Cause::Named { value: 1 }; let _ = Local::Built; } fn inspect(cause: Cause) { if let Cause::PatternOnly = cause {} } #[cfg(test)] fn test() { let _ = Cause::TestOnly; }").expect("provider");
        let scan = scan_public_surface(root.path()).expect("construction scan");
        for (path, unused) in [
            ("Cause::Built", false),
            ("Cause::Tuple", false),
            ("Cause::Named", false),
            ("Cause::Dormant", true),
            ("Cause::PatternOnly", true),
            ("Cause::TestOnly", true),
            ("Local::Built", true),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "variant".into(),
                path: path.into(),
            };
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "local construction qualification for {path}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_cause2_sequences_keep_identity_and_unknown_receivers_unknown() {
        let root = workspace_use_fixture("fn inspect(slice: &[provider::Family], array: [provider::Family; 2], foreign: &provider::Foreign) { for family in slice.iter().rev() { let _ = family.domain; } for family in array { let _ = family.bound; } for family in foreign.iter() { let _ = family.unknown; } } mod shadow { struct Vec<T>(T); impl<T> Vec<T> { fn iter(&self) -> impl Iterator<Item=&T> { std::iter::once(&self.0) } } fn inspect(value: Vec<provider::Family>) { for family in value.iter() { let _ = family.shadowed; } } }", "");
        fs::write(root.path().join("provider/src/lib.rs"), "pub struct Family { pub domain: usize, pub bound: usize, pub unknown: usize, pub shadowed: usize } pub struct Foreign; impl Foreign { pub fn iter(&self) -> impl Iterator<Item=Family> { std::iter::empty() } }").expect("provider");
        let scan = scan_public_surface(root.path()).expect("sequence identity scan");
        for (path, unused) in [
            ("Family::domain", false),
            ("Family::bound", false),
            ("Family::unknown", true),
            ("Family::shadowed", true),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "field".into(),
                path: path.into(),
            };
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "sequence identity for {path}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_cause3_verified_fuzz_and_tool_tests_only_credit_gated_items() {
        let root = workspace_use_fixture("", "");
        fs::write(root.path().join("Cargo.toml"), "[workspace]\nmembers = [\"provider\", \"consumer\", \"xtask\"]\nexclude = [\"fuzz\"]\nresolver = \"2\"\n").expect("workspace");
        fs::write(root.path().join("provider/src/lib.rs"), "#[cfg(feature = \"test-support\")] pub mod support { pub struct Value; pub fn fuzzed() -> Value { Value } pub fn tested() {} pub fn unit_tested() {} pub fn tool_production_only() {} pub fn unused() {} } pub fn ungated() {} #[cfg(feature = \"ordinary\")] pub fn unknown_gate() {}").expect("provider");
        for directory in ["fuzz/targets", "xtask/src", "xtask/tests"] {
            fs::create_dir_all(root.path().join(directory)).expect("root directories");
        }
        fs::write(root.path().join("fuzz/Cargo.toml"), "[package]\nname = \"fuzz\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[package.metadata]\ncargo-fuzz = true\n[workspace]\n[dependencies]\nprovider = { path = \"../provider\", features = [\"test-support\"] }\n[[bin]]\nname = \"fuzz\"\npath = \"targets/fuzz.rs\"\ntest = false\n").expect("fuzz manifest");
        fs::write(root.path().join("fuzz/targets/fuzz.rs"), "fn main() { let _ = provider::support::fuzzed(); provider::ungated(); provider::unknown_gate(); }").expect("fuzz root");
        fs::write(root.path().join("xtask/Cargo.toml"), "[package]\nname = \"xtask\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\nprovider = { path = \"../provider\", features = [\"test-support\"] }\n").expect("tool manifest");
        fs::write(
            root.path().join("xtask/src/lib.rs"),
            "use provider::support::tool_production_only; fn tool() { tool_production_only(); } #[cfg(test)] mod checks { #[test] fn unit() { provider::support::unit_tested(); } }",
        )
        .expect("tool production");
        fs::write(
            root.path().join("xtask/tests/support.rs"),
            "#[test] fn check() { provider::support::tested(); }",
        )
        .expect("tool test");
        let scan = scan_public_surface(root.path()).expect("verified support scan");
        for (kind, path, unused) in [
            ("function", "support::fuzzed", false),
            ("function", "support::tested", false),
            ("function", "support::unit_tested", false),
            ("struct", "support::Value", false),
            ("function", "support::tool_production_only", true),
            ("function", "support::unused", true),
            ("function", "ungated", true),
            ("function", "unknown_gate", true),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: kind.into(),
                path: path.into(),
            };
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "verified test-use qualification for {path}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_cause3_tool_root_discovery_respects_cargo_target_flags() {
        let root = workspace_use_fixture("", "");
        fs::write(
            root.path().join("Cargo.toml"),
            "[workspace]\nmembers = [\"provider\", \"consumer\", \"xtask\"]\nresolver = \"2\"\n",
        )
        .expect("workspace");
        fs::write(root.path().join("provider/src/lib.rs"), "#[cfg(feature = \"test-support\")] pub mod support { pub fn accepted() {} pub fn orphan() {} pub fn disabled_unit() {} }").expect("provider");
        for directory in ["xtask/src", "xtask/tests", "xtask/checks"] {
            fs::create_dir_all(root.path().join(directory)).expect("tool roots");
        }
        fs::write(root.path().join("xtask/Cargo.toml"), "[package]\nname = \"xtask\"\nversion = \"0.1.0\"\nedition = \"2021\"\nautotests = false\n[lib]\ntest = false\n[dependencies]\nprovider = { path = \"../provider\", features = [\"test-support\"] }\n[[test]]\nname = \"accepted\"\npath = \"checks/accepted.rs\"\n").expect("tool manifest");
        fs::write(
            root.path().join("xtask/src/lib.rs"),
            "#[cfg(test)] mod tests { #[test] fn check() { provider::support::disabled_unit(); } }",
        )
        .expect("disabled unit root");
        fs::write(
            root.path().join("xtask/tests/orphan.rs"),
            "#[test] fn check() { provider::support::orphan(); }",
        )
        .expect("disabled automatic target");
        fs::write(
            root.path().join("xtask/checks/accepted.rs"),
            "#[test] fn check() { provider::support::accepted(); }",
        )
        .expect("declared target");
        let scan = scan_public_surface(root.path()).expect("Cargo target flags");
        for (path, unused) in [
            ("support::accepted", false),
            ("support::orphan", true),
            ("support::disabled_unit", true),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "function".into(),
                path: path.into(),
            };
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "manifest target identity for {path}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn qsl4755_cause2_provider_private_vec_alias_is_not_a_standard_container() {
        let root = workspace_use_fixture("fn inspect(part: &provider::Part) { for value in part.values.iter() { let _ = value.member; } }", "");
        fs::write(root.path().join("provider/src/lib.rs"), "pub struct Element { pub member: usize } pub struct Other { pub member: usize } mod fake { pub struct Bag<T>(pub std::marker::PhantomData<T>); impl<T> Bag<T> { pub fn iter(&self) -> std::iter::Empty<super::Other> { std::iter::empty() } } } type Vec<T> = fake::Bag<T>; pub struct Part { pub values: Vec<Element> }").expect("provider private alias");
        let scan = scan_public_surface(root.path()).expect("private Vec identity");
        let key = ApiKey {
            package: "provider".into(),
            kind: "field".into(),
            path: "Element::member".into(),
        };
        assert!(
            scan.unused.contains_key(&key),
            "a private alias named Vec cannot invent the iterator's element type"
        );
    }

    fn workspace_use_fixture(source: &str, integration: &str) -> tempfile::TempDir {
        let root = tempfile::tempdir().expect("fixture root");
        let write = |relative: &str, contents: &str| {
            let path = root.path().join(relative);
            fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            fs::write(path, contents).expect("fixture file");
        };
        write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"provider\", \"consumer\"]\nresolver = \"2\"\n",
        );
        write("provider/Cargo.toml", "[package]\nname = \"provider\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[features]\ntest-support = []\n");
        write("provider/src/lib.rs", "mod definitions;\npub mod facade { pub use crate::definitions::{Record, Support, Ungated}; }\npub use facade::{Record, Support, Ungated};\n");
        write("provider/src/definitions.rs", "pub struct Record { pub value: usize }\n#[cfg(feature = \"test-support\")] pub struct Support;\npub struct Ungated;\npub struct Unused;\n");
        write("consumer/Cargo.toml", "[package]\nname = \"consumer\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[lib]\nname = \"consumer_api\"\n[features]\ntest-support = []\n[dependencies]\nprovider = { path = \"../provider\", features = [\"test-support\"] }\n");
        write("consumer/src/lib.rs", source);
        write("consumer/tests/it/main.rs", integration);
        root
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_public_reexport_uses_the_provider_definition() {
        let root = workspace_use_fixture("pub use provider::Record;\n", "");
        let scan = scan_public_surface(root.path()).expect("source scan");
        let record = ApiKey {
            package: "provider".into(),
            kind: "struct".into(),
            path: "definitions::Record".into(),
        };
        assert!(
            scan.items.contains(&record),
            "provider definition is inventoried"
        );
        assert!(
            !scan.unused.contains_key(&record),
            "a public re-export uses the provider definition"
        );
        assert!(
            scan.unused
                .keys()
                .any(|key| key.path == "definitions::Unused"),
            "unrelated definitions remain unused"
        );
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_struct_literal_uses_the_provider_fields() {
        let root = workspace_use_fixture(
            "fn construct() { let _ = provider::Record { value: 7 }; }\n",
            "",
        );
        let scan = scan_public_surface(root.path()).expect("source scan");
        for (kind, path) in [
            ("struct", "definitions::Record"),
            ("field", "definitions::Record::value"),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: kind.into(),
                path: path.into(),
            };
            assert!(
                scan.items.contains(&key),
                "literal target is inventoried: {key}"
            );
            assert!(
                !scan.unused.contains_key(&key),
                "literal construction uses {key}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_integration_uses_require_test_support() {
        let root = workspace_use_fixture(
            "#[cfg(feature = \"test-support\")] pub struct LocalSupport;\npub struct LocalUngated;\n",
            "#[test] fn exercise() { let _ = provider::Support; let _ = provider::Ungated; let _ = consumer_api::LocalSupport; let _ = consumer_api::LocalUngated; }\n",
        );
        let scan = scan_public_surface(root.path()).expect("source scan");
        for (package, path, unused) in [
            ("provider", "definitions::Support", false),
            ("provider", "definitions::Ungated", true),
            ("consumer", "LocalSupport", false),
            ("consumer", "LocalUngated", true),
        ] {
            let key = ApiKey {
                package: package.into(),
                kind: "struct".into(),
                path: path.into(),
            };
            assert!(
                scan.items.contains(&key),
                "test target is inventoried: {key}"
            );
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "tests preserve only test-support items: {key}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_glob_reexports_respect_local_type_shadowing() {
        let root = workspace_use_fixture(
            "fn consume() { let _ = provider::Record { value: 1 }; }",
            "",
        );
        fs::write(root.path().join("provider/src/lib.rs"),
            "mod defs { pub struct Record { pub value: usize } }\npub mod facade { pub struct Record { pub value: usize } pub use crate::defs::*; }\npub use facade::Record;\n"
        ).expect("provider source");
        let scan = scan_public_surface(root.path()).expect("source scan");
        for (kind, suffix) in [("struct", "Record"), ("field", "Record::value")] {
            let shadowed = ApiKey {
                package: "provider".into(),
                kind: kind.into(),
                path: format!("defs::{suffix}"),
            };
            let visible = ApiKey {
                package: "provider".into(),
                kind: kind.into(),
                path: format!("facade::{suffix}"),
            };
            assert!(
                scan.unused.contains_key(&shadowed),
                "shadowed item stays unused: {shadowed}"
            );
            assert!(
                !scan.unused.contains_key(&visible),
                "literal uses visible item: {visible}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_struct_literals_and_values_resolve_separate_namespaces() {
        for (source, const_unused, struct_unused) in [
            (
                "fn consume() { let _ = provider::Record { value: 7 }; }",
                true,
                false,
            ),
            ("fn consume() { let _ = provider::Record; }", false, true),
        ] {
            let root = workspace_use_fixture(source, "");
            fs::write(root.path().join("provider/src/lib.rs"),
                "mod defs { pub struct Record { pub value: usize } } pub use crate::defs::*; pub const Record: usize = 0;"
            ).expect("provider source");
            let scan = scan_public_surface(root.path()).expect("source scan");
            for (kind, path, unused) in [
                ("const", "Record", const_unused),
                ("struct", "defs::Record", struct_unused),
                ("field", "defs::Record::value", struct_unused),
            ] {
                let key = ApiKey {
                    package: "provider".into(),
                    kind: kind.into(),
                    path: path.into(),
                };
                assert_eq!(
                    scan.unused.contains_key(&key),
                    unused,
                    "syntax selects its Rust namespace: {key}"
                );
            }
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_explicit_value_import_does_not_shadow_a_glob_type() {
        let root = workspace_use_fixture(
            "fn consume() { let _ = provider::Record { value: 7 }; }",
            "",
        );
        fs::write(root.path().join("provider/src/lib.rs"),
            "mod defs { pub struct Record { pub value: usize } } mod values { pub const Record: usize = 0; } pub use crate::defs::*; pub use crate::values::Record;"
        ).expect("provider source");
        let scan = scan_public_surface(root.path()).expect("source scan");
        for (kind, path, unused) in [
            ("const", "values::Record", true),
            ("struct", "defs::Record", false),
            ("field", "defs::Record::value", false),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: kind.into(),
                path: path.into(),
            };
            assert!(
                scan.items.contains(&key),
                "definition is inventoried: {key}"
            );
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "explicit values and glob types have separate namespaces: {key}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_private_imports_and_opaque_exports_preserve_facade_consumers() {
        let root = workspace_use_fixture("use provider::Choice::*; fn consume(_: provider::Opaque) { let _ = provider::Record { value: 7 }; let _ = First; }", "");
        fs::write(
            root.path().join("provider/src/hidden.rs"),
            "pub struct Record { pub value: usize }",
        )
        .expect("undeclared source file");
        fs::write(root.path().join("provider/src/lib.rs"),
            "mod defs { pub struct Record { pub value: usize } pub enum Choice { First, Second } } use crate::defs as hidden; pub use hidden::{Record, Choice}; macro_rules! declare { () => { pub struct Opaque; }; } mod generated { declare!(); } pub use generated::Opaque;"
        ).expect("provider source");
        let scan = scan_public_surface(root.path()).expect("source scan");
        for (kind, path) in [
            ("struct", "defs::Record"),
            ("field", "defs::Record::value"),
            ("enum", "defs::Choice"),
            ("variant", "defs::Choice::First"),
            ("variant", "defs::Choice::Second"),
            ("reexport", "Opaque"),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: kind.into(),
                path: path.into(),
            };
            assert!(
                scan.items.contains(&key),
                "definition or declared opaque API is inventoried: {key}"
            );
            assert!(
                !scan.unused.contains_key(&key),
                "facade consumer reaches this binding: {key}"
            );
        }
        assert!(
            !scan
                .items
                .iter()
                .any(|key| key.kind == "reexport" && key.path == "hidden"),
            "private imports do not become public inventory rows"
        );
        let orphan = ApiKey {
            package: "provider".into(),
            kind: "struct".into(),
            path: "hidden::Record".into(),
        };
        assert!(
            scan.unused.contains_key(&orphan),
            "an undeclared physical file cannot replace the real private import binding"
        );
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_recursive_module_aliases_stop_at_the_source_cycle() {
        let root = workspace_use_fixture(
            "fn consume(_: provider::m::left::right::X, _: provider::Ordinary) {}",
            "",
        );
        fs::write(root.path().join("provider/src/lib.rs"),
            "pub mod m { pub struct X; pub use crate::m as left; pub use crate::m as right; }\nmod leaf { pub struct Ordinary; }\nmod facade { pub use crate::leaf::Ordinary; }\npub use facade::Ordinary;\npub use leaf::Ordinary as Extra1; pub use leaf::Ordinary as Extra2; pub use leaf::Ordinary as Extra3;\n"
        ).expect("provider source");
        let scan = scan_public_surface(root.path()).expect("bounded source scan");
        let aliases: Vec<_> = scan
            .aliases
            .keys()
            .filter(|key| key.package == "provider" && key.path.starts_with("m::"))
            .collect();
        assert_eq!(
            aliases.len(),
            4,
            "each module alias contributes its module and X, without re-entering m"
        );
        for path in ["m::X", "leaf::Ordinary"] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "struct".into(),
                path: path.into(),
            };
            assert!(
                !scan.unused.contains_key(&key),
                "recursive alias and ordinary chain both resolve: {key}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_glob_inventory_does_not_depend_on_declaration_order() {
        let mut inventories = Vec::new();
        for source in [
            "pub use facade::*; mod facade { pub use crate::defs::Record; } mod defs { pub struct Record; }",
            "mod facade { pub use crate::defs::Record; } pub use facade::*; mod defs { pub struct Record; }",
        ] {
            let root = workspace_use_fixture("fn consume(_: provider::Record) {}", "");
            fs::write(root.path().join("provider/src/lib.rs"), source).expect("provider source");
            let scan = scan_public_surface(root.path()).expect("source scan");
            assert!(!scan.items.iter().any(|key| key.kind == "reexport" && key.path == "facade"), "an unresolved glob creates no placeholder item");
            let record = ApiKey { package: "provider".into(), kind: "struct".into(), path: "defs::Record".into() };
            assert!(!scan.unused.contains_key(&record), "root glob reaches its definition");
            inventories.push((scan.items, scan.unused, scan.aliases));
        }
        assert_eq!(
            inventories[0], inventories[1],
            "declaration order does not change inventory or uses"
        );
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn workspace_binary_integration_keeps_a_dependency_named_like_its_package() {
        let root =
            workspace_use_fixture("", "fn consume(_: client::Support, _: client::Ungated) {}");
        fs::write(root.path().join("consumer/Cargo.toml"),
            "[package]\nname = \"client\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dev-dependencies]\nclient = { package = \"provider\", path = \"../provider\", features = [\"test-support\"] }\n"
        ).expect("binary manifest");
        fs::remove_file(root.path().join("consumer/src/lib.rs")).expect("remove fixture library");
        fs::write(root.path().join("consumer/src/main.rs"), "fn main() {}\n")
            .expect("binary source");
        let scan = scan_public_surface(root.path()).expect("source scan");
        for (path, unused) in [
            ("definitions::Support", false),
            ("definitions::Ungated", true),
        ] {
            let key = ApiKey {
                package: "provider".into(),
                kind: "struct".into(),
                path: path.into(),
            };
            assert_eq!(
                scan.unused.contains_key(&key),
                unused,
                "binary dependency retains test-only policy: {key}"
            );
        }
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn nested_facade_usage_marks_the_defining_struct_used() {
        let root = tempfile::tempdir().expect("fixture root");
        let write = |relative: &str, contents: &str| {
            let path = root.path().join(relative);
            fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            fs::write(path, contents).expect("fixture file");
        };
        write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"provider\", \"consumer\"]\nresolver = \"2\"\n",
        );
        write(
            "provider/Cargo.toml",
            "[package]\nname = \"provider\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        write("provider/src/lib.rs", "pub mod contract_check;\n");
        write(
            "provider/src/contract_check.rs",
            "mod vocabulary;\npub use self::vocabulary::ContractTargetData;\n",
        );
        write(
            "provider/src/contract_check/vocabulary.rs",
            "pub struct ContractTargetData;\n",
        );
        write("consumer/Cargo.toml", "[package]\nname = \"consumer\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\nprovider = { path = \"../provider\" }\n");
        write("consumer/src/lib.rs", "use provider::contract_check::ContractTargetData;\nfn consume(_: ContractTargetData) {}\n");

        let current = scan_public_surface(root.path()).expect("source scan");
        let target = ApiKey {
            package: "provider".to_owned(),
            kind: "struct".to_owned(),
            path: "contract_check::vocabulary::ContractTargetData".to_owned(),
        };
        assert!(current.items.contains(&target), "definition is inventoried");
        assert!(
            !current.unused.contains_key(&target),
            "a production consumer of the nested facade uses its definition: {:?}",
            current.unused
        );
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn crate_level_test_support_does_not_report_test_consumers_as_public_users() {
        let root = tempfile::tempdir().expect("fixture root");
        let write = |relative: &str, contents: &str| {
            let path = root.path().join(relative);
            fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            fs::write(path, contents).expect("file");
        };
        write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"provider\", \"consumer\"]\nresolver = \"2\"\n",
        );
        write(
            "provider/Cargo.toml",
            "[package]\nname = \"provider\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[features]\ntest-support = []\n",
        );
        write(
            "provider/src/lib.rs",
            "#![cfg(feature = \"test-support\")]\npub struct TestHelper;\n",
        );
        write(
            "consumer/Cargo.toml",
            "[package]\nname = \"consumer\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dev-dependencies]\nprovider = { path = \"../provider\", features = [\"test-support\"] }\n",
        );
        write("consumer/src/lib.rs", "");
        write(
            "consumer/tests/support.rs",
            "use provider::TestHelper;\nfn use_helper(_: TestHelper) {}\n",
        );

        let current = scan_public_surface(root.path()).expect("source scan");
        let target = ApiKey {
            package: "provider".to_owned(),
            kind: "struct".to_owned(),
            path: "TestHelper".to_owned(),
        };
        assert!(current.items.contains(&target), "helper is inventoried");
        assert!(
            !current.unused.contains_key(&target),
            "crate-level test-support APIs used by tests do not create public findings"
        );
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn constructing_a_facade_struct_uses_its_public_fields() {
        let root = tempfile::tempdir().expect("fixture root");
        let write = |relative: &str, contents: &str| {
            let path = root.path().join(relative);
            fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            fs::write(path, contents).expect("fixture file");
        };
        write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"provider\", \"consumer\"]\nresolver = \"2\"\n",
        );
        write(
            "provider/Cargo.toml",
            "[package]\nname = \"provider\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        write(
            "provider/src/lib.rs",
            "mod vocabulary;\npub use crate::vocabulary::Facts;\n",
        );
        write(
            "provider/src/vocabulary.rs",
            "pub struct Facts { pub value: bool }\n",
        );
        write("consumer/Cargo.toml", "[package]\nname = \"consumer\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\nprovider = { path = \"../provider\" }\n");
        write(
            "consumer/src/lib.rs",
            "fn produce() -> provider::Facts { provider::Facts { value: true } }\n",
        );

        let current = scan_public_surface(root.path()).expect("source scan");
        for (kind, path) in [
            ("field", "vocabulary::Facts::value"),
            ("reexport", "Facts::value"),
        ] {
            let field = ApiKey {
                package: "provider".to_owned(),
                kind: kind.to_owned(),
                path: path.to_owned(),
            };
            assert!(current.items.contains(&field), "field is inventoried");
            assert!(
                !current.unused.contains_key(&field),
                "a production struct literal supplies this field: {:?}",
                current.unused
            );
        }
    }

    /// A moved item kept at its old path: `old::Item` now re-exports
    /// `new::Item`, whose row replaces the old one. The re-export adds no row,
    /// and the same re-export without the replacement row is reported.
    #[test]
    #[trace("FR-060-AC-11")]
    fn a_re_export_of_a_moved_item_is_not_a_second_item() {
        let root = tempfile::tempdir().expect("fixture root");
        let write = |relative: &str, contents: &str| {
            let path = root.path().join(relative);
            fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            fs::write(path, contents).expect("fixture file");
        };
        write("Cargo.toml", "[workspace]\nmembers = [\"a\"]\n");
        write("a/Cargo.toml", "[package]\nname = \"a\"\n");
        write("a/src/lib.rs", "mod new;\nmod old;\n");
        write("a/src/new.rs", "pub struct Item;\n");
        write("a/src/old.rs", "pub use crate::new::Item;\n");
        let check = |rows: &str| check_with_baseline(root.path(), rows).expect("check runs");

        let moved = "origin\ta\tstruct\told::Item\nbaseline\ta\tstruct\tnew::Item\treplaces\ta\tstruct\told::Item\n";
        let (report, passed) = check(moved);
        assert!(passed, "{report}");

        let unrecorded = "origin\ta\tstruct\told::Item\n";
        let (report, passed) = check(unrecorded);
        assert!(!passed, "{report}");
        assert!(
            report.contains("a\treexport\told::Item: new unused public item"),
            "{report}"
        );
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn a_planned_extraction_can_replace_only_the_same_item_without_growth() {
        let root = tempfile::tempdir().expect("fixture root");
        let write = |relative: &str, contents: &str| {
            let path = root.path().join(relative);
            fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            fs::write(path, contents).expect("fixture file");
        };
        write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"fsl-package\", \"fsl-package-base\"]\nresolver = \"2\"\n",
        );
        write(
            "fsl-package/Cargo.toml",
            "[package]\nname = \"fsl-package\"\n",
        );
        write("fsl-package/src/lib.rs", "");
        write(
            "fsl-package-base/Cargo.toml",
            "[package]\nname = \"fsl-package-base\"\n",
        );
        write("fsl-package-base/src/lib.rs", "pub struct Moved;\n");
        write(
            "spec/architecture/package-split.toml",
            "version = 1\nsource = \"fsl-package/src\"\n[[crates]]\nname = \"fsl-package-base\"\nrank = 0\npaths = [\"base\"]\n",
        );

        let check = |rows: &str| check_with_baseline(root.path(), rows).expect("check runs");
        let moved = "origin\tfsl-package\tstruct\tMoved\nbaseline\tfsl-package-base\tstruct\tMoved\treplaces\tfsl-package\tstruct\tMoved\n";
        let (report, passed) = check(moved);
        assert!(passed, "{report}");

        let wrong_item = "origin\tfsl-package\tstruct\tMoved\nbaseline\tfsl-package-base\tstruct\tOther\treplaces\tfsl-package\tstruct\tMoved\n";
        let (report, passed) = check(wrong_item);
        assert!(!passed, "{report}");
        assert!(
            report.contains("must preserve kind and item path"),
            "{report}"
        );

        fs::remove_file(root.path().join("spec/architecture/package-split.toml"))
            .expect("remove extraction plan");
        let (report, passed) = check(moved);
        assert!(!passed, "{report}");
        assert!(
            report.contains("not an allowed same-crate or planned extraction replacement"),
            "{report}"
        );
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn cross_crate_method_replacement_requires_the_exact_module_move() {
        let api = |package: &str, path: &str| ApiKey {
            package: package.to_owned(),
            kind: "method".to_owned(),
            path: path.to_owned(),
        };
        let target = api("fsl-package-base", "read_limits::NativeJoinLimits::budget");
        let origin = api("fsl-package", "checked_v2::NativeJoinLimits::budget");
        assert!(same_replacement_item(&target, &origin));

        let wrong_module = api("fsl-package", "other::NativeJoinLimits::budget");
        assert!(!same_replacement_item(&target, &wrong_module));

        let wrong_type = api("fsl-package", "checked_v2::DifferentLimits::budget");
        assert!(!same_replacement_item(&target, &wrong_type));
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn source_split_replacement_uses_the_declared_destination_path() {
        let root = tempfile::tempdir().expect("fixture root");
        let write = |relative: &str, contents: &str| {
            let path = root.path().join(relative);
            fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            fs::write(path, contents).expect("file");
        };
        write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"fsl-semantics\", \"fsl-semantics-check\"]\nresolver = \"2\"\n",
        );
        write(
            "fsl-semantics/Cargo.toml",
            "[package]\nname = \"fsl-semantics\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        write("fsl-semantics/src/lib.rs", "");
        write(
            "fsl-semantics-check/Cargo.toml",
            "[package]\nname = \"fsl-semantics-check\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        write(
            "fsl-semantics-check/src/lib.rs",
            "pub mod check { pub struct Moved; }\n",
        );
        write(
            "spec/architecture/semantics-split.toml",
            "version = 1\nsource = \"fsl-semantics/src\"\n[[crates]]\nname = \"check\"\nrank = 3\npaths = [\"check\"]\n",
        );

        let baseline = "origin\tfsl-semantics\tmodule\tcheck\norigin\tfsl-semantics\tstruct\tcheck::Moved\nbaseline\tfsl-semantics-check\tmodule\tcheck\treplaces\tfsl-semantics\tmodule\tcheck\nbaseline\tfsl-semantics-check\tstruct\tcheck::Moved\treplaces\tfsl-semantics\tstruct\tcheck::Moved\n";
        let (report, passed) = check_with_baseline(root.path(), baseline).expect("check runs");
        assert!(passed, "{report}");

        let source = ApiKey {
            package: "fsl-semantics".to_owned(),
            kind: "struct".to_owned(),
            path: "check::Moved".to_owned(),
        };
        let correct_owner = ApiKey {
            package: "fsl-semantics-check".to_owned(),
            kind: "struct".to_owned(),
            path: "check::Moved".to_owned(),
        };
        assert!(source_split_replacement_is_planned(
            root.path(),
            &correct_owner,
            &source
        ));

        let wrong_owner = ApiKey {
            package: "fsl-semantics-foreign".to_owned(),
            kind: "struct".to_owned(),
            path: "check::Moved".to_owned(),
        };
        assert!(!source_split_replacement_is_planned(
            root.path(),
            &wrong_owner,
            &source
        ));

        let wrong_path = ApiKey {
            package: "fsl-semantics-check".to_owned(),
            kind: "struct".to_owned(),
            path: "unlisted::Moved".to_owned(),
        };
        let wrong_path_origin = ApiKey {
            package: "fsl-semantics".to_owned(),
            kind: "struct".to_owned(),
            path: "unlisted::Moved".to_owned(),
        };
        assert!(!source_split_replacement_is_planned(
            root.path(),
            &wrong_path,
            &wrong_path_origin
        ));
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn later_split_source_keeps_its_frozen_parent_for_package_counts() {
        let root = tempfile::tempdir().expect("fixture root");
        let write = |relative: &str, contents: &str| {
            let path = root.path().join(relative);
            fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            fs::write(path, contents).expect("file");
        };
        write(
            "spec/architecture/replay-split.toml",
            "version = 1\nsource = \"fsl-replay/src\"\n[[crates]]\nname = \"envelopes\"\npackage = \"fsl-replay-base\"\nrank = 0\npaths = [\"bounds\"]\n",
        );
        write(
            "spec/architecture/replay-base-split.toml",
            "version = 1\nsource = \"fsl-replay-base/src\"\n[[crates]]\nname = \"envelopes\"\npackage = \"fsl-replay-base\"\nrank = 0\npaths = [\"bounds\"]\n",
        );

        assert_eq!(
            extracted_source_package(root.path(), "fsl-replay-base"),
            Some("fsl-replay".to_owned())
        );
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn replay_split_replacement_uses_the_declared_source_package() {
        let root = tempfile::tempdir().expect("fixture root");
        let write = |relative: &str, contents: &str| {
            let path = root.path().join(relative);
            fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            fs::write(path, contents).expect("file");
        };
        write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"fsl-replay\", \"fsl-replay-base\"]\nresolver = \"2\"\n",
        );
        write(
            "fsl-replay/Cargo.toml",
            "[package]\nname = \"fsl-replay\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        write("fsl-replay/src/lib.rs", "");
        write(
            "fsl-replay-base/Cargo.toml",
            "[package]\nname = \"fsl-replay-base\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        write(
            "fsl-replay-base/src/lib.rs",
            "pub mod moved { pub struct Moved; }\n",
        );
        write(
            "spec/architecture/replay-split.toml",
            "version = 1\nsource = \"fsl-replay/src\"\n[[crates]]\nname = \"envelopes\"\npackage = \"fsl-replay-base\"\nrank = 0\npaths = [\"moved\"]\n",
        );

        let baseline = "origin\tfsl-replay\tstruct\tmoved::Moved\norigin\tfsl-replay-base\tmodule\tmoved\nbaseline\tfsl-replay-base\tmodule\tmoved\nbaseline\tfsl-replay-base\tstruct\tmoved::Moved\treplaces\tfsl-replay\tstruct\tmoved::Moved\n";
        let (report, passed) = check_with_baseline(root.path(), baseline).expect("check runs");
        assert!(passed, "{report}");

        write(
            "fsl-replay-base/src/lib.rs",
            "pub mod moved { pub struct Moved; }\npub mod unrelated { pub struct Unrelated; }\n",
        );
        let unrelated_path = "origin\tfsl-replay\tstruct\tmoved::Moved\norigin\tfsl-replay-base\tmodule\tmoved\nbaseline\tfsl-replay-base\tmodule\tmoved\nbaseline\tfsl-replay-base\tstruct\tmoved::Moved\treplaces\tfsl-replay\tstruct\tmoved::Moved\norigin\tfsl-replay\tstruct\tunrelated::Unrelated\norigin\tfsl-replay-base\tmodule\tunrelated\nbaseline\tfsl-replay-base\tmodule\tunrelated\nbaseline\tfsl-replay-base\tstruct\tunrelated::Unrelated\treplaces\tfsl-replay\tstruct\tunrelated::Unrelated\n";
        let (report, passed) =
            check_with_baseline(root.path(), unrelated_path).expect("check runs");
        assert!(!passed, "{report}");
        assert!(
            report.contains("not an allowed same-crate or planned extraction replacement"),
            "{report}"
        );
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn replay_split_replacement_uses_the_longest_declared_path() {
        let assignments = vec![
            PlannedSourcePaths {
                source_package: "fsl-replay".to_owned(),
                package: "fsl-engine-protocol".to_owned(),
                paths: vec!["spine".to_owned()],
            },
            PlannedSourcePaths {
                source_package: "fsl-replay".to_owned(),
                package: "fsl-replay-clause".to_owned(),
                paths: vec!["spine::native_result".to_owned()],
            },
        ];
        let key = ApiKey {
            package: "fsl-engine-protocol".to_owned(),
            kind: "struct".to_owned(),
            path: "spine::native_result::ItemRunOutcome".to_owned(),
        };
        let origin = ApiKey {
            package: "fsl-replay".to_owned(),
            kind: "struct".to_owned(),
            path: key.path.clone(),
        };

        let owner = planned_owner(&key.path, &assignments).expect("path has a planned owner");
        assert_eq!(owner.package, "fsl-replay-clause");
        assert!(!replay_replacement_is_planned(
            &key,
            &origin,
            &BTreeMap::new(),
            &assignments,
            &[],
            &BTreeMap::new(),
        ));
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn replay_split_reexport_uses_its_resolved_physical_alias() {
        let root = tempfile::tempdir().expect("fixture root");
        let write = |relative: &str, contents: &str| {
            let path = root.path().join(relative);
            fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            fs::write(path, contents).expect("file");
        };
        write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"fsl-replay\", \"fsl-replay-base\"]\nresolver = \"2\"\n",
        );
        write(
            "fsl-replay/Cargo.toml",
            "[package]\nname = \"fsl-replay\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\nfsl-replay-base = { path = \"../fsl-replay-base\" }\n",
        );
        write("fsl-replay/src/lib.rs", "");
        write(
            "fsl-replay-base/Cargo.toml",
            "[package]\nname = \"fsl-replay-base\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        write(
            "fsl-replay-base/src/lib.rs",
            "pub mod proof_result { pub struct InconclusiveCause; pub struct DifferentCause; }\npub mod protocol_analysis { pub use crate::proof_result::InconclusiveCause; }\n",
        );
        write(
            "spec/architecture/replay-split.toml",
            "version = 1\nsource = \"fsl-replay/src\"\n[[crates]]\nname = \"protocol\"\npackage = \"fsl-engine-protocol\"\nrank = 3\npaths = [\"protocol_analysis\"]\n",
        );
        write(
            "spec/architecture/replay-base-split.toml",
            "version = 1\nsource = \"fsl-replay-base/src\"\n[origin_reexports]\n\"protocol_analysis::InconclusiveCause\" = \"proof_result::InconclusiveCause\"\n[[crates]]\nname = \"envelopes\"\npackage = \"fsl-replay-base\"\nrank = 0\npaths = [\"proof_result\"]\n",
        );

        let surface = scan_public_surface(root.path()).expect("scan runs");
        let key = ApiKey {
            package: "fsl-replay-base".to_owned(),
            kind: "reexport".to_owned(),
            path: "protocol_analysis::InconclusiveCause".to_owned(),
        };
        let origin = ApiKey {
            package: "fsl-replay".to_owned(),
            kind: "reexport".to_owned(),
            path: key.path.clone(),
        };
        assert_eq!(
            surface.aliases.get(&key),
            Some(&ApiKey {
                package: "fsl-replay-base".to_owned(),
                kind: "struct".to_owned(),
                path: "proof_result::InconclusiveCause".to_owned(),
            })
        );
        let replay_assignments = replay_split_assignments(root.path(), "replay-split.toml");
        let base_assignments = replay_split_assignments(root.path(), "replay-base-split.toml");
        assert!(replay_replacement_is_planned(
            &key,
            &origin,
            &surface.aliases,
            &replay_assignments,
            &base_assignments,
            &replay_base_origin_aliases(root.path()),
        ));

        write(
            "fsl-replay-base/src/lib.rs",
            "pub mod proof_result { pub struct InconclusiveCause; pub struct DifferentCause; }\npub mod protocol_analysis { pub use crate::proof_result::DifferentCause as InconclusiveCause; }\n",
        );
        let redirected = scan_public_surface(root.path()).expect("redirected scan runs");
        assert!(!replay_replacement_is_planned(
            &key,
            &origin,
            &redirected.aliases,
            &replay_assignments,
            &base_assignments,
            &replay_base_origin_aliases(root.path()),
        ));

        write(
            "spec/architecture/replay-base-split.toml",
            "version = 1\nsource = \"fsl-replay-base/src\"\n[[crates]]\nname = \"envelopes\"\npackage = \"fsl-replay-base\"\nrank = 0\npaths = [\"unrelated\"]\n",
        );
        let base_assignments = replay_split_assignments(root.path(), "replay-base-split.toml");
        assert!(!replay_replacement_is_planned(
            &key,
            &origin,
            &surface.aliases,
            &replay_assignments,
            &base_assignments,
            &replay_base_origin_aliases(root.path()),
        ));
    }

    fn fixture() -> tempfile::TempDir {
        let root = tempfile::tempdir().expect("fixture root");
        fs::write(
            root.path().join("Cargo.toml"),
            "[workspace]\nmembers = [\"provider\", \"consumer\"]\nresolver = \"2\"\n",
        )
        .unwrap();
        fs::create_dir_all(root.path().join("provider/src")).unwrap();
        fs::write(root.path().join("provider/Cargo.toml"), "[package]\nname = \"provider\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[features]\ntest-support = []\n").unwrap();
        fs::write(root.path().join("provider/src/lib.rs"), "pub struct Used;\npub struct Unused;\npub struct TestOnly;\n#[cfg(test)] pub struct PureTestOnly;\n#[cfg(feature = \"test-support\")] pub struct SupportOnly;\n#[cfg(feature = \"test-support\")] pub struct SupportUnused;\n#[cfg(not(feature = \"test-support\"))] pub struct NegativeSupport;\n#[cfg(feature = \"test-support-extra\")] pub struct NearMatchSupport;\n#[cfg(any(feature = \"test-support\", feature = \"production\"))] pub struct MixedSupport;\n#[cfg(all(feature = \"test-support\", feature = \"production\"))] pub struct AllSupport;\npub struct Service;\nimpl Service { pub fn called(&self) {} pub fn dormant(&self) {} }\npub struct Metrics { pub used: usize, pub dormant: usize, pub value: usize }\npub trait Hooks { fn called(&self); fn dormant(&self) {} }\npub mod internal { pub struct ReExported; impl ReExported { pub fn works(&self) {} } }\npub use internal::ReExported as PublicAlias;\npub mod globbed { pub struct ViaGlob; }\npub use globbed::*;\n").unwrap();
        fs::OpenOptions::new()
            .append(true)
            .open(root.path().join("provider/src/lib.rs"))
            .unwrap()
            .write_all(b"#[cfg(feature = \"test-support\")] pub fn gated_item() {}\n#[cfg(feature = \"ordinary\")] pub fn ordinary_feature() {}\n#[cfg(any(test, feature = \"test-support\"))] pub fn test_or_support() {}\n#[cfg(feature = \"test-support\")] pub mod inline_support { pub struct HiddenInlineChild; }\n#[cfg(feature = \"test-support\")] pub mod gated_file;\n")
            .unwrap();
        fs::write(
            root.path().join("provider/src/gated_file.rs"),
            "pub struct HiddenOutOfLine;\npub mod nested { pub struct HiddenNested; }\n",
        )
        .unwrap();
        fs::OpenOptions::new()
            .append(true)
            .open(root.path().join("provider/src/lib.rs"))
            .unwrap()
            .write_all(b"#[cfg(feature = \"test-support\")] pub struct SupportAdapter;\n#[cfg(feature = \"test-support\")] impl serde::Serialize for SupportAdapter { fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error> where S: serde::Serializer { match PlainCause::Only { PlainCause::Only => {} } serializer.serialize_unit() } }\n")
            .unwrap();
        fs::OpenOptions::new().append(true).open(root.path().join("provider/src/lib.rs")).unwrap().write_all(b"test_support_public!(pub(crate), struct MacroUsed;);\ntest_support_public!(pub(crate), enum MacroUnused { Variant });\ntest_support_public!(pub(crate), mod inline_unused { pub struct Child; });\ntest_support_public!(pub(crate), mod file_unused;);\ntest_support_public!(pub(crate), mod file_called;);\ntest_support_public!(pub, mod exposed;);\n").unwrap();
        fs::write(
            root.path().join("provider/src/file_unused.rs"),
            "pub struct Child;\n",
        )
        .unwrap();
        fs::write(
            root.path().join("provider/src/file_called.rs"),
            "pub struct CalledChild;\n",
        )
        .unwrap();
        fs::write(
            root.path().join("provider/src/exposed.rs"),
            "pub struct ExposedCalled;\n",
        )
        .unwrap();
        fs::OpenOptions::new().append(true).open(root.path().join("provider/src/lib.rs")).unwrap().write_all(b"#[derive(serde::Serialize)] pub enum WireCause { Allowed }\npub enum PlainCause { Only }
pub enum PlainOther { Other }\npub fn ignored() {}\npub struct WireStruct;\npub enum ManualCause { Encoded }\npub struct WireEnvelope;\nimpl serde::Serialize for WireEnvelope { fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error> where S: serde::Serializer { serializer.serialize_unit() } }\nimpl WireEnvelope { fn encode_manual(&self, cause: ManualCause) { match cause { ManualCause::Encoded => {} } } }\npub mod collision { pub enum SharedName { Variant } }\npub use collision::SharedName;\npub mod wired { pub enum SharedName { Encoded } pub struct Adapter; impl serde::Serialize for Adapter { fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error> where S: serde::Serializer { match SharedName::Encoded { SharedName::Encoded => {} } serializer.serialize_unit() } } }\npub struct RootAdapter;\nimpl serde::Serialize for RootAdapter { fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error> where S: serde::Serializer { match wired::SharedName::Encoded { wired::SharedName::Encoded => {} } serializer.serialize_unit() } }\npub mod separated;\npub mod codec;\npub use separated::Separate;\npub mod peer { pub enum Shared { RootVariant } }\npub use peer::Shared as RootShared;\npub mod inner { pub mod peer { pub enum Shared { NestedVariant } } pub struct Adapter; impl serde::Serialize for Adapter { fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error> where S: serde::Serializer { match peer::Shared::NestedVariant { peer::Shared::NestedVariant => {} } serializer.serialize_unit() } } }\npub mod aliased { pub enum Shared { Variant } }\npub use aliased::Shared as Alias;\npub struct AliasAdapter;\nimpl serde::Serialize for AliasAdapter { fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error> where S: serde::Serializer { match Alias::Variant { Alias::Variant => {} } serializer.serialize_unit() } }\n").unwrap();
        fs::write(
            root.path().join("provider/src/separated.rs"),
            "pub enum Separate { Value }\n",
        )
        .unwrap();
        fs::write(root.path().join("provider/src/codec.rs"), "use crate::separated::Separate;\nimpl serde::Serialize for Separate { fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error> where S: serde::Serializer { serializer.serialize_unit() } }\n").unwrap();

        fs::create_dir_all(root.path().join("consumer/src")).unwrap();
        fs::create_dir_all(root.path().join("consumer/tests")).unwrap();
        fs::write(root.path().join("consumer/Cargo.toml"), "[package]\nname = \"consumer\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\nprovider = { path = \"../provider\" }\n[dev-dependencies]\nprovider = { path = \"../provider\", features = [\"test-support\"] }\n").unwrap();
        fs::write(root.path().join("consumer/src/lib.rs"), "use provider::{Metrics, PublicAlias, Service, Used, ViaGlob};\npub struct Local;\nimpl provider::Hooks for Local { fn called(&self) {} }\npub struct Wrapped { metrics: Metrics }\npub fn use_api(_: Used) { let service: Service = Service; service.called(); let alias: PublicAlias = PublicAlias; alias.works(); let _: ViaGlob = ViaGlob; let wrapped = Wrapped { metrics: Metrics { used: 1, dormant: 0, value: 0 } }; assert_eq!(wrapped.metrics.used, 1); let decoy = LocalDecoy { value: 2 }; assert_eq!(decoy.value, 2); }\npub struct LocalDecoy { value: usize }\npub fn use_hook(hook: &dyn provider::Hooks) { hook.called(); }\n").unwrap();
        fs::write(
            root.path().join("consumer/tests/api.rs"),
            "use provider::{exposed::ExposedCalled, file_called::CalledChild, MacroUsed, MixedSupport, SupportOnly, TestOnly, AllSupport};\nfn exercise(_: MacroUsed, _: SupportOnly, _: TestOnly, _: MixedSupport, _: CalledChild, _: AllSupport, _: ExposedCalled) { provider::test_or_support(); }\n",
        )
        .unwrap();
        root
    }

    fn wire_row_baseline(fixture: &tempfile::TempDir, path: &str) -> String {
        let current = scan_public_surface(fixture.path()).expect("source scan");
        let mut rows = String::new();
        for key in current.unused.keys().filter(|key| key.path != path) {
            rows.push_str(&format!("origin\t{key}\n"));
            rows.push_str(&format!("baseline\t{key}\n"));
        }
        rows.push_str(&format!(
            "origin\tprovider\twire\t{path}\nbaseline\tprovider\twire\t{path}\n"
        ));
        rows
    }

    fn check_wire_row(fixture: &tempfile::TempDir, path: &str) -> (String, bool) {
        let baseline = wire_row_baseline(fixture, path);
        check_with_baseline(fixture.path(), &baseline).expect("workspace scan completes")
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn used_items_are_accepted_and_unused_or_test_only_items_are_rejected() {
        let fixture = fixture();
        let unused = scan_public_surface(fixture.path())
            .expect("source scan")
            .unused;
        let paths: Vec<_> = unused.keys().map(|key| key.path.as_str()).collect();
        assert!(paths.contains(&"Unused"));
        assert!(paths.contains(&"Service::dormant"));
        assert!(paths.contains(&"TestOnly"));
        assert!(!paths.contains(&"PureTestOnly"));
        assert!(paths.contains(&"MacroUnused"));
        assert!(paths.contains(&"MacroUnused::Variant"));
        assert!(paths.contains(&"NegativeSupport"));
        assert!(paths.contains(&"NearMatchSupport"));
        assert!(paths.contains(&"MixedSupport"));
        assert!(!paths.contains(&"AllSupport"));
        assert!(!paths.contains(&"Used"));
        assert!(!paths.contains(&"Service::called"));
        assert!(!paths.contains(&"Metrics::used"));
        assert!(!paths.contains(&"Metrics::dormant"));
        assert!(!paths.contains(&"Metrics::value"));
        assert!(!paths.contains(&"Hooks::called"));
        assert!(!paths.contains(&"PublicAlias"));
        assert!(!paths.contains(&"PublicAlias::works"));
        assert!(!paths.contains(&"ViaGlob"));
        assert!(!paths.contains(&"SupportOnly"));
        assert!(!paths.contains(&"test_or_support"));
        assert!(!paths.contains(&"AllSupport"));
        assert!(!paths.contains(&"MacroUsed"));
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn a_public_factory_return_carrier_used_without_naming_its_type_is_used() {
        let root = tempfile::tempdir().expect("fixture root");
        let write = |relative: &str, contents: &str| {
            let path = root.path().join(relative);
            fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            fs::write(path, contents).expect("fixture file");
        };
        write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"provider\", \"consumer\"]\nresolver = \"2\"\n",
        );
        write(
            "provider/Cargo.toml",
            "[package]\nname = \"provider\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        write(
            "provider/src/lib.rs",
            "mod carrier;\npub use carrier::Carrier;\npub fn make() -> Carrier { Carrier::new() }\n",
        );
        write(
            "provider/src/carrier.rs",
            "pub struct Carrier { pub used: usize, pub borrowed: usize, pub dormant: usize }\nimpl Carrier {\n    pub(crate) fn new() -> Self { Self { used: 1, borrowed: 2, dormant: 0 } }\n}\n",
        );
        write(
            "consumer/Cargo.toml",
            "[package]\nname = \"consumer\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\nprovider = { path = \"../provider\" }\n",
        );
        write(
            "consumer/src/lib.rs",
            "pub fn consume() -> usize { provider::make().used }\npub fn borrow(c: &provider::Carrier) -> usize { c.borrowed }\n",
        );
        let scan = scan_public_surface(root.path()).expect("source scan");
        let factory = ApiKey {
            package: "provider".to_owned(),
            kind: "function".to_owned(),
            path: "make".to_owned(),
        };
        assert!(scan.items.contains(&factory), "factory must be scanned");
        assert!(!scan.unused.contains_key(&factory), "factory is called");
        let carriers = [
            ApiKey {
                package: "provider".to_owned(),
                kind: "struct".to_owned(),
                path: "carrier::Carrier".to_owned(),
            },
            ApiKey {
                package: "provider".to_owned(),
                kind: "reexport".to_owned(),
                path: "Carrier".to_owned(),
            },
        ];
        for carrier in &carriers {
            assert!(
                scan.items.contains(carrier),
                "carrier must be scanned: {carrier}"
            );
        }
        let used_field = ApiKey {
            package: "provider".to_owned(),
            kind: "field".to_owned(),
            path: "carrier::Carrier::used".to_owned(),
        };
        assert!(
            scan.items.contains(&used_field),
            "used field must be scanned"
        );
        assert!(
            !scan.unused.contains_key(&used_field),
            "the consumer reads the public field"
        );
        let borrowed_field = ApiKey {
            package: "provider".to_owned(),
            kind: "field".to_owned(),
            path: "carrier::Carrier::borrowed".to_owned(),
        };
        assert!(
            !scan.unused.contains_key(&borrowed_field),
            "a borrowed public parameter exposes its read field"
        );
        let dormant_field = ApiKey {
            package: "provider".to_owned(),
            kind: "field".to_owned(),
            path: "carrier::Carrier::dormant".to_owned(),
        };
        assert!(
            scan.items.contains(&dormant_field),
            "sibling field must be scanned"
        );
        assert!(
            scan.unused.contains_key(&dormant_field),
            "an unread public sibling remains unused"
        );
        let wrongly_unused: Vec<_> = carriers
            .iter()
            .filter(|carrier| scan.unused.contains_key(*carrier))
            .collect();
        assert!(
            wrongly_unused.is_empty(),
            "the consumer constructs and reads the factory's public return carrier: {wrongly_unused:?}"
        );
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn a_generic_factory_field_access_uses_the_outer_carrier_field() {
        let root = tempfile::tempdir().expect("fixture root");
        let write = |relative: &str, contents: &str| {
            let path = root.path().join(relative);
            fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            fs::write(path, contents).expect("fixture file");
        };
        write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"provider\", \"consumer\"]\nresolver = \"2\"\n",
        );
        write(
            "provider/Cargo.toml",
            "[package]\nname = \"provider\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        write(
            "provider/src/lib.rs",
            "pub struct Apple { pub value: usize }\npub struct Wrapper<T> { pub value: T }\npub fn make() -> Wrapper<Apple> { Wrapper { value: Apple { value: 1 } } }\n",
        );
        write(
            "consumer/Cargo.toml",
            "[package]\nname = \"consumer\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\nprovider = { path = \"../provider\" }\n",
        );
        write(
            "consumer/src/lib.rs",
            "pub fn consume() { let _apple = provider::make().value; }\n",
        );

        let scan = scan_public_surface(root.path()).expect("source scan");
        for (path, expected_unused) in [
            ("Wrapper", false),
            ("Wrapper::value", false),
            ("Apple", false),
            ("Apple::value", true),
        ] {
            let key = ApiKey {
                package: "provider".to_owned(),
                kind: if path.contains("::") {
                    "field"
                } else {
                    "struct"
                }
                .to_owned(),
                path: path.to_owned(),
            };
            assert!(
                scan.items.contains(&key),
                "API item must be inventoried: {key}"
            );
            assert_eq!(
                scan.unused.contains_key(&key),
                expected_unused,
                "unexpected reachability for {key}"
            );
        }
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn test_support_items_remain_unless_another_crates_tests_call_them() {
        let fixture = fixture();
        let scan = scan_public_surface(fixture.path()).expect("source scan");
        assert!(scan
            .items
            .iter()
            .any(|key| key.kind == "wire" && key.path == "PlainCause::Only"));
        let paths = scan
            .unused
            .keys()
            .map(|key| key.path.as_str())
            .collect::<std::collections::BTreeSet<_>>();
        let mixed_support = ApiKey {
            package: "provider".to_owned(),
            kind: "struct".to_owned(),
            path: "MixedSupport".to_owned(),
        };
        assert!(scan.items.contains(&mixed_support));
        assert!(scan.unused.contains_key(&mixed_support));
        assert!(paths.contains("ordinary_feature"));
        for excluded in ["PureTestOnly"] {
            assert!(!scan.items.iter().any(|key| key.path == excluded));
        }
        for retained in [
            "SupportUnused",
            "inline_unused",
            "inline_unused::Child",
            "file_unused",
            "file_unused::Child",
            "exposed",
            "exposed::ExposedCalled",
            "gated_item",
            "inline_support",
            "inline_support::HiddenInlineChild",
            "gated_file",
            "gated_file::HiddenOutOfLine",
            "gated_file::nested",
            "gated_file::nested::HiddenNested",
        ] {
            assert!(
                paths.contains(retained),
                "missing unused public item: {retained}"
            );
        }
        assert!(!paths.contains("file_called"));
        assert!(!paths.contains("file_called::CalledChild"));
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn unsupported_test_support_public_macro_forms_fail_scanning() {
        let fixture = fixture();
        fs::OpenOptions::new()
            .append(true)
            .open(fixture.path().join("provider/src/lib.rs"))
            .expect("provider source")
            .write_all(b"test_support_public!(pub(crate), const Unsupported: usize = 1;);\n")
            .expect("append unsupported macro form");
        let error = scan_public_surface(fixture.path())
            .err()
            .expect("unsupported macro is diagnosed");
        assert!(error.contains("unsupported test_support_public! form"));
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn any_cfg_requires_test_support_only_when_every_production_alternative_does() {
        let support_only: syn::Attribute =
            syn::parse_quote!(#[cfg(any(test, feature = "test-support"))]);
        let mixed_alternative: syn::Attribute =
            syn::parse_quote!(#[cfg(any(feature = "test-support", feature = "production"))]);
        assert!(has_test_support(std::slice::from_ref(&support_only)));
        assert!(!has_test_support(std::slice::from_ref(&mixed_alternative)));
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn engine_homes_allows_only_the_listed_module_move_from_fsl_command() {
        let root = tempfile::tempdir().expect("fixture root");
        let architecture = root.path().join("spec/architecture");
        fs::create_dir_all(&architecture).expect("architecture directory");
        fs::write(
            architecture.join("engine-homes.toml"),
            "[[crates]]\nname = \"fsl-analyze\"\npaths = [\"tl_lowering_result\"]\n",
        )
        .expect("plan fixture");
        let origin = ApiKey {
            package: "fsl-command".to_owned(),
            kind: "enum".to_owned(),
            path: "command::wire::tl_lowering_result::ClassificationLossKind".to_owned(),
        };
        let moved = ApiKey {
            package: "fsl-analyze".to_owned(),
            kind: "enum".to_owned(),
            path: "tl_lowering_result::ClassificationLossKind".to_owned(),
        };
        assert!(engine_homes_replacement_is_planned(
            root.path(),
            &moved,
            &origin
        ));

        let unlisted = ApiKey {
            path: "unlisted::ClassificationLossKind".to_owned(),
            ..moved
        };
        assert!(!engine_homes_replacement_is_planned(
            root.path(),
            &unlisted,
            &origin
        ));
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn baseline_entries_cannot_be_added_outside_the_origin_inventory() {
        let fixture = fixture();
        let original = "origin\tprovider\tstruct\tUnused\nbaseline\tprovider\tstruct\tUnused\n";
        let changed = format!("{original}baseline\tprovider\tstruct\tNewItem\n");
        let (report, passed) =
            check_with_baseline(fixture.path(), &changed).expect("the workspace scan completes");
        assert!(!passed);
        assert!(report.contains("baseline entry is not in the frozen origin inventory"));
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn active_baseline_cannot_add_an_origin_row_with_a_matching_active_row() {
        let fixture = fixture();
        let frozen = "origin\tprovider\tstruct\tUnused\n";
        let attempted = "baseline\tprovider\tstruct\tUnused\norigin\tprovider\tstruct\tNewItem\nbaseline\tprovider\tstruct\tNewItem\n";
        let error = check_with_origin_and_baseline(fixture.path(), frozen, attempted)
            .expect_err("the active inventory cannot rewrite its origin");
        assert!(error.contains("active baseline may contain baseline rows only"));
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn a_new_unused_public_item_fails_with_an_empty_baseline() {
        let fixture = fixture();
        let (report, passed) =
            check_with_baseline(fixture.path(), "").expect("the workspace scan completes");
        assert!(!passed);
        assert!(report.contains("provider\tstruct\tUnused: new unused public item"));
    }

    fn replacement_baseline(fixture: &tempfile::TempDir, replacements: &[&str]) -> String {
        let current = scan_public_surface(fixture.path()).expect("source scan");
        let mut rows = String::from("origin\tprovider\tstruct\tUnused\n");
        for key in current.unused.keys().filter(|key| {
            !(key.package == "provider"
                && key.kind == "struct"
                && (key.path == "Unused" || replacements.contains(&key.path.as_str())))
        }) {
            rows.push_str(&format!("origin\t{key}\n"));
            rows.push_str(&format!("baseline\t{key}\n"));
        }
        for path in replacements {
            rows.push_str(&format!(
                "baseline\tprovider\tstruct\t{path}\treplaces\tprovider\tstruct\tUnused\n"
            ));
        }
        rows
    }

    fn replace_fixture_item(fixture: &tempfile::TempDir, keep_origin: bool) {
        let source = fs::read_to_string(fixture.path().join("provider/src/lib.rs")).unwrap();
        let source = if keep_origin {
            source
        } else {
            source.replace("pub struct Unused;\n", "")
        };
        fs::write(
            fixture.path().join("provider/src/lib.rs"),
            format!("{source}\npub struct NewApi;\npub struct AnotherApi;\n"),
        )
        .unwrap();
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn baseline_accepts_one_for_one_replacement_of_removed_origin_item() {
        let fixture = fixture();
        replace_fixture_item(&fixture, false);
        let baseline = replacement_baseline(&fixture, &["NewApi"]);
        let (report, passed) =
            check_with_baseline(fixture.path(), &baseline).expect("workspace scan completes");
        assert!(passed, "{report}");
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn baseline_rejects_replacement_while_origin_item_still_exists() {
        let fixture = fixture();
        replace_fixture_item(&fixture, true);
        let baseline = replacement_baseline(&fixture, &["NewApi"]);
        let (report, passed) =
            check_with_baseline(fixture.path(), &baseline).expect("workspace scan completes");
        assert!(!passed);
        assert!(report.contains("replacement origin row provider\tstruct\tUnused still exists"));
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn baseline_rejects_using_one_origin_row_for_two_replacements() {
        let fixture = fixture();
        replace_fixture_item(&fixture, false);
        let baseline = replacement_baseline(&fixture, &["NewApi", "AnotherApi"]);
        let (report, passed) =
            check_with_baseline(fixture.path(), &baseline).expect("workspace scan completes");
        assert!(!passed);
        assert!(report.contains("replaced more than once"));
        assert!(
            report.contains("active public-surface count")
                && report.contains("exceeds frozen origin count")
        );
    }
    #[trace("FR-060-AC-11")]
    #[test]
    fn wire_rows_accept_serialized_root_enum_variants() {
        let fixture = fixture();
        let (report, passed) = check_wire_row(&fixture, "WireCause::Allowed");
        assert!(passed, "{report}");
        let (report, passed) = check_wire_row(&fixture, "ManualCause::Encoded");
        assert!(passed, "{report}");
        let (report, passed) = check_wire_row(&fixture, "separated::Separate::Value");
        assert!(passed, "{report}");
        let (report, passed) = check_wire_row(&fixture, "aliased::Shared::Variant");
        assert!(passed, "{report}");
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn wire_rows_reject_functions() {
        let fixture = fixture();
        let (report, passed) = check_wire_row(&fixture, "ignored");
        assert!(!passed);
        assert!(report.contains(
            "wire row must name a variant of a serialized enum on the crate root surface"
        ));
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn wire_rows_reject_methods() {
        let fixture = fixture();
        let (report, passed) = check_wire_row(&fixture, "Service::dormant");
        assert!(!passed);
        assert!(report.contains(
            "wire row must name a variant of a serialized enum on the crate root surface"
        ));
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn wire_rows_reject_structs() {
        let fixture = fixture();
        let (report, passed) = check_wire_row(&fixture, "WireStruct");
        assert!(!passed);
        assert!(report.contains(
            "wire row must name a variant of a serialized enum on the crate root surface"
        ));
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn wire_rows_reject_variants_of_non_wire_enums() {
        let fixture = fixture();
        let (report, passed) = check_wire_row(&fixture, "PlainOther::Other");
        assert!(!passed);
        assert!(report.contains(
            "wire row must name a variant of a serialized enum on the crate root surface"
        ));
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn wire_rows_reject_same_named_enum_in_another_module() {
        let fixture = fixture();
        let (report, passed) = check_wire_row(&fixture, "collision::SharedName::Variant");
        assert!(!passed);
        assert!(report.contains(
            "wire row must name a variant of a serialized enum on the crate root surface"
        ));
    }

    #[trace("FR-060-AC-11")]
    #[test]
    fn wire_rows_reject_ambiguous_relative_enum_paths() {
        let fixture = fixture();
        let (report, passed) = check_wire_row(&fixture, "peer::Shared::RootVariant");
        assert!(!passed);
        assert!(report.contains(
            "wire row must name a variant of a serialized enum on the crate root surface"
        ));
    }
}
