// SPDX-License-Identifier: AGPL-3.0-or-later
//! Declared split dependencies and the eight engines' defining replay owners.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use ix_trace_rs::implements;

use super::{packages, Package};
use crate::layering::DependencyKind;
use crate::reexports::{Form, Workspace};

mod features;

const FACADE: &str = "fsl-replay";
const BASE: &str = "fsl-replay-base";
const ENGINES: [&str; 8] = [
    "fsl-engine-arms",
    "fsl-engine-explicit",
    "fsl-engine-kernel",
    "fsl-engine-plan",
    "fsl-engine-probabilistic",
    "fsl-engine-protocol",
    "fsl-engine-statistical",
    "fsl-engine-zone",
];

#[derive(Clone)]
pub(super) struct DependencyEdge {
    pub(super) alias: String,
    pub(super) target: String,
    kind: DependencyKind,
    location: String,
    features: BTreeSet<String>,
    default_features: bool,
    optional: bool,
}

type Permission<'a> = dyn Fn(&str, &str, DependencyKind) -> Result<bool, String> + 'a;

/// Registration is deliberately separate from layering permission.
pub(super) struct OutsideSplitRoles<'a> {
    permitted: &'a Permission<'a>,
}

/// Check outside-package dependencies even when no widened-items file exists.
#[implements("FR-059-AC-25")]
pub fn check_outside_dependencies(root: &Path, facade: &str) -> Result<Vec<String>, String> {
    dependency_problems(&packages(root)?.members, facade, None)
}

/// Check all eight registered engine roots and their declared replay edges.
/// `permitted` queries the existing layering policy with the actual package,
/// target and kind. It must retain normal/dev union and separate build rights.
/// No policy or feature-activation table is maintained by this guard.
#[implements("FR-059-AC-25")]
pub fn check_replay_boundary(
    root: &Path,
    permitted: &dyn Fn(&str, &str, DependencyKind) -> Result<bool, String>,
) -> Result<Vec<String>, String> {
    let packages = packages(root)?;
    let missing = registration_problems(&packages.members);
    if !missing.is_empty() {
        return Ok(missing);
    }
    let roles = OutsideSplitRoles { permitted };
    let mut problems = dependency_problems(&packages.members, FACADE, Some(&roles))?;
    problems.extend(features::problems(
        &packages.members,
        packages.separate_build_features,
    )?);
    problems.extend(source_problems(root)?);
    Ok(problems)
}

#[implements("FR-059-AC-25")]
fn registration_problems(packages: &BTreeMap<String, Package>) -> Vec<String> {
    std::iter::once(FACADE)
        .chain(std::iter::once(BASE))
        .chain(ENGINES)
        .filter_map(|name| match packages.get(name) {
            None => Some(format!(
                "replay boundary: required package {name} is not registered"
            )),
            Some(package) if !package.root.join("src/lib.rs").is_file() => Some(format!(
                "replay boundary: required source root for {name} is missing: {}",
                package.root.join("src/lib.rs").display()
            )),
            Some(_) => None,
        })
        .collect()
}

#[implements("FR-059-AC-25")]
pub(super) fn dependency_problems(
    packages: &BTreeMap<String, Package>,
    facade: &str,
    roles: Option<&OutsideSplitRoles<'_>>,
) -> Result<Vec<String>, String> {
    let prefix = format!("{facade}-");
    let mut problems = Vec::new();
    for (name, package) in packages {
        if name == facade || name.starts_with(&prefix) {
            continue;
        }
        let engine = roles.is_some() && ENGINES.contains(&name.as_str());
        for edge in &package.dependencies {
            if engine && edge.target == facade {
                problems.push(format!(
                    "{name} -> {}: forbidden {} dependency at {}; engines may depend only on {BASE}",
                    edge.target, edge.kind.as_str(), edge.location
                ));
            } else if edge.target.starts_with(&prefix) {
                let admitted = if engine && edge.target == BASE {
                    match roles {
                        Some(roles) => (roles.permitted)(name, &edge.target, edge.kind)?,
                        None => false,
                    }
                } else {
                    false
                };
                if !admitted {
                    problems.push(format!(
                        "{name} depends on the split crate {}; only {facade} and its split crates may ({} at {})",
                        edge.target, edge.kind.as_str(), edge.location
                    ));
                }
            }
        }
    }
    Ok(problems)
}

#[implements("FR-059-AC-25", "FR-059-AC-15")]
pub(super) fn declared_dependencies(
    manifest: &toml::Value,
    shared: Option<&toml::Value>,
    path: &Path,
) -> Result<Vec<DependencyEdge>, String> {
    let mut edges = Vec::new();
    dependency_tables(manifest, shared, &path.display().to_string(), &mut edges)?;
    if let Some(targets) = manifest.get("target") {
        let targets = targets
            .as_table()
            .ok_or_else(|| format!("{}: target dependencies must be a table", path.display()))?;
        for (selector, table) in targets {
            let location = format!("{} target.{selector:?}", path.display());
            if !table.is_table() {
                return Err(format!("{location}: target selector must contain a table"));
            }
            dependency_tables(table, shared, &location, &mut edges)?;
        }
    }
    Ok(edges)
}

#[implements("FR-059-AC-25", "FR-059-AC-15")]
fn dependency_tables(
    table: &toml::Value,
    shared: Option<&toml::Value>,
    location: &str,
    edges: &mut Vec<DependencyEdge>,
) -> Result<(), String> {
    for (section, alternate, kind) in [
        ("dependencies", None, DependencyKind::Normal),
        (
            "dev-dependencies",
            Some("dev_dependencies"),
            DependencyKind::Dev,
        ),
        (
            "dev_dependencies",
            Some("dev-dependencies"),
            DependencyKind::Dev,
        ),
        (
            "build-dependencies",
            Some("build_dependencies"),
            DependencyKind::Build,
        ),
        (
            "build_dependencies",
            Some("build-dependencies"),
            DependencyKind::Build,
        ),
    ] {
        let Some(dependencies) = table.get(section) else {
            continue;
        };
        let dependencies = dependencies
            .as_table()
            .ok_or_else(|| format!("{location}: {section} must be a table"))?;
        for (alias, declared) in dependencies {
            if let Some(alternate) = alternate.filter(|alternate| {
                table
                    .get(*alternate)
                    .and_then(|table| table.get(alias))
                    .is_some()
            }) {
                return Err(format!(
                    "{location}: ambiguous mixed dependency table spellings for {alias} in {section} and {alternate}"
                ));
            }
            let location = format!("{location} [{section}].{alias}");
            let specification = match declared.get("workspace") {
                Some(toml::Value::Boolean(true)) => shared
                    .and_then(|shared| shared.get(alias))
                    .ok_or_else(|| format!("{location}: missing workspace dependency {alias}"))?,
                Some(_) => return Err(format!("{location}: workspace must be true")),
                None => declared,
            };
            if !specification.is_table() && !specification.is_str() {
                return Err(format!("{location}: dependency must be a string or table"));
            }
            let target = match specification.get("package") {
                Some(package) => package
                    .as_str()
                    .filter(|name| !name.is_empty())
                    .ok_or_else(|| format!("{location}: package must be a nonempty string"))?,
                None => alias,
            };
            let mut features: BTreeSet<String> = string_list(
                specification.get("features"),
                &format!("{location}.features"),
            )?
            .into_iter()
            .collect();
            let inherited = declared.get("workspace").and_then(toml::Value::as_bool) == Some(true);
            if inherited {
                features.extend(string_list(
                    declared.get("features"),
                    &format!("{location}.features"),
                )?);
            }
            let shared_default = default_features(specification, &location)?.unwrap_or(true);
            let default_features = if inherited {
                // Cargo does not let a member disable defaults that the
                // workspace binding enables. A local true can add them.
                let local_default = default_features(declared, &location)?.unwrap_or(false);
                shared_default || local_default
            } else {
                shared_default
            };
            let optional = boolean(declared.get("optional"), &format!("{location}.optional"))?
                .unwrap_or(false);
            edges.push(DependencyEdge {
                alias: alias.to_owned(),
                target: target.to_owned(),
                kind,
                location,
                features,
                default_features,
                optional,
            });
        }
    }
    Ok(())
}

#[implements("FR-059-AC-25")]
fn default_features(value: &toml::Value, location: &str) -> Result<Option<bool>, String> {
    let canonical = boolean(
        value.get("default-features"),
        &format!("{location}.default-features"),
    )?;
    let legacy = boolean(
        value.get("default_features"),
        &format!("{location}.default_features"),
    )?;
    if canonical.is_some() && legacy.is_some() && canonical != legacy {
        return Err(format!(
            "{location}: ambiguous mixed default-features and default_features values"
        ));
    }
    Ok(canonical.or(legacy))
}

#[implements("FR-059-AC-25")]
pub(super) fn declared_features(
    manifest: &toml::Value,
    path: &Path,
) -> Result<BTreeMap<String, Vec<String>>, String> {
    let Some(features) = manifest.get("features") else {
        return Ok(BTreeMap::new());
    };
    let features = features
        .as_table()
        .ok_or_else(|| format!("{}: features must be a table", path.display()))?;
    features
        .iter()
        .map(|(name, values)| {
            Ok((
                name.clone(),
                string_list(
                    Some(values),
                    &format!("{} [features].{name}", path.display()),
                )?,
            ))
        })
        .collect()
}

fn string_list(value: Option<&toml::Value>, location: &str) -> Result<Vec<String>, String> {
    let Some(value) = value else {
        return Ok(Vec::new());
    };
    let values = value
        .as_array()
        .ok_or_else(|| format!("{location}: expected an array of feature names"))?;
    values
        .iter()
        .map(|value| {
            value
                .as_str()
                .filter(|value| !value.is_empty())
                .map(str::to_owned)
                .ok_or_else(|| format!("{location}: expected a nonempty feature name"))
        })
        .collect()
}

fn boolean(value: Option<&toml::Value>, location: &str) -> Result<Option<bool>, String> {
    value
        .map(|value| {
            value
                .as_bool()
                .ok_or_else(|| format!("{location}: expected a boolean"))
        })
        .transpose()
}

#[implements("FR-059-AC-25")]
pub(super) fn separate_build_features(manifest: &toml::Value) -> Result<bool, String> {
    let workspace = manifest.get("workspace");
    let package = manifest.get("package");
    let resolver = workspace
        .and_then(|workspace| workspace.get("resolver"))
        .or_else(|| package.and_then(|package| package.get("resolver")));
    if let Some(resolver) = resolver {
        return match resolver.as_str() {
            Some("1") => Ok(false),
            Some("2" | "3") => Ok(true),
            _ => Err(
                "Cargo.toml: feature reachability cannot interpret the declared resolver"
                    .to_owned(),
            ),
        };
    }
    let edition = package.and_then(|package| package.get("edition"));
    let edition = if edition
        .and_then(|edition| edition.get("workspace"))
        .and_then(toml::Value::as_bool)
        == Some(true)
    {
        Some(
            workspace
                .and_then(|workspace| workspace.get("package"))
                .and_then(|package| package.get("edition"))
                .ok_or_else(|| {
                    "Cargo.toml: missing inherited root package edition for feature reachability"
                        .to_owned()
                })?,
        )
    } else {
        edition
    };
    if edition.is_some_and(|edition| !edition.is_str()) {
        return Err(
            "Cargo.toml: root package edition must be a string for feature reachability".to_owned(),
        );
    }
    match edition.and_then(toml::Value::as_str) {
        Some("2021" | "2024") => Ok(true),
        None | Some("2015" | "2018") => Ok(false),
        _ => Err("Cargo.toml: feature reachability cannot infer the resolver from the root package edition".to_owned()),
    }
}

#[implements("FR-059-AC-25")]
fn source_problems(root: &Path) -> Result<Vec<String>, String> {
    let workspace = Workspace::load_with_test_support(root).map_err(|error| error.to_string())?;
    let mut problems = BTreeSet::new();
    for engine in ENGINES {
        let krate = engine.replace('-', "_");
        if !workspace.has_crate(&krate) {
            return Err(format!(
                "replay boundary: resolver did not register {engine}"
            ));
        }
        for reference in workspace.references(&krate) {
            let candidates = workspace.from_module(&reference.module, &reference.written);
            for candidate in candidates {
                let definitions = if reference.form == Form::Glob {
                    workspace.glob_names(&candidate)
                } else {
                    workspace.definitions(&candidate)
                };
                for path in definitions {
                    for defined in workspace.definitions(&path) {
                        let Some(owner) = defined.first().filter(|owner| {
                            let owner = owner.as_str();
                            (owner == "fsl_replay" || owner.starts_with("fsl_replay_"))
                                && owner != "fsl_replay_base"
                        }) else {
                            continue;
                        };
                        problems.insert(format!(
                            "{}:{}: {engine} names {} ({}); resolved upper owner {} at {}",
                            reference.file,
                            reference.line,
                            reference.written.join("::"),
                            candidate.join("::"),
                            owner.replace('_', "-"),
                            defined.join("::")
                        ));
                    }
                }
            }
        }
    }
    Ok(problems.into_iter().collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::widened_items::tests::{member, write};
    use ix_trace_rs::trace;

    fn fixture() -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        let names: Vec<_> = [FACADE, BASE, "fsl-replay-certificate-check", "tool"]
            .into_iter()
            .chain(ENGINES)
            .collect();
        write(
            dir.path(),
            "Cargo.toml",
            &format!("[workspace]\nmembers = {names:?}\n"),
        );
        for name in names {
            member(dir.path(), name, "", "");
        }
        dir
    }

    fn allowed(_package: &str, target: &str, kind: DependencyKind) -> Result<bool, String> {
        Ok(target == BASE && kind != DependencyKind::Build)
    }

    fn edge(dir: &tempfile::TempDir, engine: &str, table: &str, declaration: &str) {
        write(
            dir.path(),
            &format!("{engine}/Cargo.toml"),
            &format!(
                "[package]\nname = {engine:?}\nedition = \"2021\"\n[{table}]\n{declaration}\n"
            ),
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn all_eight_engine_roots_are_required_without_any_item_rows() {
        for name in [BASE].into_iter().chain(ENGINES) {
            let dir = fixture();
            std::fs::remove_file(dir.path().join(name).join("src/lib.rs")).unwrap();
            let found = check_replay_boundary(dir.path(), &allowed).unwrap();
            assert_eq!(found.len(), 1, "{found:?}");
            assert!(found[0].contains(name), "{found:?}");
            assert!(found[0].contains("required source root"), "{found:?}");
        }
        let dir = fixture();
        let workspace = std::fs::read_to_string(dir.path().join("Cargo.toml")).unwrap();
        write(
            dir.path(),
            "Cargo.toml",
            &workspace.replace(", \"fsl-engine-zone\"", ""),
        );
        let found = check_replay_boundary(dir.path(), &allowed).unwrap();
        assert_eq!(
            found,
            ["replay boundary: required package fsl-engine-zone is not registered"]
        );
    }

    #[test]
    #[trace("FR-059-AC-25", "FR-059-AC-15")]
    fn only_policy_permitted_base_kinds_pass_for_every_engine() {
        for engine in ENGINES {
            for (table, kind) in [
                ("dependencies", DependencyKind::Normal),
                ("dev-dependencies", DependencyKind::Dev),
                ("build-dependencies", DependencyKind::Build),
            ] {
                for target in [BASE, FACADE, "fsl-replay-certificate-check"] {
                    let dir = fixture();
                    edge(&dir, engine, table, &format!("{target} = {{}}"));
                    let found = check_replay_boundary(dir.path(), &allowed).unwrap();
                    if target == BASE && kind != DependencyKind::Build {
                        assert!(found.is_empty(), "{found:?}");
                    } else {
                        assert_eq!(found.len(), 1, "{engine} {table} {target}: {found:?}");
                        assert!(found[0].contains(target), "{found:?}");
                        assert!(found[0].contains(kind.as_str()), "{found:?}");
                        assert!(
                            found[0].contains(&format!("[{table}].{target}")),
                            "{found:?}"
                        );
                    }
                }
            }
        }
        let dir = fixture();
        edge(
            &dir,
            "fsl-engine-statistical",
            "dependencies",
            "fsl-replay-base = {}",
        );
        let found = check_replay_boundary(dir.path(), &|_, _, _| Ok(false)).unwrap();
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found[0].contains("fsl-replay-base"), "{found:?}");
    }

    #[test]
    #[trace("FR-059-AC-25", "FR-059-AC-15")]
    fn inherited_optional_and_target_aliases_name_the_actual_package_and_location() {
        for target in [BASE, "fsl-replay-certificate-check"] {
            for table in [
                "dependencies",
                "target.'cfg(target_os = \"none\")'.dependencies",
            ] {
                let dir = fixture();
                let path = dir.path().join("Cargo.toml");
                let workspace = std::fs::read_to_string(path).unwrap();
                write(dir.path(), "Cargo.toml", &format!(
                    "{workspace}\n[workspace.dependencies]\nalias = {{ package = {target:?}, path = {target:?} }}\n"
                ));
                for defaults in ["[]", "[\"probe\"]"] {
                    edge(&dir, "fsl-engine-statistical", table, &format!("alias = {{ workspace = true, optional = true, default-features = false }}\n[features]\ndefault = {defaults}\nprobe = [\"dep:alias\"]"));
                    let found = check_replay_boundary(dir.path(), &allowed).unwrap();
                    if target == BASE {
                        assert!(found.is_empty(), "{found:?}");
                    } else {
                        assert_eq!(found.len(), 1, "{found:?}");
                        assert!(found[0].contains(target), "{found:?}");
                        assert!(found[0].contains(".alias"), "{found:?}");
                        if table.starts_with("target") {
                            assert!(found[0].contains("target_os"), "{found:?}");
                        }
                    }
                }
            }
        }
        let dir = fixture();
        edge(
            &dir,
            "fsl-engine-statistical",
            "dependencies",
            "alias = { workspace = true }",
        );
        let error = check_replay_boundary(dir.path(), &allowed).unwrap_err();
        assert!(
            error.contains("missing workspace dependency alias"),
            "{error}"
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn legacy_dependency_tables_preserve_upper_owners_and_policy_kinds() {
        for (table, kind) in [
            ("dev_dependencies", "dev"),
            ("build_dependencies", "build"),
            ("target.'cfg(unix)'.dev_dependencies", "dev"),
            ("target.'cfg(unix)'.build_dependencies", "build"),
        ] {
            for inherited in [false, true] {
                let dir = fixture();
                let workspace = std::fs::read_to_string(dir.path().join("Cargo.toml")).unwrap();
                write(dir.path(), "Cargo.toml", &format!("{workspace}\n[workspace.dependencies]\nupper = {{ package = {FACADE:?}, default_features = false }}\n"));
                let declaration = if inherited {
                    "upper = { workspace = true, default_features = false }".to_owned()
                } else {
                    format!("upper = {{ package = {FACADE:?}, default_features = false }}")
                };
                edge(&dir, "fsl-engine-statistical", table, &declaration);
                let found = check_replay_boundary(dir.path(), &allowed).unwrap();
                assert_eq!(found.len(), 1, "{found:?}");
                assert!(found[0].contains(FACADE), "{found:?}");
                assert!(
                    found[0].contains(&format!("{kind} dependency at")),
                    "{found:?}"
                );
                assert!(found[0].contains(".upper"), "{found:?}");
            }
        }
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn mixed_dependency_spellings_merge_distinct_aliases_and_diagnose_conflicts() {
        let dir = fixture();
        edge(&dir, "fsl-engine-statistical", "dev-dependencies", &format!("base = {{ package = {BASE:?} }}\n[dev_dependencies]\nupper = {{ package = {FACADE:?} }}"));
        let found = check_replay_boundary(dir.path(), &allowed).unwrap();
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found[0].contains(FACADE), "{found:?}");
        for table in ["dev", "build"] {
            edge(&dir, "fsl-engine-statistical", &format!("{table}-dependencies"), &format!("upper = {{ package = {BASE:?} }}\n[{table}_dependencies]\nupper = {{ package = {FACADE:?} }}"));
            let error = check_replay_boundary(dir.path(), &allowed).unwrap_err();
            assert!(
                error.contains("ambiguous mixed dependency table spellings"),
                "{error}"
            );
        }
        edge(&dir, "fsl-engine-statistical", "dependencies", &format!("base = {{ package = {BASE:?}, default-features = false, default_features = true }}"));
        let error = check_replay_boundary(dir.path(), &allowed).unwrap_err();
        assert!(
            error.contains("ambiguous mixed default-features and default_features"),
            "{error}"
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn an_unregistered_outside_package_gets_no_base_exception() {
        let dir = fixture();
        edge(
            &dir,
            "tool",
            "dev-dependencies",
            "renamed = { package = \"fsl-replay-base\" }",
        );
        let found = check_replay_boundary(dir.path(), &allowed).unwrap();
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(
            found[0].starts_with("tool depends on the split crate fsl-replay-base"),
            "{found:?}"
        );
        assert!(found[0].contains("dev at tool/Cargo.toml"), "{found:?}");
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn hidden_upper_aliases_resolve_to_the_owner_and_base_aliases_pass() {
        for source in [
            "use fsl_replay::Hidden as Renamed; fn read(_: Renamed) {}",
            "type Alias = fsl_replay::Hidden; fn read(_: Alias) {}",
            "use fsl_replay::aliases::*; fn read(_: Hidden) {}",
            "#[cfg(feature = \"test-support\")] mod probe { type Alias = fsl_replay::Hidden; fn read(_: Alias) {} }",
            "#[cfg(feature = \"probe\")] fn read(_: fsl_replay::Hidden) {}",
        ] {
            let dir = fixture();
            member(dir.path(), "fsl-replay-certificate-check", "", "pub struct Upper;");
            member(dir.path(), FACADE, "", "pub use fsl_replay_certificate_check::Upper as Hidden; pub mod aliases { pub use crate::Hidden; }");
            member(dir.path(), "fsl-engine-statistical", "", source);
            let found = check_replay_boundary(dir.path(), &allowed).unwrap();
            assert!(!found.is_empty(), "{source}");
            assert!(found.iter().any(|problem| problem.contains("resolved upper owner fsl-replay-certificate-check")), "{found:?}");
            assert!(found.iter().any(|problem| problem.contains("fsl_replay::")), "{found:?}");
        }
        let dir = fixture();
        member(dir.path(), BASE, "", "pub struct Vocabulary;");
        member(
            dir.path(),
            FACADE,
            "",
            "pub use fsl_replay_base::Vocabulary as Canonical;",
        );
        member(
            dir.path(),
            "fsl-engine-statistical",
            "",
            "type Alias = fsl_replay::Canonical; fn read(_: Alias) {}",
        );
        assert!(check_replay_boundary(dir.path(), &allowed)
            .unwrap()
            .is_empty());
        member(
            dir.path(),
            "fsl-engine-statistical",
            "",
            "#[cfg(test)] fn test_only(_: fsl_replay::Missing) {}",
        );
        assert!(check_replay_boundary(dir.path(), &allowed)
            .unwrap()
            .is_empty());
    }

    #[test]
    #[trace("FR-059-AC-25", "FR-400-AC-79")]
    fn boundary_scope_retains_default_off_code_without_changing_existing_resolver_scope() {
        let dir = fixture();
        member(dir.path(), "fsl-engine-statistical", "", "#[cfg(feature = \"test-support\")] fn read(_: fsl_replay::Upper) {}\n#[cfg(test)] fn test_only(_: fsl_replay::Private) {}");
        let ordinary = Workspace::load(dir.path()).unwrap();
        assert_eq!(ordinary.references("fsl_engine_statistical").count(), 0);
        let boundary = Workspace::load_with_test_support(dir.path()).unwrap();
        let names: Vec<_> = boundary
            .references("fsl_engine_statistical")
            .map(|reference| reference.written.join("::"))
            .collect();
        assert!(
            names.iter().any(|name| name == "fsl_replay::Upper"),
            "{names:?}"
        );
        assert!(
            !names.iter().any(|name| name.contains("Private")),
            "{names:?}"
        );
    }

    #[test]
    #[trace("FR-059-AC-12", "FR-059-AC-15")]
    fn shared_layering_query_keeps_normal_dev_union_and_build_separate() {
        let text = "version = 1\nexternal = [\"base\", \"dev-only\", \"build-only\"]\ngoverned_prefixes = [\"fsl-\"]\n[[packages]]\nname = \"engine\"\nlayer = \"A\"\ncore = false\nnormal = [\"base\"]\ndev = [\"dev-only\"]\nbuild = [\"build-only\"]\n";
        let policy = crate::layering::Policy::parse(text).unwrap();
        for (target, expected) in [
            ("base", [true, true, false]),
            ("dev-only", [false, true, false]),
            ("build-only", [false, false, true]),
        ] {
            for (kind, expected) in [
                DependencyKind::Normal,
                DependencyKind::Dev,
                DependencyKind::Build,
            ]
            .into_iter()
            .zip(expected)
            {
                assert_eq!(
                    policy.permits_dependency("engine", target, kind).unwrap(),
                    expected,
                    "{target} {kind:?}"
                );
            }
        }
        assert!(policy
            .permits_dependency("unregistered", "base", DependencyKind::Normal)
            .is_err());
        let no_build = crate::layering::Policy::parse(
            &text.replace("build = [\"build-only\"]", "build = []\nno_build = true"),
        )
        .unwrap();
        assert!(!no_build
            .permits_dependency("engine", "base", DependencyKind::Build)
            .unwrap());
    }
}
