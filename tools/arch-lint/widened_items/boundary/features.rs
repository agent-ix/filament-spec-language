// SPDX-License-Identifier: AGPL-3.0-or-later
//! Production activation paths to the private probability scenario feature.
//!
//! This is a workspace-declaration check, not Cargo resolution. All declared
//! target tables participate; external packages' feature bodies are opaque.
//! Host/build unification follows the workspace's selected Cargo resolver.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use ix_trace_rs::implements;

use super::DependencyEdge;
use crate::layering::DependencyKind;
use crate::widened_items::Package;

const ENGINE: &str = "fsl-engine-probabilistic";
const SUPPORT: &str = "test-support";

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Context {
    Target,
    Host,
}

type DependencyKey = (String, Context, usize);

enum Activation {
    Package(String, Context, String),
    Feature(String, Context, String, String),
    Dependency(String, Context, usize, String),
}

struct ProductionFeatures<'p> {
    packages: &'p BTreeMap<String, Package>,
    separate_build_features: bool,
    queue: VecDeque<Activation>,
    active_packages: BTreeSet<(String, Context)>,
    active_features: BTreeSet<(String, Context, String)>,
    active_dependencies: BTreeSet<DependencyKey>,
    weak: BTreeMap<DependencyKey, BTreeMap<String, String>>,
}

/// Only the probability engine's support feature is governed here. Other
/// packages' support features are ordinary intermediate nodes, not new rules.
#[implements("FR-059-AC-25")]
pub(super) fn problems(
    packages: &BTreeMap<String, Package>,
    separate_build_features: bool,
) -> Result<Vec<String>, String> {
    let mut problems = Vec::new();
    for (name, package) in packages {
        let mut graph = ProductionFeatures {
            packages,
            separate_build_features,
            queue: VecDeque::new(),
            active_packages: BTreeSet::new(),
            active_features: BTreeSet::new(),
            active_dependencies: BTreeSet::new(),
            weak: BTreeMap::new(),
        };
        graph.queue.push_back(Activation::Package(
            name.clone(),
            Context::Target,
            name.clone(),
        ));
        // Ordinary features may be selected together. Seeding their union is
        // necessary for weak forwarding plus a separately enabled dependency.
        for feature in production_features(package) {
            graph.queue.push_back(Activation::Feature(
                name.clone(),
                Context::Target,
                feature.clone(),
                format!("{} [features].{feature}", package.manifest),
            ));
        }
        if let Some(path) = graph.run()? {
            problems.push(format!(
                "{name}: declared production feature path enables {ENGINE}/{SUPPORT}: {path}; target conditions are not evaluated and external feature bodies are outside this workspace check"
            ));
        }
    }
    Ok(problems)
}

#[implements("FR-059-AC-25")]
fn implicit_dependency(package: &Package, alias: &str) -> bool {
    package
        .dependencies
        .iter()
        .any(|edge| edge.kind != DependencyKind::Dev && edge.optional && edge.alias == alias)
        && !package
            .features
            .values()
            .flatten()
            .any(|value| value.strip_prefix("dep:") == Some(alias))
}

#[implements("FR-059-AC-25")]
fn production_features(package: &Package) -> BTreeSet<String> {
    let mut features: BTreeSet<_> = package.features.keys().cloned().collect();
    features.insert("default".to_owned());
    features.extend(
        package
            .dependencies
            .iter()
            .filter(|edge| implicit_dependency(package, &edge.alias))
            .map(|edge| edge.alias.clone()),
    );
    features.remove(SUPPORT);
    features
}

impl ProductionFeatures<'_> {
    #[implements("FR-059-AC-25")]
    fn run(&mut self) -> Result<Option<String>, String> {
        while let Some(activation) = self.queue.pop_front() {
            match activation {
                Activation::Package(package, context, path) => {
                    self.activate_package(&package, context, &path)?
                }
                Activation::Dependency(package, context, index, path) => {
                    self.activate_dependency(&package, context, index, &path)?
                }
                Activation::Feature(package, context, feature, path) => {
                    if self.activate_feature(&package, context, &feature, &path)? {
                        return Ok(Some(path));
                    }
                }
            }
        }
        Ok(None)
    }

    fn package(&self, package: &str) -> Result<&Package, String> {
        self.packages
            .get(package)
            .ok_or_else(|| format!("feature reachability: workspace package {package} is missing"))
    }

    fn edge(&self, package: &str, index: usize) -> Result<&DependencyEdge, String> {
        self.package(package)?
            .dependencies
            .get(index)
            .ok_or_else(|| {
                format!("feature reachability: dependency {index} of {package} is missing")
            })
    }

    #[implements("FR-059-AC-25")]
    fn activate_package(&mut self, name: &str, context: Context, path: &str) -> Result<(), String> {
        if !self.active_packages.insert((name.to_owned(), context)) {
            return Ok(());
        }
        let edges: Vec<_> = self
            .package(name)?
            .dependencies
            .iter()
            .enumerate()
            .filter(|(_, edge)| edge.kind != DependencyKind::Dev && !edge.optional)
            .map(|(index, _)| index)
            .collect();
        for index in edges {
            self.queue.push_back(Activation::Dependency(
                name.to_owned(),
                context,
                index,
                path.to_owned(),
            ));
        }
        Ok(())
    }

    #[implements("FR-059-AC-25")]
    fn activate_dependency(
        &mut self,
        name: &str,
        context: Context,
        index: usize,
        path: &str,
    ) -> Result<(), String> {
        let key = (name.to_owned(), context, index);
        if !self.active_dependencies.insert(key.clone()) {
            return Ok(());
        }
        let edge = self.edge(name, index)?.clone();
        if !self.packages.contains_key(&edge.target) {
            // The guard makes no feature-resolution claim beyond workspace
            // manifests. A direct edge to ENGINE always has a registered body.
            return Ok(());
        }
        let target_context = dependency_context(context, edge.kind, self.separate_build_features);
        let via = format!(
            "{path} -> {} ({} {}={})",
            edge.location,
            edge.kind.as_str(),
            edge.alias,
            edge.target
        );
        self.queue.push_back(Activation::Package(
            edge.target.clone(),
            target_context,
            via.clone(),
        ));
        if edge.default_features {
            self.queue.push_back(Activation::Feature(
                edge.target.clone(),
                target_context,
                "default".to_owned(),
                format!("{via} -> {}/default", edge.target),
            ));
        }
        for feature in &edge.features {
            self.queue.push_back(Activation::Feature(
                edge.target.clone(),
                target_context,
                feature.clone(),
                format!("{via} -> {}/{feature}", edge.target),
            ));
        }
        for (feature, path) in self.weak.remove(&key).unwrap_or_default() {
            self.queue.push_back(Activation::Feature(
                edge.target.clone(),
                target_context,
                feature,
                path,
            ));
        }
        Ok(())
    }

    #[implements("FR-059-AC-25")]
    fn activate_feature(
        &mut self,
        name: &str,
        context: Context,
        feature: &str,
        path: &str,
    ) -> Result<bool, String> {
        if !self
            .active_features
            .insert((name.to_owned(), context, feature.to_owned()))
        {
            return Ok(false);
        }
        let package = self.package(name)?;
        let values = if let Some(values) = package.features.get(feature) {
            values.clone()
        } else if implicit_dependency(package, feature) {
            vec![format!("dep:{feature}")]
        } else if feature == "default" {
            Vec::new()
        } else {
            return Err(format!(
                "{}: cannot resolve workspace feature {name}/{feature} reached by {path}",
                package.manifest
            ));
        };
        if name == ENGINE && feature == SUPPORT {
            return Ok(true);
        }
        for value in values {
            let via = format!("{path} -> {name}/{feature}={value}");
            if let Some(alias) = value.strip_prefix("dep:") {
                self.activate_alias(name, context, alias, None, &via)?;
            } else if let Some((alias, forwarded)) = value.split_once('/') {
                if alias.is_empty() || forwarded.is_empty() || forwarded.contains('/') {
                    return Err(format!(
                        "{name}/{feature}: invalid dependency feature {value}"
                    ));
                }
                let (alias, weak) = alias
                    .strip_suffix('?')
                    .map_or((alias, false), |alias| (alias, true));
                self.activate_alias(name, context, alias, Some((forwarded, weak)), &via)?;
            } else {
                self.queue
                    .push_back(Activation::Feature(name.to_owned(), context, value, via));
            }
        }
        Ok(false)
    }

    #[implements("FR-059-AC-25")]
    fn activate_alias(
        &mut self,
        name: &str,
        context: Context,
        alias: &str,
        forwarded: Option<(&str, bool)>,
        path: &str,
    ) -> Result<(), String> {
        let edges: Vec<_> = self
            .package(name)?
            .dependencies
            .iter()
            .enumerate()
            .filter(|(_, edge)| edge.alias == alias)
            .map(|(index, edge)| (index, edge.clone()))
            .collect();
        if edges.is_empty() {
            return Err(format!(
                "{name}: cannot resolve dependency alias {alias} reached by {path}"
            ));
        }
        for (index, edge) in edges
            .into_iter()
            .filter(|(_, edge)| edge.kind != DependencyKind::Dev)
        {
            let key = (name.to_owned(), context, index);
            let weak = forwarded.is_some_and(|(_, weak)| weak);
            if !weak {
                self.queue.push_back(Activation::Dependency(
                    name.to_owned(),
                    context,
                    index,
                    path.to_owned(),
                ));
            }
            let Some((feature, _)) = forwarded else {
                continue;
            };
            let via = format!("{path} -> {} -> {}/{feature}", edge.location, edge.target);
            if weak && !self.active_dependencies.contains(&key) {
                self.weak
                    .entry(key)
                    .or_default()
                    .entry(feature.to_owned())
                    .or_insert(via);
            } else if self.packages.contains_key(&edge.target) {
                self.queue.push_back(Activation::Feature(
                    edge.target,
                    dependency_context(context, edge.kind, self.separate_build_features),
                    feature.to_owned(),
                    via,
                ));
            }
        }
        Ok(())
    }
}

#[implements("FR-059-AC-25")]
fn dependency_context(
    context: Context,
    kind: DependencyKind,
    separate_build_features: bool,
) -> Context {
    match kind {
        DependencyKind::Build if separate_build_features => Context::Host,
        DependencyKind::Build => context,
        DependencyKind::Normal | DependencyKind::Dev => context,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::widened_items::tests::write;
    use ix_trace_rs::trace;
    use std::path::Path;

    fn package(root: &Path, name: &str, declarations: &str) {
        write(
            root,
            &format!("{name}/Cargo.toml"),
            &format!("[package]\nname = {name:?}\nedition = \"2021\"\n{declarations}\n"),
        );
    }

    fn fixture() -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        write(
            dir.path(),
            "Cargo.toml",
            &format!(
                "[workspace]\nresolver = \"2\"\nmembers = [{ENGINE:?}, \"consumer\", \"bridge\"]\n"
            ),
        );
        package(
            dir.path(),
            ENGINE,
            "[features]\ndefault = []\ntest-support = []",
        );
        package(dir.path(), "consumer", "");
        package(dir.path(), "bridge", "");
        dir
    }

    fn findings(root: &Path) -> Result<Vec<String>, String> {
        let parsed = crate::widened_items::packages(root)?;
        problems(&parsed.members, parsed.separate_build_features)
    }

    fn consumer_problem(root: &Path) -> String {
        findings(root)
            .unwrap()
            .into_iter()
            .find(|problem| problem.starts_with("consumer:"))
            .expect("the consumer production feature path must fail")
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn production_dependency_features_and_engine_defaults_cannot_activate_scenarios() {
        for table in [
            "dependencies",
            "build-dependencies",
            "target.'cfg(target_os = \"none\")'.dependencies",
        ] {
            let dir = fixture();
            package(dir.path(), "consumer", &format!("[{table}]\nrenamed = {{ package = {ENGINE:?}, path = {ENGINE:?}, features = [\"test-support\"] }}"));
            let problem = consumer_problem(dir.path());
            assert!(
                problem.contains(&format!("{ENGINE}/test-support")),
                "{problem}"
            );
            assert!(problem.contains(".renamed"), "{problem}");
            assert!(
                problem.contains(if table == "build-dependencies" {
                    "build renamed="
                } else {
                    "normal renamed="
                }),
                "{problem}"
            );
        }
        let dir = fixture();
        package(
            dir.path(),
            ENGINE,
            "[features]\ndefault = [\"enabled\"]\nenabled = [\"test-support\"]\ntest-support = []",
        );
        let found = findings(dir.path()).unwrap();
        assert!(
            found
                .iter()
                .any(|problem| problem.starts_with(&format!("{ENGINE}:"))
                    && problem.contains("test-support")),
            "{found:?}"
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn legacy_build_tables_and_inherited_additive_features_activate_scenarios() {
        for table in [
            "build_dependencies",
            "target.'cfg(unix)'.build_dependencies",
        ] {
            let dir = fixture();
            package(dir.path(), "consumer", &format!("[{table}]\nrenamed = {{ package = {ENGINE:?}, default_features = false, features = [\"test-support\"] }}"));
            let problem = consumer_problem(dir.path());
            assert!(problem.contains("build renamed="), "{problem}");
            assert!(problem.contains("test-support"), "{problem}");
            for (shared, local) in [("[\"ordinary\"]", "[]"), ("[]", "[\"ordinary\"]")] {
                let workspace = std::fs::read_to_string(dir.path().join("Cargo.toml")).unwrap();
                // Replace the fixture workspace each time; inheritance must use the same parser.
                let workspace = workspace
                    .split("\n[workspace.dependencies]")
                    .next()
                    .unwrap();
                write(dir.path(), "Cargo.toml", &format!("{workspace}\n[workspace.dependencies]\nrenamed = {{ package = \"bridge\", default_features = false, features = {shared} }}\n"));
                package(dir.path(), "consumer", &format!("[{table}]\nrenamed = {{ workspace = true, features = {local}, default_features = false }}"));
                package(dir.path(), "bridge", &format!("[dependencies]\nengine = {{ package = {ENGINE:?}, default_features = false }}\n[features]\nordinary = [\"engine/test-support\"]"));
                let problem = consumer_problem(dir.path());
                assert!(problem.contains("bridge/ordinary"), "{problem}");
            }
        }
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn legacy_default_fields_preserve_workspace_defaults_and_dev_only_controls() {
        for table in ["dependencies", "target.'cfg(unix)'.build_dependencies"] {
            for (shared_default, local_default, activated) in [
                (false, false, false),
                (false, true, true),
                (true, false, true),
            ] {
                let dir = fixture();
                let workspace = std::fs::read_to_string(dir.path().join("Cargo.toml")).unwrap();
                write(dir.path(), "Cargo.toml", &format!("{workspace}\n[workspace.dependencies]\nrenamed = {{ package = \"bridge\", default_features = {shared_default} }}\n"));
                package(dir.path(), "consumer", &format!("[{table}]\nrenamed = {{ workspace = true, default_features = {local_default} }}"));
                package(dir.path(), "bridge", &format!("[dependencies]\nengine = {{ package = {ENGINE:?}, default_features = false }}\n[features]\ndefault = [\"engine/test-support\"]"));
                let found = findings(dir.path()).unwrap();
                assert_eq!(
                    found.iter().any(|problem| problem.starts_with("consumer:")),
                    activated,
                    "{found:?}"
                );
            }
        }
        for table in ["dev_dependencies", "target.'cfg(unix)'.dev_dependencies"] {
            let dir = fixture();
            package(dir.path(), "consumer", &format!("[{table}]\nengine = {{ package = {ENGINE:?}, default_features = false, features = [\"test-support\"] }}"));
            assert!(findings(dir.path()).unwrap().is_empty());
        }
        let dir = fixture();
        package(dir.path(), "consumer", &format!("[dependencies]\nengine = {{ package = {ENGINE:?}, default_features = false }}\n[features]\ndefault = []\ntest-support = [\"engine/test-support\"]"));
        assert!(findings(dir.path()).unwrap().is_empty());
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn default_forwarding_and_transitive_ordinary_forwarding_name_the_actual_route() {
        let dir = fixture();
        package(dir.path(), "consumer", &format!("[dependencies]\nalias = {{ package = {ENGINE:?}, path = {ENGINE:?}, default-features = false }}\n[features]\ndefault = [\"alias/test-support\"]"));
        let problem = consumer_problem(dir.path());
        assert!(
            problem.contains("consumer/Cargo.toml [features].default"),
            "{problem}"
        );
        assert!(problem.contains("alias/test-support"), "{problem}");

        package(dir.path(), "consumer", "[dependencies]\nrenamed_bridge = { package = \"bridge\", path = \"bridge\", default-features = false, features = [\"ordinary\"] }");
        package(dir.path(), "bridge", &format!("[dependencies]\ninner = {{ package = {ENGINE:?}, path = {ENGINE:?}, default-features = false }}\n[features]\nordinary = [\"next\"]\nnext = [\"inner/test-support\"]"));
        let problem = consumer_problem(dir.path());
        assert!(problem.contains(".renamed_bridge"), "{problem}");
        assert!(problem.contains("bridge/ordinary=next"), "{problem}");
        assert!(
            problem.contains(&format!("inner={ENGINE}"))
                || problem.contains(&format!("-> {ENGINE}/test-support")),
            "{problem}"
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn inherited_aliases_merge_requested_features_and_preserve_workspace_defaults() {
        for (shared_features, local_features) in
            [("[\"ordinary\"]", "[]"), ("[]", "[\"ordinary\"]")]
        {
            let dir = fixture();
            let workspace = std::fs::read_to_string(dir.path().join("Cargo.toml")).unwrap();
            write(dir.path(), "Cargo.toml", &format!("{workspace}\n[workspace.dependencies]\nshared = {{ package = \"bridge\", path = \"bridge\", default-features = false, features = {shared_features} }}\n"));
            package(
                dir.path(),
                "consumer",
                &format!(
                    "[dependencies]\nshared = {{ workspace = true, features = {local_features} }}"
                ),
            );
            package(dir.path(), "bridge", &format!("[dependencies]\nengine = {{ package = {ENGINE:?}, path = {ENGINE:?}, default-features = false }}\n[features]\nordinary = [\"engine/test-support\"]"));
            let problem = consumer_problem(dir.path());
            assert!(problem.contains(".shared"), "{problem}");
            assert!(problem.contains("bridge/ordinary"), "{problem}");
        }
        let dir = fixture();
        let workspace = std::fs::read_to_string(dir.path().join("Cargo.toml")).unwrap();
        write(dir.path(), "Cargo.toml", &format!("{workspace}\n[workspace.dependencies]\nshared = {{ package = \"bridge\", path = \"bridge\" }}\n"));
        package(
            dir.path(),
            "consumer",
            "[dependencies]\nshared = { workspace = true, default-features = false }",
        );
        package(dir.path(), "bridge", &format!("[dependencies]\nengine = {{ package = {ENGINE:?}, path = {ENGINE:?}, default-features = false }}\n[features]\ndefault = [\"engine/test-support\"]"));
        assert!(consumer_problem(dir.path()).contains("bridge/default"));
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn optional_activation_and_weak_forwarding_use_the_actual_dependency_state() {
        let dir = fixture();
        let dependency = format!("[dependencies]\nengine = {{ package = {ENGINE:?}, path = {ENGINE:?}, optional = true, default-features = false }}\n");
        package(dir.path(), "consumer", &format!("{dependency}[features]\ndefault = [\"engine?/test-support\"]\ntest-support = [\"dep:engine\"]"));
        assert!(
            findings(dir.path()).unwrap().is_empty(),
            "a dormant weak dependency must not be enabled by forwarding"
        );

        package(dir.path(), "consumer", &format!("{dependency}[features]\nweak = [\"engine?/test-support\"]\nactivate = [\"dep:engine\"]"));
        let problem = consumer_problem(dir.path());
        assert!(problem.contains("engine?/test-support"), "{problem}");

        package(dir.path(), "consumer", &format!("{dependency}[features]\nordinary = [\"engine/test-support\"]\ntest-support = [\"dep:engine\"]"));
        assert!(consumer_problem(dir.path()).contains("engine/test-support"));

        package(dir.path(), "consumer", &format!("[dependencies]\nengine = {{ package = {ENGINE:?}, path = {ENGINE:?}, optional = true, default-features = false, features = [\"test-support\"] }}"));
        assert!(
            consumer_problem(dir.path()).contains("[features].engine"),
            "the implicit optional dependency feature is an ordinary production feature"
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn dev_activation_and_explicit_support_forwarding_keep_the_entry_default_off() {
        let dir = fixture();
        package(dir.path(), "consumer", &format!("[dev-dependencies]\nengine = {{ package = {ENGINE:?}, path = {ENGINE:?}, features = [\"test-support\"] }}"));
        assert!(findings(dir.path()).unwrap().is_empty());
        package(dir.path(), "consumer", &format!("[dependencies]\nengine = {{ package = {ENGINE:?}, path = {ENGINE:?}, default-features = false }}\n[features]\ndefault = []\ntest-support = [\"engine/test-support\"]"));
        assert!(findings(dir.path()).unwrap().is_empty());
        package(dir.path(), "consumer", &format!("[dependencies]\nengine = {{ package = {ENGINE:?}, path = {ENGINE:?}, optional = true, default-features = false, features = [\"test-support\"] }}\n[features]\ntest-support = [\"dep:engine\"]"));
        assert!(findings(dir.path()).unwrap().is_empty());
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn build_and_normal_feature_unification_follow_the_selected_resolver() {
        let dir = fixture();
        package(dir.path(), "consumer", "[dependencies]\nbridge = { path = \"bridge\", default-features = false, features = [\"weak\"] }\n[build-dependencies]\nbridge = { path = \"bridge\", default-features = false, features = [\"enable\"] }");
        package(dir.path(), "bridge", &format!("[dependencies]\nengine = {{ package = {ENGINE:?}, path = {ENGINE:?}, optional = true, default-features = false }}\n[features]\nweak = [\"engine?/test-support\"]\nenable = [\"dep:engine\"]"));
        let found = findings(dir.path()).unwrap();
        assert!(
            !found.iter().any(|problem| problem.starts_with("consumer:")),
            "host activation must not satisfy a target weak edge: {found:?}"
        );
        assert!(
            found.iter().any(|problem| problem.starts_with("bridge:")),
            "ordinary bridge features can be selected together: {found:?}"
        );
        let workspace = std::fs::read_to_string(dir.path().join("Cargo.toml")).unwrap();
        write(
            dir.path(),
            "Cargo.toml",
            &workspace.replace("resolver = \"2\"", "resolver = \"1\""),
        );
        assert!(
            consumer_problem(dir.path()).contains("engine?/test-support"),
            "resolver 1 unifies normal and build feature activation"
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn unresolved_workspace_feature_paths_diagnose_instead_of_reporting_clean() {
        let dir = fixture();
        package(
            dir.path(),
            "consumer",
            "[dependencies]\nbridge = { path = \"bridge\", features = [\"missing\"] }",
        );
        let error = findings(dir.path()).unwrap_err();
        assert!(
            error.contains("cannot resolve workspace feature bridge/missing"),
            "{error}"
        );
        assert!(
            error.contains("consumer/Cargo.toml [dependencies].bridge"),
            "{error}"
        );
        package(
            dir.path(),
            "consumer",
            "[features]\nordinary = [\"missing?/test-support\"]",
        );
        let error = findings(dir.path()).unwrap_err();
        assert!(
            error.contains("cannot resolve dependency alias missing"),
            "{error}"
        );
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn resolver_inference_uses_the_root_edition_and_diagnoses_unknown_configuration() {
        for (text, separate) in [
            ("[workspace]\nmembers = []", false),
            ("[workspace]\nresolver = \"3\"", true),
            ("[package]\nedition = \"2021\"", true),
            ("[package]\nedition = \"2018\"", false),
            ("[workspace.package]\nedition = \"2024\"\n[package]\nedition = { workspace = true }", true),
        ] {
            let manifest = text.parse().unwrap();
            assert_eq!(super::super::separate_build_features(&manifest).unwrap(), separate, "{text}");
        }
        for text in [
            "[workspace]\nresolver = \"99\"",
            "[package]\nedition = { workspace = true }",
            "[package]\nedition = 2021",
        ] {
            let manifest = text.parse().unwrap();
            let error = super::super::separate_build_features(&manifest).unwrap_err();
            assert!(error.starts_with("Cargo.toml:"), "{error}");
        }
    }
}
