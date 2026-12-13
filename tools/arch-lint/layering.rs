// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-059-AC-12 to AC-15: declared workspace edges checked against one policy.

use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use ix_trace_rs::implements;
use serde::Deserialize;
use serde_json::Value;

use crate::error::{Code, Error, Result};

/// The repository's authoritative crate rules, read on each invocation.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Policy {
    version: u32,
    external: Vec<String>,
    governed_prefixes: Vec<String>,
    packages: Vec<PackageRule>,
    #[serde(default)]
    bottom_type_owners: Vec<BottomTypeOwnerRule>,
    #[serde(default)]
    outside_product_tooling: Vec<OutsideProductToolingRule>,
    #[serde(default)]
    module_rules: Vec<ModuleRule>,
}

/// A bottom-rank crate that owns shared checked-type definitions.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct BottomTypeOwnerRule {
    name: String,
    rank: String,
    criterion: String,
}

/// Normal dependencies used only by a repository tool outside product layering.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct OutsideProductToolingRule {
    package: String,
    ticket: String,
    normal: Vec<String>,
}

/// One module tree and its shrink-only upward/sideways reference counts.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModuleRule {
    /// Stable name shown in the report.
    pub name: String,
    /// Plan whose module ownership and ranks classify the source tree.
    pub plan: String,
    /// Maximum upward references observed at the baseline.
    pub upward: usize,
    /// Maximum sideways references observed at the baseline.
    pub sideways: usize,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PackageRule {
    name: String,
    layer: String,
    core: bool,
    normal: Vec<String>,
    dev: Vec<String>,
    build: Vec<String>,
    exact_normal: Option<Vec<String>>,
    #[serde(default)]
    no_build: bool,
}

/// The kind of a Cargo dependency, independent of feature/target activation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DependencyKind {
    /// An ordinary library or binary dependency.
    Normal,
    /// A development dependency, also admitted by normal permission.
    Dev,
    /// A build dependency, requiring its own permission.
    Build,
}

impl DependencyKind {
    /// The spelling used by layering diagnostics.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Normal => "normal",
            Self::Dev => "dev",
            Self::Build => "build",
        }
    }
}

fn invalid(message: impl Into<Box<str>>) -> Error {
    Error::new(Code::LayeringPolicy, message)
}

impl Policy {
    /// Parse and validate policy structure and target references.
    #[implements("FR-059-AC-13")]
    pub fn parse(text: &str) -> Result<Self> {
        let policy: Self = toml::from_str(text)
            .map_err(|error| invalid(format!("invalid layering policy: {error}")))?;
        if policy.version != 1 {
            return Err(invalid(format!(
                "unknown layering policy version {}",
                policy.version
            )));
        }
        let mut known = BTreeSet::new();
        for name in &policy.external {
            if name.is_empty() || !known.insert(name.as_str()) {
                return Err(invalid(format!(
                    "duplicate or empty external package {name}"
                )));
            }
        }
        for rule in &policy.packages {
            if rule.name.is_empty() || !known.insert(rule.name.as_str()) {
                return Err(invalid(format!(
                    "duplicate or empty package rule {}",
                    rule.name
                )));
            }
            if rule.layer.is_empty() {
                return Err(invalid(format!("missing layer for {}", rule.name)));
            }
        }
        let mut type_owners = BTreeSet::new();
        for owner in &policy.bottom_type_owners {
            if !known.contains(owner.name.as_str())
                || owner.rank != "bottom"
                || owner.criterion != "FR-400"
                || !type_owners.insert(owner.name.as_str())
            {
                return Err(invalid(format!(
                    "invalid or duplicate bottom type owner {}",
                    owner.name
                )));
            }
        }
        let mut tooling_packages = BTreeSet::new();
        for rule in &policy.outside_product_tooling {
            let package = policy
                .packages
                .iter()
                .find(|entry| entry.name == rule.package);
            if package.map_or(true, |entry| entry.layer != "repository-tool")
                || rule.ticket.is_empty()
                || !tooling_packages.insert(rule.package.as_str())
            {
                return Err(invalid(format!(
                    "invalid or duplicate outside-product tooling rule for {}",
                    rule.package
                )));
            }
            let mut seen = BTreeSet::new();
            for dependency in &rule.normal {
                if !known.contains(dependency.as_str()) || !seen.insert(dependency) {
                    return Err(invalid(format!(
                        "{} has unknown or duplicate outside-product tooling target {dependency}",
                        rule.package
                    )));
                }
            }
        }
        if policy.packages.is_empty() || policy.governed_prefixes.iter().any(String::is_empty) {
            return Err(invalid(
                "empty packages or governed prefix in layering policy",
            ));
        }
        let mut module_names = BTreeSet::new();
        for rule in &policy.module_rules {
            if rule.name.is_empty()
                || rule.plan.is_empty()
                || !module_names.insert(rule.name.as_str())
            {
                return Err(invalid(format!(
                    "duplicate or empty module-direction rule {}",
                    rule.name
                )));
            }
        }
        for rule in &policy.packages {
            for (kind, edges) in [
                ("normal", &rule.normal),
                ("dev", &rule.dev),
                ("build", &rule.build),
            ] {
                let mut seen = BTreeSet::new();
                for edge in edges {
                    if edge.is_empty() {
                        return Err(invalid(format!(
                            "{} has empty {kind} policy target",
                            rule.name
                        )));
                    }
                    if !known.contains(edge.as_str())
                        && policy
                            .governed_prefixes
                            .iter()
                            .any(|prefix| edge.starts_with(prefix))
                    {
                        return Err(invalid(format!(
                            "{} has unknown {kind} policy target {edge}",
                            rule.name
                        )));
                    }
                    if !seen.insert(edge) {
                        return Err(invalid(format!(
                            "{} has duplicate {kind} policy edge {edge}",
                            rule.name
                        )));
                    }
                }
            }
            if let Some(exact) = &rule.exact_normal {
                let unique: BTreeSet<_> = exact.iter().collect();
                if unique.len() != exact.len() || exact.iter().any(String::is_empty) {
                    return Err(invalid(format!(
                        "{} has duplicate or empty exact-normal entries",
                        rule.name
                    )));
                }
                for dependency in exact {
                    if policy.governed(dependency, &known)
                        && !rule.normal.contains(dependency)
                        && !policy.is_bottom_type_owner(dependency)
                    {
                        return Err(invalid(format!(
                            "{} exact-normal target {dependency} is not allowed",
                            rule.name
                        )));
                    }
                }
            }
            if rule.no_build && !rule.build.is_empty() {
                return Err(invalid(format!(
                    "{} forbids build dependencies but allows build edges",
                    rule.name
                )));
            }
        }
        Ok(policy)
    }

    /// Read the authoritative policy beneath a repository root.
    #[implements("FR-059-AC-13")]
    pub fn load(root: &Path) -> Result<Self> {
        let path = root.join("spec/architecture/layering.toml");
        let text = fs::read_to_string(&path).map_err(|error| Error::io(&path, error))?;
        Self::parse(&text)
    }

    /// The layer the policy gives `package`, if it has a row.
    pub fn layer(&self, package: &str) -> Option<&str> {
        self.packages
            .iter()
            .find(|rule| rule.name == package)
            .map(|rule| rule.layer.as_str())
    }

    /// Qualified-core package names, shared by direction and ambient checks.
    #[implements("FR-059-AC-12")]
    pub fn core_crates(&self) -> impl Iterator<Item = &str> {
        self.packages
            .iter()
            .filter(|rule| rule.core)
            .map(|rule| rule.name.as_str())
    }

    /// Module-level direction rules checked by the layering command.
    #[implements("FR-059-AC-20")]
    pub fn module_rules(&self) -> &[ModuleRule] {
        &self.module_rules
    }

    fn governed(&self, name: &str, known: &BTreeSet<&str>) -> bool {
        known.contains(name)
            || self
                .governed_prefixes
                .iter()
                .any(|prefix| name.starts_with(prefix))
    }

    #[implements("FR-059-AC-12", "FR-059-AC-14", "FR-059-AC-15")]
    fn is_bottom_type_owner(&self, name: &str) -> bool {
        self.bottom_type_owners
            .iter()
            .any(|owner| owner.name == name)
    }

    #[implements("FR-059-AC-12", "FR-059-AC-14", "FR-059-AC-15")]
    fn outside_product_tooling_allows(&self, package: &str, dependency: &str) -> bool {
        self.outside_product_tooling.iter().any(|rule| {
            rule.package == package && rule.normal.iter().any(|name| name == dependency)
        })
    }

    /// Whether the existing policy permits this actual target and kind.
    /// Normal permission also permits dev; build never inherits either.
    /// An unknown source package is a policy error, not an empty allow-list.
    #[implements("FR-059-AC-12", "FR-059-AC-15")]
    pub fn permits_dependency(
        &self,
        package: &str,
        target: &str,
        kind: DependencyKind,
    ) -> Result<bool> {
        let rule = self
            .packages
            .iter()
            .find(|rule| rule.name == package)
            .ok_or_else(|| {
                invalid(format!(
                    "{package}: workspace package has no layering policy"
                ))
            })?;
        Ok(match kind {
            DependencyKind::Normal => {
                rule.normal.iter().any(|name| name == target)
                    || self.is_bottom_type_owner(target)
                    || self.outside_product_tooling_allows(package, target)
            }
            DependencyKind::Dev => {
                rule.normal
                    .iter()
                    .chain(&rule.dev)
                    .any(|name| name == target)
                    || self.is_bottom_type_owner(target)
            }
            DependencyKind::Build => !rule.no_build && rule.build.iter().any(|name| name == target),
        })
    }

    #[implements("FR-059-AC-12", "FR-059-AC-13", "FR-059-AC-14", "FR-059-AC-15")]
    fn check(&self, metadata: &Value) -> Result<Vec<String>> {
        let malformed = || Error::new(Code::InvalidMetadata, "unexpected cargo metadata shape");
        let packages = metadata["packages"].as_array().ok_or_else(malformed)?;
        let members = metadata["workspace_members"]
            .as_array()
            .ok_or_else(malformed)?;
        let members: BTreeSet<_> = members
            .iter()
            .map(|id| id.as_str().ok_or_else(malformed))
            .collect::<Result<_>>()?;
        let mut present = BTreeSet::new();
        let known: BTreeSet<_> = self
            .external
            .iter()
            .map(String::as_str)
            .chain(self.packages.iter().map(|rule| rule.name.as_str()))
            .collect();
        let mut findings = BTreeSet::new();
        for package in packages {
            let id = package["id"].as_str().ok_or_else(malformed)?;
            if !members.contains(id) {
                continue;
            }
            let name = package["name"].as_str().ok_or_else(malformed)?;
            present.insert(name);
            let Some(rule) = self.packages.iter().find(|rule| rule.name == name) else {
                findings.insert(format!("{name}: workspace package has no layering policy"));
                continue;
            };
            let dependencies = package["dependencies"].as_array().ok_or_else(malformed)?;
            let declared: BTreeSet<_> = dependencies
                .iter()
                .map(|dependency| dependency["name"].as_str().ok_or_else(malformed))
                .collect::<Result<_>>()?;
            for (kind, targets) in [
                ("normal", &rule.normal),
                ("dev", &rule.dev),
                ("build", &rule.build),
            ] {
                for target in targets {
                    if !known.contains(target.as_str()) && !declared.contains(target.as_str()) {
                        return Err(invalid(format!(
                            "{} has unknown {kind} policy target {target}",
                            rule.name
                        )));
                    }
                }
            }
            let mut normal = BTreeSet::new();
            for dependency in dependencies {
                let target = dependency["name"].as_str().ok_or_else(malformed)?;
                let kind = match dependency.get("kind") {
                    Some(Value::Null) => DependencyKind::Normal,
                    Some(Value::String(kind)) if kind == "dev" => DependencyKind::Dev,
                    Some(Value::String(kind)) if kind == "build" => DependencyKind::Build,
                    _ => return Err(malformed()),
                };
                if kind == DependencyKind::Normal {
                    normal.insert(target);
                }
                let permitted = self.permits_dependency(name, target, kind)?;
                if (self.governed(target, &known) && !permitted)
                    || (kind == DependencyKind::Build && rule.no_build)
                {
                    findings.insert(format!(
                        "{name} -> {target}: forbidden {} dependency (layer {})",
                        kind.as_str(),
                        rule.layer
                    ));
                }
            }
            if let Some(exact) = &rule.exact_normal {
                let expected: BTreeSet<_> = exact.iter().map(String::as_str).collect();
                for extra in normal.difference(&expected) {
                    if self.is_bottom_type_owner(extra) {
                        continue;
                    }
                    findings.insert(format!(
                        "{name} -> {extra}: normal dependency outside exact policy"
                    ));
                }
                for missing in expected.difference(&normal) {
                    findings.insert(format!(
                        "{name} -> {missing}: required exact normal dependency missing"
                    ));
                }
            }
        }
        for member in &members {
            if !packages
                .iter()
                .any(|package| package["id"].as_str() == Some(member))
            {
                return Err(malformed());
            }
        }
        for rule in &self.packages {
            if !present.contains(rule.name.as_str()) {
                findings.insert(format!(
                    "{}: policy package is not a workspace member",
                    rule.name
                ));
            }
        }
        Ok(findings.into_iter().collect())
    }
}

/// Inspect declarations without resolving a platform or feature selection.
#[implements("FR-059-AC-12")]
pub fn run(root: &Path) -> Result<(String, bool)> {
    let policy = Policy::load(root)?;
    let manifest = root.join("Cargo.toml");
    let output = Command::new("cargo")
        .args([
            "metadata",
            "--format-version=1",
            "--no-deps",
            "--offline",
            "--locked",
        ])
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
    let metadata: Value = serde_json::from_slice(&output.stdout)
        .map_err(|error| Error::new(Code::InvalidMetadata, error.to_string()))?;
    let findings = policy.check(&metadata)?;
    let passed = findings.is_empty();
    let mut report = format!(
        "FR-059 repository layering: {} workspace package rules\n",
        policy.packages.len()
    );
    for finding in findings {
        report.push_str(&format!("FAIL {finding}\n"));
    }
    report.push_str(if passed { "PASS\n" } else { "FAIL\n" });
    Ok((report, passed))
}

/// The layers of the layering policy whose packages ship.
pub const PRODUCTION_LAYERS: [&str; 22] = [
    "root",
    "F",
    "I3",
    "1",
    "2",
    "3",
    "3-adapter",
    "4",
    "4-base",
    "4-read",
    "4-write",
    "5",
    "5-kernel",
    "6",
    "A",
    "command",
    "command-producer",
    "H",
    "P",
    "R",
    "X",
    "product-support",
];

/// The layers whose packages are tools or test support.
pub const OTHER_LAYERS: [&str; 3] = ["repository-tool", "acceptance-support", "test-support"];

/// A workspace package and the roots of its library and binary targets.
#[derive(Clone, Debug)]
pub struct WorkspacePackage {
    /// The package name the layering policy knows.
    pub name: String,
    /// The root source file of each library and binary target.
    pub roots: Vec<PathBuf>,
}

/// The workspace members of the manifest at `root`, with the roots of their library
/// and binary targets.
///
/// # Errors
///
/// A failing `cargo metadata` or one of an unexpected shape.
pub fn workspace_members(root: &Path) -> Result<Vec<WorkspacePackage>> {
    let manifest = root.join("Cargo.toml");
    let output = Command::new("cargo")
        .args([
            "metadata",
            "--format-version=1",
            "--no-deps",
            "--offline",
            "--locked",
        ])
        .arg("--manifest-path")
        .arg(&manifest)
        .output()
        .map_err(|error| Error::io(&manifest, error))?;
    if !output.status.success() {
        return Err(Error::new(
            Code::CargoMetadata,
            String::from_utf8_lossy(&output.stderr).into_owned(),
        ));
    }
    let metadata: serde_json::Value = serde_json::from_slice(&output.stdout)
        .map_err(|error| Error::new(Code::InvalidMetadata, error.to_string()))?;
    let malformed = || Error::new(Code::InvalidMetadata, "unexpected cargo metadata shape");
    let mut members = Vec::new();
    for package in metadata["packages"].as_array().ok_or_else(malformed)? {
        let name = package["name"].as_str().ok_or_else(malformed)?;
        let mut roots = Vec::new();
        for target in package["targets"].as_array().ok_or_else(malformed)? {
            let ships = target["kind"]
                .as_array()
                .ok_or_else(malformed)?
                .iter()
                .any(|kind| {
                    !matches!(
                        kind.as_str(),
                        Some("test" | "bench" | "example" | "custom-build")
                    )
                });
            if ships {
                roots.push(PathBuf::from(
                    target["src_path"].as_str().ok_or_else(malformed)?,
                ));
            }
        }
        members.push(WorkspacePackage {
            name: name.to_owned(),
            roots,
        });
    }
    Ok(members)
}

impl Policy {
    /// Whether `package` is production code: `Ok(false)` for a tool or test
    /// support layer.
    ///
    /// # Errors
    ///
    /// A package without a policy row or with a layer no check knows, as
    /// `code`.
    pub fn production(&self, package: &str, code: Code) -> Result<bool> {
        let layer = self.layer(package).ok_or_else(|| {
            Error::new(
                code,
                format!("{package}: workspace package has no layering policy"),
            )
        })?;
        if OTHER_LAYERS.contains(&layer) {
            return Ok(false);
        }
        if !PRODUCTION_LAYERS.contains(&layer) {
            return Err(Error::new(
                code,
                format!("{package}: unknown layer {layer}"),
            ));
        }
        Ok(true)
    }
}

/// The failure of a scan, as `code`, for a module tree that could not be read.
pub fn source_tree_error(code: Code, error: crate::walk::SourceTreeError) -> Error {
    use crate::walk::SourceTreeError as E;
    match error {
        E::Io(path, error) => Error::io(&path, error),
        E::Parse(path, error) => Error::source_parse(&path, error),
        E::Unresolved {
            module,
            declared_in,
            expected,
        } => Error::new(
            code,
            format!(
                "unresolved module `{module}` declared in {declared_in}: no file {}",
                expected.display()
            ),
        ),
    }
}
