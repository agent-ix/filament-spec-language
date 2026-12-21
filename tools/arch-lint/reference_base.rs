// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-18: the definitional reference cannot name producer model
//! stepping or a producer reward evaluator.

use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
};

use arch_lint::walk::{self, Kind, UseLeafKind};
use ix_trace_rs::implements;
use syn::visit::Visit;

use crate::error::{Code, Error, Result};

/// One forbidden producer path in reference source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Finding {
    /// Source file, relative to the FSL root.
    pub file: PathBuf,
    /// One-based source line.
    pub line: usize,
    /// Stable name of the forbidden construct.
    pub construct: &'static str,
}

#[derive(Default)]
struct Imports {
    model_aliases: BTreeSet<String>,
    value_aliases: BTreeSet<String>,
    model_glob: bool,
    value_glob: bool,
}

fn path_is(path: &[String], expected: &[&str]) -> bool {
    path.len() == expected.len()
        && path
            .iter()
            .zip(expected)
            .all(|(actual, expected)| actual == expected)
}

impl Imports {
    #[implements("FR-356-AC-10")]
    fn record(
        &mut self,
        tree: &syn::UseTree,
        findings: &mut Vec<(usize, &'static str)>,
        line: usize,
    ) {
        for leaf in walk::use_leaves(tree) {
            let mut path: Vec<String> = leaf.prefix.iter().map(ToString::to_string).collect();
            match leaf.kind {
                UseLeafKind::Name(name) => {
                    path.push(name.ident.to_string());
                    self.record_leaf(&path, None, findings, line);
                }
                UseLeafKind::Rename(rename) => {
                    path.push(rename.ident.to_string());
                    self.record_leaf(&path, Some(rename.rename.to_string()), findings, line);
                }
                UseLeafKind::Glob(_) => {
                    if path_is(&path, &["fsl_eval", "simulation", "model"]) {
                        self.model_glob = true;
                    }
                    if path_is(&path, &["fsl_eval", "value"]) {
                        self.value_glob = true;
                    }
                }
            }
        }
    }

    fn record_leaf(
        &mut self,
        path: &[String],
        alias: Option<String>,
        findings: &mut Vec<(usize, &'static str)>,
        line: usize,
    ) {
        if path_is(path, &["fsl_eval", "simulation", "model", "ModelSystem"]) {
            findings.push((line, "fsl_eval::simulation::model::ModelSystem"));
        }
        if path_is(path, &["fsl_eval", "value", "S6aRewardEvaluator"]) {
            findings.push((line, "fsl_eval::value::S6aRewardEvaluator"));
        }
        if path_is(path, &["fsl_eval", "simulation", "model"]) {
            if let Some(alias) = &alias {
                self.model_aliases.insert(alias.clone());
            }
        }
        if path_is(path, &["fsl_eval", "value"]) {
            if let Some(alias) = &alias {
                self.value_aliases.insert(alias.clone());
            }
        }
    }

    fn from_file(file: &syn::File) -> (Self, Vec<(usize, &'static str)>) {
        struct Uses {
            imports: Imports,
            findings: Vec<(usize, &'static str)>,
        }
        impl<'ast> Visit<'ast> for Uses {
            fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
                self.imports.record(
                    &item.tree,
                    &mut self.findings,
                    item.use_token.span.start().line,
                );
                syn::visit::visit_item_use(self, item);
            }
        }
        let mut uses = Uses {
            imports: Self::default(),
            findings: Vec::new(),
        };
        uses.visit_file(file);
        (uses.imports, uses.findings)
    }
}

struct Paths<'a> {
    imports: &'a Imports,
    findings: Vec<(usize, &'static str)>,
}

impl<'ast> Visit<'ast> for Paths<'_> {
    fn visit_item_use(&mut self, _item: &'ast syn::ItemUse) {}

    fn visit_path(&mut self, path: &'ast syn::Path) {
        let names: Vec<_> = path
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect();
        let line = path.segments[0].ident.span().start().line;
        let direct_model = names.windows(4).any(|window| {
            window[0] == "fsl_eval"
                && window[1] == "simulation"
                && window[2] == "model"
                && window[3] == "ModelSystem"
        });
        let alias_model = names.len() >= 2
            && self.imports.model_aliases.contains(&names[0])
            && names[1] == "ModelSystem";
        let glob_model = self.imports.model_glob && path_is(&names, &["ModelSystem"]);
        if direct_model || alias_model || glob_model {
            self.findings
                .push((line, "fsl_eval::simulation::model::ModelSystem"));
        }

        let direct_reward = names.windows(3).any(|window| {
            window[0] == "fsl_eval" && window[1] == "value" && window[2] == "S6aRewardEvaluator"
        });
        let alias_reward = names.len() >= 2
            && self.imports.value_aliases.contains(&names[0])
            && names[1] == "S6aRewardEvaluator";
        let glob_reward = self.imports.value_glob && path_is(&names, &["S6aRewardEvaluator"]);
        if direct_reward || alias_reward || glob_reward {
            self.findings
                .push((line, "fsl_eval::value::S6aRewardEvaluator"));
        }
        syn::visit::visit_path(self, path);
    }
}

/// Append every `.rs` file or symbolic link under `directory` to `files`; a
/// symbolic link to a directory is not followed.
#[implements("FR-356-AC-10")]
fn visit_rs_files(directory: &Path, files: &mut Vec<PathBuf>) -> Result<()> {
    let found = walk::rs_files(directory, |path, kind| {
        kind == Kind::Dir || walk::is_rs(path)
    })
    .map_err(|error| Error::io(&error.path, error.source))?;
    files.extend(found);
    Ok(())
}

/// Scan the reference source for evaluator and model stepping paths.
#[implements("FR-1051-AC-18")]
pub(crate) fn scan(fsl_root: &Path) -> Result<Vec<Finding>> {
    let source_root = fsl_root.join("fsl-definitional-reference/src");
    if !source_root.is_dir() {
        return Err(Error::new(
            Code::Usage,
            format!(
                "definitional reference source root does not exist: {}",
                source_root.display()
            ),
        ));
    }
    let mut files = Vec::new();
    visit_rs_files(&source_root, &mut files)?;
    files.sort();
    let mut findings = Vec::new();
    for path in files {
        let text = fs::read_to_string(&path).map_err(|error| Error::io(&path, error))?;
        let syntax = syn::parse_file(&text).map_err(|source| Error::source_parse(&path, source))?;
        let (imports, mut paths) = Imports::from_file(&syntax);
        let mut visitor = Paths {
            imports: &imports,
            findings: Vec::new(),
        };
        visitor.visit_file(&syntax);
        paths.extend(visitor.findings);
        let relative = path.strip_prefix(fsl_root).unwrap_or(&path).to_path_buf();
        findings.extend(paths.into_iter().map(|(line, construct)| Finding {
            file: relative.clone(),
            line,
            construct,
        }));
    }
    Ok(findings)
}

const REFERENCE: &str = "fsl-definitional-reference";

/// One manifest entry that makes the reference reachable outside test builds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ReachFinding {
    /// Manifest, relative to the FSL root.
    pub manifest: PathBuf,
    /// Table that holds the entry, such as `dependencies` or
    /// `target.'cfg(unix)'.build-dependencies`.
    pub table: String,
}

fn entry_names_reference(key: &str, value: &toml::Value) -> bool {
    key == REFERENCE
        || value
            .get("package")
            .and_then(toml::Value::as_str)
            .is_some_and(|package| package == REFERENCE)
}

fn feature_names_reference(entry: &str) -> bool {
    let name = entry.strip_prefix("dep:").unwrap_or(entry);
    let name = name.split('/').next().unwrap_or(name);
    name.trim_end_matches('?') == REFERENCE
}

fn non_dev_tables(manifest: &toml::Table) -> Vec<(String, &toml::Table)> {
    let mut tables = Vec::new();
    for kind in ["dependencies", "build-dependencies"] {
        if let Some(table) = manifest.get(kind).and_then(toml::Value::as_table) {
            tables.push((kind.to_owned(), table));
        }
    }
    if let Some(targets) = manifest.get("target").and_then(toml::Value::as_table) {
        for (target, body) in targets {
            for kind in ["dependencies", "build-dependencies"] {
                if let Some(table) = body.get(kind).and_then(toml::Value::as_table) {
                    tables.push((format!("target.'{target}'.{kind}"), table));
                }
            }
        }
    }
    tables
}

fn manifest_findings(manifest: &toml::Table) -> Vec<String> {
    let mut tables: Vec<String> = non_dev_tables(manifest)
        .into_iter()
        .filter(|(_, table)| {
            table
                .iter()
                .any(|(key, value)| entry_names_reference(key, value))
        })
        .map(|(name, _)| name)
        .collect();
    if let Some(features) = manifest.get("features").and_then(toml::Value::as_table) {
        let enabled = features.values().any(|members| {
            members
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(toml::Value::as_str)
                .any(feature_names_reference)
        });
        if enabled {
            tables.push("features".to_owned());
        }
    }
    tables
}

fn member_manifests(fsl_root: &Path, root: &toml::Table) -> Result<Vec<PathBuf>> {
    let mut manifests = vec![fsl_root.join("Cargo.toml")];
    let members = root
        .get("workspace")
        .and_then(|workspace| workspace.get("members"))
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(toml::Value::as_str);
    for member in members {
        let pattern = fsl_root.join(member).join("Cargo.toml");
        let pattern = pattern.to_string_lossy().into_owned();
        let paths = glob::glob(&pattern).map_err(|error| {
            Error::new(Code::Usage, format!("workspace member `{member}`: {error}"))
        })?;
        for path in paths {
            let path = path.map_err(|error| {
                let at = error.path().to_path_buf();
                Error::io(&at, std::io::Error::from(error))
            })?;
            manifests.push(path);
        }
    }
    manifests.sort();
    manifests.dedup();
    Ok(manifests)
}

/// Find every workspace manifest that names the reference outside
/// `[dev-dependencies]`: a dependency or build-dependency table (also
/// target-specific, renamed, or `workspace = true`) or a feature entry.
#[implements("FR-1051-AC-45")]
pub(crate) fn scan_reach(fsl_root: &Path) -> Result<Vec<ReachFinding>> {
    let read = |path: &Path| -> Result<toml::Table> {
        let text = fs::read_to_string(path).map_err(|error| Error::io(path, error))?;
        text.parse::<toml::Table>().map_err(|error| {
            Error::new(
                Code::Usage,
                format!("{} is not valid TOML: {error}", path.display()),
            )
        })
    };
    let root = read(&fsl_root.join("Cargo.toml"))?;
    let mut findings = Vec::new();
    for path in member_manifests(fsl_root, &root)? {
        let manifest = if path == fsl_root.join("Cargo.toml") {
            root.clone()
        } else {
            read(&path)?
        };
        let relative = path.strip_prefix(fsl_root).unwrap_or(&path).to_path_buf();
        findings.extend(
            manifest_findings(&manifest)
                .into_iter()
                .map(|table| ReachFinding {
                    manifest: relative.clone(),
                    table,
                }),
        );
    }
    Ok(findings)
}

#[cfg(test)]
mod reach_tests {
    use super::{manifest_findings, REFERENCE};
    use ix_trace_rs::trace;

    fn findings(text: &str) -> Vec<String> {
        manifest_findings(&text.parse().expect("valid fixture manifest"))
    }

    #[trace("FR-1051-AC-45")]
    #[test]
    fn manifest_tables_other_than_dev_are_reported() {
        let dep = format!("{REFERENCE} = {{ path = \"../x\" }}\n");
        assert_eq!(
            findings(&format!("[dependencies]\n{dep}")),
            ["dependencies"]
        );
        assert_eq!(
            findings(&format!("[build-dependencies]\n{dep}")),
            ["build-dependencies"]
        );
        assert_eq!(
            findings(&format!("[target.'cfg(unix)'.dependencies]\n{dep}")),
            ["target.'cfg(unix)'.dependencies"]
        );
        assert_eq!(
            findings(&format!("[dependencies]\n{REFERENCE}.workspace = true\n")),
            ["dependencies"]
        );
        assert_eq!(
            findings(&format!(
                "[dependencies]\nalias = {{ package = \"{REFERENCE}\", path = \"x\" }}\n"
            )),
            ["dependencies"]
        );
        assert_eq!(
            findings(&format!("[features]\nf = [\"dep:{REFERENCE}\"]\n")),
            ["features"]
        );
        assert!(findings(&format!("[dev-dependencies]\n{dep}")).is_empty());
        assert!(findings(&format!("[target.'cfg(unix)'.dev-dependencies]\n{dep}")).is_empty());
    }
}

#[cfg(test)]
mod tests {
    use super::scan;
    use ix_trace_rs::trace;
    use std::{fs, path::Path};

    fn write(root: &Path, relative: &str, source: &str) {
        let path = root.join(relative);
        fs::create_dir_all(path.parent().expect("fixture has parent"))
            .expect("create fixture dirs");
        fs::write(path, source).expect("write fixture source");
    }

    #[trace("FR-1051-AC-18")]
    #[test]
    fn reference_scan_rejects_evaluator_alias_and_glob_imports() {
        let fixture = tempfile::tempdir().expect("temporary fixture");
        let root = fixture.path();
        write(
            root,
            "fsl-definitional-reference/src/evaluator.rs",
            "use fsl_eval::value::S6aRewardEvaluator;\n",
        );
        write(
            root,
            "fsl-definitional-reference/src/alias.rs",
            "use fsl_eval::simulation::model as stepping;\n\
             fn f() { let _: Option<stepping::ModelSystem> = None; }\n",
        );
        write(
            root,
            "fsl-definitional-reference/src/glob.rs",
            "use fsl_eval::simulation::model::*;\n\
             fn f() { let _: Option<ModelSystem> = None; }\n",
        );

        let findings = scan(root).expect("the reference fixture parses");
        assert_eq!(findings.len(), 3, "{findings:?}");
        assert!(findings.iter().any(|finding| {
            finding.construct == "fsl_eval::value::S6aRewardEvaluator"
                && finding.file.ends_with("evaluator.rs")
        }));
        assert!(findings.iter().any(|finding| {
            finding.construct == "fsl_eval::simulation::model::ModelSystem"
                && finding.file.ends_with("alias.rs")
        }));
        assert!(findings.iter().any(|finding| {
            finding.construct == "fsl_eval::simulation::model::ModelSystem"
                && finding.file.ends_with("glob.rs")
        }));
    }

    #[trace("FR-1051-AC-18")]
    #[test]
    fn reference_scan_fails_when_reference_source_is_missing() {
        let fixture = tempfile::tempdir().expect("temporary fixture");
        assert!(scan(fixture.path()).is_err());
    }
}
