// SPDX-License-Identifier: AGPL-3.0-or-later
//! Probe the pinned evaluator before enabling its compile-only arms. The
//! shared NodeKind grows a variant under seam_probe, but filament-eval
//! cannot yet enable downstream arms itself. Keep the checkout, lock and
//! normal build untouched. Delete this adapter when the leaf supplies them.

use super::{compare_probe_builds, enclosing_item_name, Error, ProbeBuild, Result, SeamLocation};
use ix_trace_rs::implements;
use std::{collections::BTreeSet, fs, io, path::Path};
use tempfile::TempDir;

const MODULES: [&str; 8] = [
    "clause/nodes",
    "collections",
    "control",
    "environment_nodes",
    "integer",
    "numeric",
    "records",
    "structured",
];

#[implements("FR-063-AC-4")]
fn expected(src: &Path) -> BTreeSet<SeamLocation> {
    let location = |module: &str, item: &str| SeamLocation {
        file: src
            .join(format!("interp/{module}.rs"))
            .display()
            .to_string(),
        item: item.to_owned(),
    };
    let mut set = BTreeSet::from([location("dispatch", "family")]);
    for module in MODULES {
        set.insert(location(module, "handles"));
        set.insert(location(module, "form_name"));
    }
    set
}

fn invalid(message: impl ToString) -> Error {
    Error::SeamProbeUnexpectedErrors {
        package: "filament-eval".to_owned(),
        diagnostics: message.to_string(),
    }
}

// Inject the one explicit arm only in the functions that failed in the
// unmodified build. Neither a new match nor a moved one gets an implicit pass.
#[implements("FR-063-AC-2", "FR-063-AC-4")]
fn enable_arms(file: &str, source: &str, sites: &mut BTreeSet<SeamLocation>) -> Result<String> {
    let mut out = String::new();
    for (index, line) in source.split_inclusive('\n').enumerate() {
        out.push_str(line);
        if line.trim() == "match kind {" {
            let item =
                enclosing_item_name(source, (index + 1) as u32).ok_or_else(|| invalid(file))?;
            if !sites.remove(&SeamLocation {
                file: file.to_owned(),
                item,
            }) {
                return Err(invalid(format!("unexpected match at {file}:{}", index + 1)));
            }
            out.push_str("        NodeKind::__SeamProbe => unreachable!(),\n");
        }
    }
    Ok(out)
}

fn copy_sources(src: &Path, dest: &Path) -> io::Result<()> {
    let mut pending = vec![(src.to_owned(), dest.to_owned())];
    while let Some((from, to)) = pending.pop() {
        fs::create_dir_all(&to)?;
        for entry in fs::read_dir(from)? {
            let entry = entry?;
            let target = to.join(entry.file_name());
            let kind = entry.file_type()?;
            if kind.is_dir() {
                pending.push((entry.path(), target));
            } else if kind.is_file() {
                fs::copy(entry.path(), target)?;
            } else {
                return Err(io::Error::other("unexpected non-file in evaluator source"));
            }
        }
    }
    Ok(())
}

pub(super) struct Overlay(TempDir);

impl Overlay {
    pub(super) fn path(&self) -> std::path::PathBuf {
        self.0.path().join("crates/filament-eval")
    }

    #[implements("FR-063-AC-1", "FR-063-AC-4")]
    pub(super) fn prepare(root: &Path, build: ProbeBuild) -> Result<Self> {
        // Cargo supplied absolute primary spans for this locked git crate.
        let src = build
            .locations
            .iter()
            .find_map(|site| {
                let file = Path::new(&site.file);
                (file.is_absolute()
                    && file.ends_with("crates/filament-eval/src/interp/dispatch.rs"))
                .then(|| file.parent()?.parent())
                .flatten()
            })
            .ok_or_else(|| {
                invalid(format!(
                    "missing evaluator dispatch in {:?}",
                    build.locations
                ))
            })?;
        let mut sites = expected(src);
        let source = src.to_owned();
        compare_probe_builds(&[build], &sites)?;
        let overlay = Self(tempfile::tempdir().map_err(invalid)?);
        let dest = overlay.path();
        copy_sources(&source, &dest.join("src")).map_err(invalid)?;
        let leaf = source.parent().ok_or_else(|| invalid("missing leaf"))?;
        fs::copy(
            leaf.join("../../Cargo.toml"),
            overlay.0.path().join("Cargo.toml"),
        )
        .map_err(invalid)?;
        // Preserve Cargo's resolution of the sibling checked crate. A local
        // path would change the package identity and the dependency graph.
        let manifest = fs::read_to_string(root.join("Cargo.toml")).map_err(invalid)?;
        let workspace = manifest.parse::<toml::Value>().map_err(invalid)?;
        let dep = workspace
            .get("workspace")
            .and_then(|w| w.get("dependencies"))
            .and_then(|d| d.get("filament-checked"))
            .ok_or_else(|| invalid("missing filament-checked"))?;
        let field = |key: &str| {
            dep.get(key)
                .and_then(toml::Value::as_str)
                .ok_or_else(|| invalid(key))
        };
        let pin = format!("git = {:?}, rev = {:?}", field("git")?, field("rev")?);
        let manifest = fs::read_to_string(leaf.join("Cargo.toml")).map_err(invalid)?;
        fs::write(
            dest.join("Cargo.toml"),
            manifest.replace(r#"path = "../filament-checked""#, &pin),
        )
        .map_err(invalid)?;

        let files: BTreeSet<_> = sites.iter().map(|loc| loc.file.clone()).collect();
        for file in files {
            let path = Path::new(&file).strip_prefix(&source).map_err(invalid)?;
            let text = fs::read_to_string(&file).map_err(invalid)?;
            let updated = enable_arms(&file, &text, &mut sites)?;
            fs::write(dest.join("src").join(path), updated).map_err(invalid)?;
        }
        if !sites.is_empty() {
            return Err(invalid(format!("missing probe matches: {sites:?}")));
        }
        Ok(overlay)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("TC-161", "FR-063-AC-2", "FR-063-AC-4")]
    fn only_the_exact_leaf_matches_receive_probe_arms() {
        let mut sites = expected(Path::new("src"));
        assert_eq!(sites.len(), 17);
        let file = "src/interp/dispatch.rs";
        let src = "fn family() {\n    match kind {\n    }\n}\n";
        let patched = enable_arms(file, src, &mut sites).unwrap();
        assert_eq!(patched.matches("NodeKind::__SeamProbe =>").count(), 1);
        assert_eq!(sites.len(), 16);
        assert!(enable_arms(file, src, &mut sites).is_err());
        assert!(enable_arms(file, &src.replace("family", "other"), &mut sites).is_err());
    }
}
