// SPDX-License-Identifier: AGPL-3.0-or-later
//! Workspace-wide function and source-file size ratchets (QSL-4399).

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use crate::function_size::scan_source;
use crate::size_baseline::{self, Key, Kind, Rows, ACTIVE_FINGERPRINT};
use crate::walk::{self, Kind as EntryKind};

/// Maximum permitted non-test function size in lines.
pub const MAX_FUNCTION_LINES: usize = crate::function_size::MAX_LINES;
/// Maximum permitted source-file size in lines.
pub const MAX_FILE_LINES: usize = size_baseline::MAX_FILE_LINES;

/// Initial size-baseline text and the fingerprints that must be pinned by its caller.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BaselineSnapshot {
    /// The baseline file contents, with each observed violation in both sections.
    pub contents: String,
    /// Fingerprint to pin for the immutable `origin` section.
    pub origin_fingerprint: u64,
    /// Fingerprint to pin for the shrink-only `baseline` section.
    pub active_fingerprint: u64,
}

/// Run the two workspace-wide size checks against the shrink-only baseline.
pub fn run(workspace_root: &Path) -> Result<String, String> {
    run_with_baseline(
        workspace_root,
        size_baseline::BASELINE,
        size_baseline::ORIGIN_FINGERPRINT,
        ACTIVE_FINGERPRINT,
    )
}

/// Run the shared size checks against a caller-owned baseline.
///
/// The expected fingerprints must be checked-in constants owned by the caller.
/// Deriving either value from `baseline` at runtime would let new baseline
/// entries bypass the ratchet.
pub fn run_with_baseline(
    workspace_root: &Path,
    baseline: &str,
    origin_fingerprint: u64,
    active_fingerprint: u64,
) -> Result<String, String> {
    let (observed, function_file_count, file_count) = collect_sizes(workspace_root)?;

    let mut report = format!(
        "function-size: {function_file_count} source files parsed for functions over {} lines\nfile-size: {file_count} source files checked (limit {MAX_FILE_LINES})\n",
        crate::function_size::MAX_LINES
    );
    let problems =
        size_baseline::check(&observed, baseline, origin_fingerprint, active_fingerprint)?;
    if problems.is_empty() {
        return Ok(report);
    }
    for problem in &problems {
        let _ = writeln!(report, "{problem}");
    }
    Err(report)
}

/// Build an initial shrink-only baseline from the workspace's current violations.
///
/// The returned fingerprints are intended to be copied into checked-in caller
/// constants. A runtime caller must use pinned constants with
/// [`run_with_baseline`], not recompute them from the baseline file.
pub fn baseline_snapshot(workspace_root: &Path) -> Result<BaselineSnapshot, String> {
    let (observed, _, _) = collect_sizes(workspace_root)?;
    let mut contents = String::from(
        "# Initial origin inventory and shrink-only active baseline.\n\
         # kind: file or function; file identity is `-`, function identity is name#ordinal.\n\
         # format: section<TAB>kind<TAB>workspace-path<TAB>identity<TAB>maximum-lines\n",
    );
    for (key, lines) in observed
        .into_iter()
        .filter(|(key, lines)| *lines > key.kind.limit())
    {
        let kind = match key.kind {
            Kind::File => "file",
            Kind::Function => "function",
        };
        for section in ["origin", "baseline"] {
            writeln!(
                contents,
                "{section}\t{kind}\t{}\t{}\t{lines}",
                key.path, key.item
            )
            .expect("writing a baseline row into String is infallible");
        }
    }
    Ok(BaselineSnapshot {
        origin_fingerprint: size_baseline::fingerprint(&contents, "origin"),
        active_fingerprint: size_baseline::fingerprint(&contents, "baseline"),
        contents,
    })
}

fn collect_sizes(workspace_root: &Path) -> Result<(Rows, usize, usize), String> {
    let mut files = Vec::new();
    for member in workspace_members(workspace_root)? {
        let source_root = member.join("src");
        if !source_root.is_dir() {
            continue;
        }
        let mut member_files =
            if let Some(files) = crate::workspace::shared_paths_under(&source_root) {
                files
            } else {
                walk::rs_files(&source_root, |path, kind| {
                    kind == EntryKind::Dir || walk::is_rs(path)
                })
                .map_err(|error| format!("io: {} ({})", error.source, error.path.display()))?
            };
        member_files.sort();
        member_files.dedup();
        files.extend(member_files);
    }
    files.sort();
    files.dedup();

    let scanned = files
        .iter()
        .map(|path| scan_file(workspace_root, path))
        .collect::<Vec<_>>();

    let mut observed = Rows::new();
    let mut function_file_count = 0_usize;
    for result in scanned {
        let (rows, parsed_functions) = result?;
        observed.extend(rows);
        function_file_count += usize::from(parsed_functions);
    }
    Ok((observed, function_file_count, files.len()))
}

fn scan_file(workspace_root: &Path, path: &Path) -> Result<(Rows, bool), String> {
    let source = read_source(path)?;
    let shown = display_path(workspace_root, path);
    let mut rows = Rows::new();
    let line_count = source.lines().count();
    rows.insert(Key::file(shown.clone()), line_count);
    if is_test_file(path) || line_count <= crate::function_size::MAX_LINES {
        return Ok((rows, false));
    }
    let functions = match crate::workspace::shared_syntax_path(path) {
        Some(parsed) => {
            crate::function_size::scan_parsed(parsed.map_err(|error| error.to_string())?.as_ref())
        }
        None => scan_source(&source)
            .map_err(|source| format!("import-graph-parse: {source} ({})", path.display()))?,
    };
    let mut ordinals = BTreeMap::<String, usize>::new();
    for function in functions {
        let ordinal = ordinals.entry(function.name.clone()).or_default();
        *ordinal += 1;
        rows.insert(
            Key::function(shown.clone(), format!("{}#{}", function.name, ordinal)),
            function.lines,
        );
    }
    Ok((rows, true))
}

fn is_test_file(path: &Path) -> bool {
    let stem = path.file_stem().and_then(std::ffi::OsStr::to_str);
    stem.is_some_and(|stem| stem == "tests" || stem.ends_with("_tests"))
}

pub(crate) fn workspace_members(workspace_root: &Path) -> Result<Vec<PathBuf>, String> {
    let manifest_path = workspace_root.join("Cargo.toml");
    let manifest = fs::read_to_string(&manifest_path)
        .map_err(|source| format!("io: {source} ({})", manifest_path.display()))?;
    let value: toml::Value = manifest.parse().map_err(|error| {
        format!(
            "size-ratchet: cannot parse {}: {error}",
            manifest_path.display()
        )
    })?;
    let members = value
        .get("workspace")
        .and_then(|workspace| workspace.get("members"))
        .and_then(toml::Value::as_array)
        .ok_or_else(|| {
            format!(
                "size-ratchet: {} has no workspace.members array",
                manifest_path.display()
            )
        })?;
    let excludes: Vec<glob::Pattern> = value
        .get("workspace")
        .and_then(|workspace| workspace.get("exclude"))
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(toml::Value::as_str)
        .map(|pattern| {
            glob::Pattern::new(pattern).map_err(|error| {
                format!("size-ratchet: invalid workspace exclude {pattern:?}: {error}")
            })
        })
        .collect::<Result<_, String>>()?;
    let mut roots = Vec::new();
    for member in members {
        let member = member.as_str().ok_or_else(|| {
            format!(
                "size-ratchet: {} has a non-string workspace member",
                manifest_path.display()
            )
        })?;
        let pattern_path = workspace_root.join(member);
        let pattern = pattern_path.to_str().ok_or_else(|| {
            format!(
                "size-ratchet: workspace member path is not valid UTF-8: {}",
                pattern_path.display()
            )
        })?;
        let mut matched = false;
        for result in glob::glob(pattern).map_err(|error| {
            format!("size-ratchet: invalid workspace member {member:?}: {error}")
        })? {
            let root = result.map_err(|error| {
                format!("size-ratchet: cannot expand workspace member {member:?}: {error}")
            })?;
            if !root.join("Cargo.toml").is_file() {
                continue;
            }
            let relative = root.strip_prefix(workspace_root).unwrap_or(&root);
            let relative = if relative.as_os_str().is_empty() {
                Path::new(".")
            } else {
                relative
            };
            if excludes
                .iter()
                .any(|exclude| exclude.matches_path(relative))
            {
                continue;
            }
            roots.push(root);
            matched = true;
        }
        if !matched {
            return Err(format!(
                "size-ratchet: workspace member {member:?} matched no package"
            ));
        }
    }
    if value.get("package").is_some() {
        roots.push(workspace_root.to_path_buf());
    }
    roots.sort();
    roots.dedup();
    Ok(roots)
}

fn read_source(path: &Path) -> Result<String, String> {
    match crate::workspace::shared_text_path(path) {
        Some(source) => source
            .map(|source| source.to_string())
            .map_err(|error| error.to_string()),
        None => {
            fs::read_to_string(path).map_err(|source| format!("io: {source} ({})", path.display()))
        }
    }
}

fn display_path(workspace_root: &Path, path: &Path) -> String {
    path.strip_prefix(workspace_root)
        .unwrap_or(path)
        .display()
        .to_string()
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};

    use ix_trace_rs::trace;

    use super::{baseline_snapshot, run_with_baseline, MAX_FILE_LINES};
    use crate::size_baseline::{test_active_fingerprint, test_fingerprint};

    fn workspace() -> (tempfile::TempDir, PathBuf) {
        let directory = tempfile::tempdir().expect("temporary workspace");
        fs::write(
            directory.path().join("Cargo.toml"),
            "[workspace]\nmembers = [\"sample\"]\n",
        )
        .expect("workspace manifest");
        let source = directory.path().join("sample/src");
        fs::create_dir_all(&source).expect("sample source directory");
        fs::write(
            directory.path().join("sample/Cargo.toml"),
            "[package]\nname = \"sample\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .expect("sample manifest");
        (directory, source)
    }

    fn function_source(lines: usize) -> String {
        let body_lines = lines - 2;
        format!(
            "fn measured() {{\n{} }}\n",
            "    let value = 0;\n".repeat(body_lines)
        )
    }

    fn file_source(lines: usize) -> String {
        let mut source = String::from("fn marker() {}\n");
        source.push_str(&"// size fixture\n".repeat(lines.saturating_sub(1)));
        source
    }

    fn baseline(origin_rows: &[&str], current_rows: &[&str]) -> (String, u64, u64) {
        let mut text = String::from("# origin and shrink-only baseline rows\n");
        for row in origin_rows {
            text.push_str(row);
            text.push('\n');
        }
        for row in current_rows {
            text.push_str(row);
            text.push('\n');
        }
        let origin_fingerprint = test_fingerprint(&text);
        let active_fingerprint = test_active_fingerprint(&text);
        (text, origin_fingerprint, active_fingerprint)
    }

    fn check(
        root: &Path,
        text: &str,
        origin_fingerprint: u64,
        active_fingerprint: u64,
    ) -> Result<String, String> {
        run_with_baseline(root, text, origin_fingerprint, active_fingerprint)
    }

    #[trace("QSL-4424", "NFR-146-AC-4")]
    #[test]
    fn a_baseline_snapshot_is_pinned_and_reusable_by_other_workspaces() {
        let (directory, source) = workspace();
        fs::write(
            directory.path().join("Cargo.toml"),
            "[package]\nname = \"root\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\
             [workspace]\nmembers = [\"sample\"]\n",
        )
        .expect("root package manifest");
        let root_source = directory.path().join("src");
        fs::create_dir_all(&root_source).expect("root source directory");
        fs::write(root_source.join("lib.rs"), function_source(301)).expect("root source");
        fs::write(source.join("lib.rs"), function_source(301)).expect("source");
        fs::write(source.join("large.rs"), file_source(MAX_FILE_LINES + 1)).expect("source");

        let snapshot = baseline_snapshot(directory.path()).expect("workspace snapshot");
        assert!(snapshot
            .contents
            .contains("origin\tfunction\tsrc/lib.rs\tmeasured#1\t301"));
        assert!(snapshot
            .contents
            .contains("origin\tfunction\tsample/src/lib.rs\tmeasured#1\t301"));
        assert!(snapshot
            .contents
            .contains("baseline\tfile\tsample/src/large.rs\t-\t3001"));
        assert!(run_with_baseline(
            directory.path(),
            &snapshot.contents,
            snapshot.origin_fingerprint,
            snapshot.active_fingerprint,
        )
        .is_ok());

        let mut changed = snapshot.contents;
        changed.push_str("baseline\tfile\tsample/src/new.rs\t-\t3001\n");
        let error = run_with_baseline(
            directory.path(),
            &changed,
            snapshot.origin_fingerprint,
            snapshot.active_fingerprint,
        )
        .expect_err("an unpinned baseline edit fails");
        assert!(error.contains("active baseline changed"), "{error}");
    }

    #[trace("QSL-4399", "NFR-146-AC-2")]
    #[test]
    fn a_300_line_function_is_accepted() {
        let (directory, source) = workspace();
        fs::write(source.join("lib.rs"), function_source(300)).expect("source");
        // A test file's functions are not measured, whatever their size.
        fs::write(source.join("tests.rs"), function_source(301)).expect("source");
        fs::write(source.join("measured_tests.rs"), function_source(301)).expect("source");
        let (text, origin, active) = baseline(&[], &[]);
        assert!(check(directory.path(), &text, origin, active).is_ok());
    }

    #[trace("QSL-4399", "NFR-146-AC-2")]
    #[test]
    fn a_new_301_line_function_is_rejected() {
        let (directory, source) = workspace();
        fs::write(source.join("lib.rs"), function_source(301)).expect("source");
        let (text, origin, active) = baseline(&[], &[]);
        let error = check(directory.path(), &text, origin, active).expect_err("new violation");
        assert!(error.to_string().contains("new size violation"));
    }

    #[trace("QSL-4399", "NFR-146-AC-2")]
    #[test]
    fn workspace_member_globs_are_expanded() {
        let (directory, _) = workspace();
        fs::write(
            directory.path().join("Cargo.toml"),
            "[workspace]\nmembers = [\"crates/*\"]\n",
        )
        .expect("workspace manifest");
        let source = directory.path().join("crates/other/src");
        fs::create_dir_all(&source).expect("second member source directory");
        fs::write(
            directory.path().join("crates/other/Cargo.toml"),
            "[package]\nname = \"other\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .expect("second member manifest");
        fs::write(source.join("lib.rs"), function_source(301)).expect("source");
        let (text, origin, active) = baseline(&[], &[]);
        let error = check(directory.path(), &text, origin, active).expect_err("second member");
        assert!(error.to_string().contains("crates/other/src/lib.rs"));
    }

    #[trace("QSL-4399", "NFR-146-AC-3")]
    #[test]
    fn a_3000_line_file_is_accepted() {
        let (directory, source) = workspace();
        fs::write(source.join("lib.rs"), file_source(MAX_FILE_LINES)).expect("source");
        let (text, origin, active) = baseline(&[], &[]);
        assert!(check(directory.path(), &text, origin, active).is_ok());
    }

    #[trace("QSL-4399", "NFR-146-AC-3")]
    #[test]
    fn a_new_3001_line_file_is_rejected() {
        let (directory, source) = workspace();
        fs::write(source.join("lib.rs"), file_source(MAX_FILE_LINES + 1)).expect("source");
        let (text, origin, active) = baseline(&[], &[]);
        let error = check(directory.path(), &text, origin, active).expect_err("new violation");
        assert!(error.to_string().contains("new size violation"));

        // The file limit holds for a test file too.
        fs::write(
            source.join("large_tests.rs"),
            file_source(MAX_FILE_LINES + 1),
        )
        .expect("source");
        let error = check(directory.path(), &text, origin, active).expect_err("test file");
        assert!(error.contains("file sample/src/large_tests.rs -: 3001 lines exceeds 3000"));
    }

    #[trace("QSL-4399", "NFR-146-AC-4")]
    #[test]
    fn a_function_cannot_grow_past_its_baseline() {
        let (directory, source) = workspace();
        fs::write(source.join("lib.rs"), function_source(302)).expect("source");
        let row = "origin\tfunction\tsample/src/lib.rs\tmeasured#1\t301";
        let current = "baseline\tfunction\tsample/src/lib.rs\tmeasured#1\t301";
        let (text, origin, active) = baseline(&[row], &[current]);
        let error = check(directory.path(), &text, origin, active).expect_err("growth");
        assert!(error.to_string().contains("grew to 302 lines"));

        let raised = "baseline\tfunction\tsample/src/lib.rs\tmeasured#1\t302";
        let (text, origin, active) = baseline(&[row], &[raised]);
        let error = check(directory.path(), &text, origin, active).expect_err("raised cap");
        assert!(error
            .to_string()
            .contains("baseline grew from 301 to 302 lines"));
    }

    #[trace("QSL-4399", "NFR-146-AC-4")]
    #[test]
    fn a_file_cannot_grow_past_its_baseline() {
        let (directory, source) = workspace();
        fs::write(source.join("lib.rs"), file_source(MAX_FILE_LINES + 2)).expect("source");
        let row = "origin\tfile\tsample/src/lib.rs\t-\t3001";
        let current = "baseline\tfile\tsample/src/lib.rs\t-\t3001";
        let (text, origin, active) = baseline(&[row], &[current]);
        let error = check(directory.path(), &text, origin, active).expect_err("growth");
        assert!(error.to_string().contains("grew to 3002 lines"));

        let raised = "baseline\tfile\tsample/src/lib.rs\t-\t3002";
        let (text, origin, active) = baseline(&[row], &[raised]);
        let error = check(directory.path(), &text, origin, active).expect_err("raised cap");
        assert!(error
            .to_string()
            .contains("baseline grew from 3001 to 3002 lines"));
    }

    #[trace("QSL-4399", "NFR-146-AC-4")]
    #[test]
    fn a_new_function_cannot_be_added_to_the_baseline() {
        let (directory, source) = workspace();
        fs::write(
            source.join("lib.rs"),
            format!(
                "{}{}",
                function_source(301),
                function_source(301).replace("measured", "added")
            ),
        )
        .expect("source");
        let origin = "origin\tfunction\tsample/src/lib.rs\tmeasured#1\t301";
        let current = [
            "baseline\tfunction\tsample/src/lib.rs\tmeasured#1\t301",
            "baseline\tfunction\tsample/src/lib.rs\tadded#1\t301",
        ];
        let (text, origin_fingerprint, active_fingerprint) = baseline(&[origin], &current);
        let (_, _, locked_active_fingerprint) = baseline(
            &[origin],
            &["baseline\tfunction\tsample/src/lib.rs\tmeasured#1\t301"],
        );
        let error = check(
            directory.path(),
            &text,
            origin_fingerprint,
            locked_active_fingerprint,
        )
        .expect_err("baseline edit");
        assert!(error.to_string().contains("active baseline changed"));
        let error = check(
            directory.path(),
            &text,
            origin_fingerprint,
            active_fingerprint,
        )
        .expect_err("entry absent from frozen origin");
        assert!(error
            .to_string()
            .contains("not in the frozen origin inventory"));
    }

    #[trace("QSL-4399", "NFR-146-AC-4")]
    #[test]
    fn a_new_file_cannot_be_added_to_the_baseline() {
        let (directory, source) = workspace();
        fs::write(source.join("lib.rs"), file_source(MAX_FILE_LINES + 1)).expect("source");
        fs::write(source.join("extra.rs"), file_source(MAX_FILE_LINES + 1)).expect("source");
        let origin = "origin\tfile\tsample/src/lib.rs\t-\t3001";
        let current = [
            "baseline\tfile\tsample/src/lib.rs\t-\t3001",
            "baseline\tfile\tsample/src/extra.rs\t-\t3001",
        ];
        let (text, origin_fingerprint, active_fingerprint) = baseline(&[origin], &current);
        let (_, _, locked_active_fingerprint) =
            baseline(&[origin], &["baseline\tfile\tsample/src/lib.rs\t-\t3001"]);
        let error = check(
            directory.path(),
            &text,
            origin_fingerprint,
            locked_active_fingerprint,
        )
        .expect_err("baseline edit");
        assert!(error.to_string().contains("active baseline changed"));
        let error = check(
            directory.path(),
            &text,
            origin_fingerprint,
            active_fingerprint,
        )
        .expect_err("entry absent from frozen origin");
        assert!(error
            .to_string()
            .contains("not in the frozen origin inventory"));
    }

    #[trace("QSL-4399", "NFR-146-AC-4")]
    #[test]
    fn shrinking_below_the_limit_requires_removing_the_baseline_row() {
        let (directory, source) = workspace();
        fs::write(source.join("lib.rs"), function_source(300)).expect("source");
        let origin = "origin\tfunction\tsample/src/lib.rs\tmeasured#1\t301";
        let current = "baseline\tfunction\tsample/src/lib.rs\tmeasured#1\t301";
        let (text, origin_fingerprint, active_fingerprint) = baseline(&[origin], &[current]);
        let error = check(
            directory.path(),
            &text,
            origin_fingerprint,
            active_fingerprint,
        )
        .expect_err("stale baseline");
        assert!(error.to_string().contains("remove the baseline row"));
        let (shrunk, origin_fingerprint, active_fingerprint) = baseline(&[origin], &[]);
        assert!(check(
            directory.path(),
            &shrunk,
            origin_fingerprint,
            active_fingerprint
        )
        .is_ok());
    }

    #[trace("NFR-146-AC-4")]
    #[test]
    fn a_row_for_a_missing_item_and_a_dropped_row_both_fail() {
        let (directory, source) = workspace();
        fs::write(source.join("lib.rs"), "fn small() {}\n").expect("source");
        let origin = "origin\tfunction\tsample/src/lib.rs\tmeasured#1\t301";
        let current = "baseline\tfunction\tsample/src/lib.rs\tmeasured#1\t301";
        let (text, origin_fingerprint, active_fingerprint) = baseline(&[origin], &[current]);
        let error = check(
            directory.path(),
            &text,
            origin_fingerprint,
            active_fingerprint,
        )
        .expect_err("row for a missing item");
        assert!(error.contains("remove the baseline row for a missing item"));

        fs::write(source.join("lib.rs"), function_source(301)).expect("source");
        let (text, origin_fingerprint, active_fingerprint) = baseline(&[origin], &[]);
        let error = check(
            directory.path(),
            &text,
            origin_fingerprint,
            active_fingerprint,
        )
        .expect_err("dropped row of an item still over the limit");
        assert!(error.contains("restore its baseline row or reduce it"));
    }

    #[trace("QSL-4399", "NFR-146-AC-4")]
    #[test]
    fn changing_the_frozen_origin_inventory_fails() {
        let (directory, source) = workspace();
        fs::write(source.join("lib.rs"), "fn small() {}\n").expect("source");
        let origin = "origin\tfunction\tsample/src/lib.rs\tsmall#1\t301";
        let (text, origin_fingerprint, active_fingerprint) = baseline(&[], &[]);
        let mutated = text.replace("# origin and shrink-only baseline rows", origin);
        let error = check(
            directory.path(),
            &mutated,
            origin_fingerprint,
            active_fingerprint,
        )
        .expect_err("changed inventory");
        assert!(error.to_string().contains("origin inventory changed"));
    }
}
