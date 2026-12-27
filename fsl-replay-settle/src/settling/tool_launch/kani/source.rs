//! Custody of the library selected by the registered Cargo Kani command.

use std::{
    ffi::OsStr,
    fs::File,
    io::Read,
    path::{Path, PathBuf},
    process::Command,
};

use filament_exact::StorageLease;
use filament_process_runner::proof::ProofBudget;
use toml::Value;

use super::matches_source;

pub(super) const LIBRARY: &str = "src/lib.rs";

pub(super) struct BoundManifest {
    path: PathBuf,
    contents: String,
    _storage: StorageLease,
}

impl BoundManifest {
    pub(super) fn read(directory: &Path, budget: &ProofBudget) -> Option<Self> {
        let path = directory.join("Cargo.toml");
        let file = File::open(&path).ok()?;
        let metadata = file.metadata().ok()?;
        let bytes = metadata.is_file().then_some(metadata.len())?;
        let capacity = bytes.checked_add(1)?;
        let storage = budget.retain(capacity).ok()?;
        let mut contents = String::new();
        contents
            .try_reserve_exact(usize::try_from(capacity).ok()?)
            .ok()?;
        file.take(capacity).read_to_string(&mut contents).ok()?;
        if contents.len() as u64 != bytes || !selects_library(&contents) {
            return None;
        }
        Some(Self {
            path,
            contents,
            _storage: storage,
        })
    }

    pub(super) fn matches(&self, budget: &ProofBudget) -> bool {
        matches_source(&self.path, self.contents.as_bytes(), budget)
    }
}

fn selects_library(contents: &str) -> bool {
    let Ok(manifest) = contents.parse::<Value>() else {
        return false;
    };
    let Some(package) = manifest.get("package").and_then(Value::as_table) else {
        return false;
    };
    if !package
        .get("name")
        .and_then(Value::as_str)
        .is_some_and(|name| !name.is_empty())
        || ["package", "workspace"]
            .into_iter()
            .any(|section| manifest.get(section).is_some_and(kani_redirects_target))
        || !manifest
            .get("workspace")
            .and_then(|workspace| workspace.get("default-members"))
            .is_none_or(|members| {
                members.as_array().is_some_and(
                    |members| matches!(members.as_slice(), [Value::String(root)] if root == "."),
                )
            })
    {
        return false;
    }
    match manifest.get("lib") {
        None => matches!(package.get("autolib"), None | Some(Value::Boolean(true))),
        Some(Value::Table(library)) => match library.get("path") {
            None => true,
            Some(Value::String(path)) => Path::new(path) == Path::new(LIBRARY),
            _ => false,
        },
        _ => false,
    }
}

fn kani_redirects_target(section: &Value) -> bool {
    section
        .get("metadata")
        .and_then(|value| value.get("kani"))
        .and_then(|value| value.get("flags"))
        .and_then(Value::as_table)
        .is_some_and(|flags| {
            [
                "manifest-path",
                "package",
                "workspace",
                "all",
                "exclude",
                "all-targets",
                "bin",
                "bins",
                "example",
                "examples",
                "test",
                "tests",
                "bench",
                "benches",
            ]
            .iter()
            .any(|name| flags.contains_key(*name))
        })
}

pub(super) fn command_matches(
    command: &Command,
    selectors: &[String],
    report: &Path,
    witness: bool,
) -> bool {
    let mut arguments = command.get_args();
    if arguments.next() != Some(OsStr::new("kani")) {
        return false;
    }
    let mut selected = selectors.iter();
    let mut library = false;
    let mut exported = false;
    let mut playback = false;
    let mut unstable_playback = false;
    while let Some(flag) = arguments.next() {
        match flag.to_str() {
            Some("--lib") if !library => library = true,
            Some("--export-json") if !exported && arguments.next() == Some(report.as_os_str()) => {
                exported = true;
            }
            Some("--harness")
                if selected
                    .next()
                    .is_some_and(|selector| arguments.next() == Some(OsStr::new(selector)))
                    && arguments.next() == Some(OsStr::new("--exact")) => {}
            Some("--harness-timeout" | "--unwind")
                if arguments
                    .next()
                    .and_then(OsStr::to_str)
                    .is_some_and(|value| value.parse::<u32>().is_ok()) => {}
            Some("--solver") if arguments.next() == Some(OsStr::new("cadical")) => {}
            Some("--output-format") if arguments.next() == Some(OsStr::new("regular")) => {}
            Some("--concrete-playback")
                if witness && !playback && arguments.next() == Some(OsStr::new("print")) =>
            {
                playback = true
            }
            Some("-Z") => match arguments.next().and_then(OsStr::to_str) {
                Some("function-contracts" | "stubbing" | "unstable-options") => {}
                Some("concrete-playback") if witness && !unstable_playback => {
                    unstable_playback = true
                }
                _ => return false,
            },
            _ => return false,
        }
    }
    library && exported && selected.next().is_none() && (!witness || playback && unstable_playback)
}

#[cfg(test)]
mod tests {
    use std::{fs, time::Instant};

    use filament_exact::Cancel;
    use ix_trace_rs::trace;

    use super::*;

    #[test]
    #[trace("FSpec-FR-331-AC-91")]
    fn selected_kani_library_rejects_manifest_and_command_redirects() {
        let project = tempfile::tempdir().unwrap();
        let directory = project.path();
        let manifest = directory.join("Cargo.toml");
        let budget = ProofBudget::new(
            Instant::now(),
            Default::default(),
            None,
            None,
            &Cancel::new(),
        );
        let package = "[package]\nname = 'proof'\nversion = '0.1.0'\n";
        fs::write(&manifest, package).unwrap();
        let original = BoundManifest::read(directory, &budget).unwrap();
        assert!(original.matches(&budget));

        fs::write(
            &manifest,
            format!("{package}[lib]\npath = 'replacement.rs'\n"),
        )
        .unwrap();
        assert!(!original.matches(&budget));
        assert!(BoundManifest::read(directory, &budget).is_none());

        fs::write(&manifest, format!("{package}[lib]\npath = 'src/lib.rs'\n")).unwrap();
        assert!(BoundManifest::read(directory, &budget).is_some());

        fs::write(
            &manifest,
            format!("{package}[package.metadata.kani.flags]\nmanifest-path = 'other/Cargo.toml'\n"),
        )
        .unwrap();
        assert!(BoundManifest::read(directory, &budget).is_none());

        fs::write(
            &manifest,
            format!("{package}[workspace]\ndefault-members = ['other']\n"),
        )
        .unwrap();
        assert!(BoundManifest::read(directory, &budget).is_none());

        let report = Path::new("report.json");
        let selectors = ["caller".to_owned(), "callee".to_owned()];
        let command = |extra: &[&str]| {
            let mut command = Command::new("cargo-kani");
            command.args([
                "kani",
                "--harness",
                "caller",
                "--exact",
                "--harness",
                "callee",
                "--exact",
                "--harness-timeout",
                "30",
                "-Z",
                "function-contracts",
                "-Z",
                "stubbing",
                "--unwind",
                "4",
                "--solver",
                "cadical",
                "--output-format",
                "regular",
                "--lib",
                "-Z",
                "unstable-options",
                "--export-json",
                "report.json",
            ]);
            command.args(extra);
            command
        };
        assert!(command_matches(&command(&[]), &selectors, report, false));
        let playback = command(&["-Z", "concrete-playback", "--concrete-playback", "print"]);
        assert!(command_matches(&playback, &selectors, report, true));
        assert!(!command_matches(&playback, &selectors, report, false));
        assert!(!command_matches(&command(&[]), &selectors, report, true));
        for redirect in [
            &["--manifest-path", "other/Cargo.toml"][..],
            &["--manifest-path=other/Cargo.toml"],
            &["--package", "other"],
            &["--bin", "other"],
            &["--workspace"],
        ] {
            assert!(
                !command_matches(&command(redirect), &selectors, report, false),
                "{redirect:?}"
            );
        }
    }
}
