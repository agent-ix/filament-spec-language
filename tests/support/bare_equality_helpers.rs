// SPDX-License-Identifier: AGPL-3.0-or-later
//! The handoff directory of a TC-1070 source, shared by the root binaries.
//! `bare_equality` declares it as a child module; the `it` binary loads it
//! through `bare_equality_alias.rs`.

use std::collections::BTreeMap;
use std::path::Path;

use fsl_command::checked_handoff::{write, CheckedHandoffRequest, Corpus};
use fsl_command::package_inputs::Request;

/// Every regular file below `root`, keyed by its root-relative path.
pub(crate) fn tree(root: &Path) -> BTreeMap<String, Vec<u8>> {
    fn walk(root: &Path, directory: &Path, files: &mut BTreeMap<String, Vec<u8>>) {
        for entry in std::fs::read_dir(directory).expect("read directory") {
            let path = entry.expect("entry").path();
            if path.is_dir() {
                walk(root, &path, files);
            } else {
                let name = path
                    .strip_prefix(root)
                    .expect("below root")
                    .display()
                    .to_string();
                files.insert(name, std::fs::read(&path).expect("read file"));
            }
        }
    }
    let mut files = BTreeMap::new();
    walk(root, root, &mut files);
    files
}

/// The request that compiles TC-1070's source `source` (fixtures E and L).
pub(crate) fn fixture_request(directory: &Path, source: &str) -> CheckedHandoffRequest {
    let unit = directory.join("unit.native");
    let model = directory.join("model.json");
    std::fs::write(&unit, source).expect("source");
    std::fs::write(
        &model,
        serde_json::to_vec(&super::tc1070::document()).expect("model"),
    )
    .expect("model");
    CheckedHandoffRequest {
        emit: Request {
            source: unit,
            package_name: "acceptance".into(),
            models: vec![model],
            libraries: Vec::new(),
            execution_points: None,
            temporal_selections: Vec::new(),
            out: None,
        },
        corpus: Corpus::None,
        bounds: filament_exact::Bounds::new(
            fsl_replay_base::limits::default_value_limits(),
            filament_exact::Cancel::new(),
        ),
        storage: filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            fsl_package::V2ReadLimits::fixture().storage,
        ),
    }
}

/// The handoff directory of `source`: its request, files and admitted package.
pub(crate) fn handoff(
    source: &str,
) -> (
    tempfile::TempDir,
    CheckedHandoffRequest,
    BTreeMap<String, Vec<u8>>,
) {
    let holder = tempfile::tempdir().expect("directory");
    let request = fixture_request(holder.path(), source);
    let out = holder.path().join("handoff");
    write(&request, &out).expect("the handoff is written");
    let files = tree(&out);
    (holder, request, files)
}
