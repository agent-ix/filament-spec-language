// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-060-AC-13: the checker wire-type guard.

use std::path::Path;

use arch_lint::checker_wire_imports::scan;
use ix_trace_rs::trace;

fn findings(files: &[(&str, &str)]) -> Vec<(String, usize)> {
    let root = tempfile::tempdir().expect("a temporary tree");
    for (path, text) in files {
        let path = root.path().join("fsl-semantics-check/src").join(path);
        std::fs::create_dir_all(path.parent().expect("a parent")).expect("the directory");
        std::fs::write(path, text).expect("the source");
    }
    std::fs::create_dir_all(root.path().join("fsl-semantics-check/src/check")).expect("check");
    std::fs::create_dir_all(root.path().join("fsl-semantics/src")).expect("facade");
    std::fs::create_dir_all(root.path().join("fsl-semantics-library/src")).expect("library");
    scan(root.path())
        .expect("the tree scans")
        .into_iter()
        .map(|finding| (finding.file, finding.line))
        .collect()
}

#[test]
#[trace("TC-157", "FR-060-AC-13")]
fn only_the_ratified_items_are_named_in_the_checker() {
    let allowed = "use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};\n\
                   use filament_contract_model::CheckedUseLocationSlot as Slot;\n";
    assert_eq!(findings(&[("check/a.rs", allowed)]), []);
    assert_eq!(
        findings(&[(
            "model/a.rs",
            "use filament_contract_model::CheckedNodeId;\n"
        )]),
        []
    );
    for refused in [
        "use filament_contract_model::CheckedNodeId;",
        "use filament_contract_model::{NativeJoinLocus, CheckedNodeId};",
        "use filament_contract_model::CheckedNodeId as NativeJoinLocus;",
        "use filament_contract_model::NativeJoinBudget;",
        "use filament_contract_model as ir;",
        "use filament_contract_model::*;",
        "#[cfg(test)] mod tests { use filament_contract_model::CheckedNodeId; }",
        "fn f() { matches!(x, filament_contract_model::ExecutionPoint::Pre { .. }); }",
    ] {
        assert_eq!(
            findings(&[("check/a.rs", refused)]),
            [("fsl-semantics-check/src/check/a.rs".to_owned(), 1)],
            "{refused}"
        );
    }
}

#[test]
#[trace("TC-157", "FR-060-AC-13")]
fn a_re_export_outside_the_checker_is_refused() {
    for refused in [
        "pub use filament_contract_model::CheckedNodeId;",
        "pub(crate) type Node = filament_contract_model::CheckedNodeId;",
        "use filament_contract_model::CheckedNodeId; pub type Node = CheckedNodeId;",
        "use filament_contract_model::CheckedNodeId; pub use CheckedNodeId;",
        "use filament_contract_model::CheckedNodeId as Id; pub use self::Id;",
        "use filament_contract_model::{CheckedTerm, CheckedNodeId as Id}; pub type Node = Vec<Id>;",
        "use filament_contract_model as ir; pub type Node = ir::CheckedNodeId;",
        "use filament_contract_model::CheckedNodeId; type Id = CheckedNodeId; pub type Node = Id;",
        "use filament_contract_model::*;",
    ] {
        assert_eq!(
            findings(&[("model/a.rs", refused)]),
            [("fsl-semantics-check/src/model/a.rs".to_owned(), 1)],
            "{refused}"
        );
    }
    let private = "use filament_contract_model::CheckedNodeId; pub struct Row(CheckedNodeId);\n\
                   pub use std::fmt::Debug;";
    assert_eq!(findings(&[("model/a.rs", private)]), []);
}

#[test]
#[trace("TC-157", "FR-060-AC-13")]
fn the_repository_checker_names_no_wire_type() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    assert_eq!(scan(&root).expect("the tree scans"), []);
}
