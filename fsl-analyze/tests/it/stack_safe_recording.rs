// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-9 (TC-902 step 6): the recording check takes a 5,000-deep
//! protocol control tree through its public entry on a 512 KiB stack.
//!
//! Public entry: `assess_recording` (`protocol_analysis/recording.rs`), over
//! a package the checker produced from source: a protocol whose run is
//! 5,000 `sequence`s nested in one another around one event. The walks
//! under test are `collect_predecessors`, `iteration_count`, `subtree_nodes`
//! and `control_path`. `CheckedControlTree::control` finds a node by a
//! linear scan, so a walk over `n` controls costs `n^2` comparisons whatever
//! the walk does, and the checker names each control by its whole path, so
//! the names of `n` nested controls take `n^2` bytes: at 20,000 levels the
//! run exceeded 14 GiB. The cost lies in the control lookup
//! and in the checker's path names, not in the converted walks, so the depth
//! is 5,000.
//!
//! Measured on a 512 KiB stack: run alone at 46788649ac (the parent of the
//! change that made these walks iterative) the test overflows its stack and
//! aborts (SIGABRT); at b43bda9f30 (the parent of this Block) it passes.

use filament_eval::StorageLimits;
use filament_exact::{Cancel, StorageBudget, StorageClass};
use fsl_analyze::protocol_analysis::recording::{assess_recording, RecordingVerdict};
use fsl_replay_base::test_support::scalar_limits;
use ix_trace_rs::trace;
use serde_json::json;

use crate::stack_safe_support::{deep_package, on_small_stack};

const DEPTH: usize = 5_000;
/// The checker's control paths are retained while it builds the protocol.
/// Fund their construction separately from `assess_recording`.
const CHECKER_BUILDER_BYTES: u64 = 512 << 20;

fn workflow_key() -> fsl_foundation::WorkflowInstanceKey {
    fsl_foundation::WorkflowInstanceKey::try_new("recording-test".into(), vec![0, 255, 128])
        .unwrap()
}

/// A protocol `Deep` whose run nests `DEPTH` sequences `s0 .. s{DEPTH-1}`
/// around the event `Ready`, and the qualified name of that event.
fn deep_protocol() -> (String, String) {
    let mut run = String::from("run ");
    let mut node = String::from("Deep");
    for level in 0..DEPTH {
        let sequence = format!("s{level:x}");
        run.push_str(&format!("sequence {sequence} {{ "));
        node.push_str(&format!("::{sequence}"));
    }
    run.push_str("event Ready by w as (ready: Boolean) { true }; ");
    node.push_str("::Ready");
    run.push_str(&"} ".repeat(DEPTH));
    let source = format!(
        "protocol Deep using pp over (k: M::Core) on origin {{\n\
         role w on M::Cell;\n\
         {run}\n\
         finish Done as (d: Boolean) {{ d }};\n\
         }}\n"
    );
    (source, node)
}

/// FR-356-AC-9: `assess_recording` reads a recording of the innermost event
/// of a 5,000-deep sequence nest on a 512 KiB stack and returns its
/// assessment, whose obligations name that event.
#[trace("FR-356-AC-9", "TC-902")]
#[test]
fn stack_safe_recording_deep() {
    let (source, node) = deep_protocol();
    let run = json!({
        "format": "filament.protocol-recording/1", "execution_instance": workflow_key(),
        "protocol": "Deep",
        "observations": [
            {"kind": "event", "node": node, "role": "w", "instance": workflow_key(),
             "keys": {}, "record": true}
        ],
        "local_order": {"w": [0]},
        "correlations": [],
        "closure": {"state": "open", "premises": []}
    })
    .to_string()
    .into_bytes();
    let assessed = on_small_stack(move || {
        let checker_storage = StorageBudget::new(StorageClass::Builder, CHECKER_BUILDER_BYTES);
        let package = deep_package(
            crate::litmus::PROTOCOL_PROFILE,
            source,
            DEPTH,
            &checker_storage,
        );
        let bounds = filament_exact::Bounds::new(scalar_limits(), Cancel::new());
        let mut exec = fsl_replay_spine::route::route_ctx(
            &bounds,
            StorageLimits {
                pending_bytes: 257 << 20,
                builder_bytes: 257 << 20,
            },
        );
        assess_recording(&package, &run, Some(&workflow_key()), None, &mut exec)
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
    });
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.node.as_deref() == Some(node.as_str())
                && entry.verdict == RecordingVerdict::Satisfied
        }),
        "{} obligations",
        assessed.obligations().len()
    );
}
