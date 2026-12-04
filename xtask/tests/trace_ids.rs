// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4185: every `FR-n-AC-m` id a `.rs` file cites as a whole string literal
//! has a `| FR-n-AC-m |` row under `spec/`; `cargo xtask trace-ids` runs the
//! same scan.

use std::path::Path;

#[ix_trace_rs::trace("QSL-4185")]
#[test]
fn every_cited_acceptance_criterion_id_has_a_spec_row() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask is one level under the workspace root");
    if let Err(error) = xtask::trace_ids::run(root) {
        panic!("{error}");
    }
}
