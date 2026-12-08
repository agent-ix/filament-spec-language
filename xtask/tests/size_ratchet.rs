// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4399: every workspace member is covered by both source size checks.

use std::path::Path;

#[ix_trace_rs::trace("QSL-4399")]
#[test]
fn the_workspace_size_ratchet_passes() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask is one level below the workspace root");
    if let Err(error) = xtask::size_ratchet::run(root) {
        panic!("{error}");
    }
}
