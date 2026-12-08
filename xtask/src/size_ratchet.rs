// SPDX-License-Identifier: AGPL-3.0-or-later
//! `xtask` adapter for the workspace size guard owned by `arch-lint`.

use std::path::Path;

use crate::error::{Error, Result};

/// Run the workspace size checks against the shrink-only baseline.
pub fn run(workspace_root: &Path) -> Result<String> {
    arch_lint::size_ratchet::run(workspace_root)
        .map_err(|summary| Error::FunctionSizeFound { summary })
}
