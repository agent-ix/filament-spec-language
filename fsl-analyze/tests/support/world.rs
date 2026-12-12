// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared inputs for tests compiled against the package facade.
use fsl_package::CheckedPackage;

#[path = "world/inputs.rs"]
mod inputs;
pub(crate) use inputs::*;
