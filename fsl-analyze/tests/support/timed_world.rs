// SPDX-License-Identifier: AGPL-3.0-or-later
//! Timed inputs and the source package provision used by producer tests.
#![allow(dead_code, reason = "each test binary uses its own fixture subset")]

use fsl_package::{CheckedPackage, EmitLimits, V2ReadLimits};

#[path = "../../../fsl-replay-spine/src/spine/timed_fixture.rs"]
mod timed_fixture;
#[path = "timed_world/inputs.rs"]
mod inputs;
pub(crate) use inputs::*;

/// The source package's byte evidence for a replay checker in timed fixtures.
pub(crate) fn package_provision(
    package: &CheckedPackage,
    limits: fsl_package::EmitLimits,
) -> fsl_package::PackageProvision {
    let emission = fsl_package::emit(package, &fsl_package::EmitRequest::new(limits).analysis());
    fsl_package::PackageProvision::new(emission, fsl_package::ClosureProvision::default())
}
