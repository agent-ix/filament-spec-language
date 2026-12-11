// SPDX-License-Identifier: AGPL-3.0-or-later
//! Internal checked-package names retained by package-owned reader tests.

pub(crate) use fsl_package_base::EmitLimits;
#[cfg(feature = "std")]
pub(crate) use fsl_package_write::{Import, LinkRefusal, UseEmissionBudget};
pub(crate) use fsl_package_base::{CheckedPackage, ResolvedDependency};
