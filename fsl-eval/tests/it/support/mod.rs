// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared helpers for `fsl-eval`'s `tests/it/*`, reached as
//! `crate::support::<name>`.

pub mod automata;
pub mod ids;
pub mod model;
pub mod type_form;

#[path = "../../../../tests/support/cargo_artifacts.rs"]
pub(crate) mod cargo_artifacts;

#[path = "../../../../tests/support/admitted_charge.rs"]
mod admitted_charge;
pub(crate) use admitted_charge::admitted_charge_points;

/// A checked package, the admitted domain it selects, the provisioned
/// snapshot documents and the reference of the initial snapshot: the one
/// `World` of `fsl-eval`'s integration tests. A test with more to hold keeps
/// the extras in its own struct next to a `World`.
pub(crate) struct World {
    pub(crate) package: fsl_package::CheckedPackage,
    pub(crate) packages: fsl_semantics::model::intake::PackageInput,
    pub(crate) snapshots: fsl_semantics::model::observation::DocumentProvision,
    pub(crate) initial: fsl_semantics::model::observation::DocumentRef,
}
