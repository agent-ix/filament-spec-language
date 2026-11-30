// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-only [`DomainPackageRef`] fixtures. They live apart from
//! `domain_package.rs`, which names `serde_json` (ADR-013 §2).

use filament_checked::model::domain_package::DomainPackageRef;

/// The test selection constructor for `filament-checked`'s
/// [`DomainPackageRef`], which is declared outside this crate.
pub trait DomainPackageRefFixture {
    /// A `test/orders` selection. `placeholder` is accepted for
    /// call-site readability and names nothing: a package is selected by its
    /// identity alone.
    fn fixture(placeholder: impl Into<String>) -> Self;
}

impl DomainPackageRefFixture for DomainPackageRef {
    fn fixture(placeholder: impl Into<String>) -> Self {
        let _ = placeholder.into();
        Self {
            identity: "test/orders".to_owned(),
        }
    }
}
