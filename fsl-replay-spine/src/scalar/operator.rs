// SPDX-License-Identifier: AGPL-3.0-or-later
//! The catalog operator of a scalar operation. Planned for the spine crate
//! (QSL-4182); `scalar` re-exports it.

use filament_exact::DivisionProfile;
pub use fsl_replay_base::proof_result::scalar_agreement::ScalarOperator;

pub(crate) trait CatalogOperator {
    const ALL: [ScalarOperator; 11];
    fn catalog_identity(self) -> &'static str;
}

impl CatalogOperator for ScalarOperator {
    /// Every catalog operator, in declaration order.
    const ALL: [Self; 11] = [
        Self::Add,
        Self::Subtract,
        Self::Multiply,
        Self::Negate,
        Self::Divide(DivisionProfile::Truncating),
        Self::Divide(DivisionProfile::Floor),
        Self::Divide(DivisionProfile::Euclidean),
        Self::Remainder(DivisionProfile::Truncating),
        Self::Remainder(DivisionProfile::Floor),
        Self::Remainder(DivisionProfile::Euclidean),
        Self::Modulo,
    ];

    /// The operation identity a checked application node of this operator
    /// carries.
    fn catalog_identity(self) -> &'static str {
        match self {
            Self::Add => "filament.op.integer.add",
            Self::Subtract => "filament.op.integer.sub",
            Self::Multiply => "filament.op.integer.mul",
            Self::Negate => "filament.op.integer.negate",
            Self::Divide(_) => "filament.op.integer.div",
            Self::Remainder(_) => "filament.op.integer.rem",
            Self::Modulo => "filament.op.integer.mod",
        }
    }
}
