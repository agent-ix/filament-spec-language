// SPDX-License-Identifier: AGPL-3.0-or-later
//! The catalog operator of a scalar operation. Planned for the spine crate
//! (QSL-4182); `scalar` re-exports it.

/// The catalog operator of a [`ScalarOperation`](super::ScalarOperation).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScalarOperator {
    /// `filament.op.integer.add`.
    Add,
    /// `filament.op.integer.sub`.
    Subtract,
    /// `filament.op.integer.mul`.
    Multiply,
    /// `filament.op.integer.negate`.
    Negate,
}

impl ScalarOperator {
    /// Every catalog operator, in declaration order.
    pub(crate) const ALL: [Self; 4] = [Self::Add, Self::Subtract, Self::Multiply, Self::Negate];

    /// The operation identity a checked application node of this operator
    /// carries.
    pub(crate) fn catalog_identity(self) -> &'static str {
        match self {
            Self::Add => "filament.op.integer.add",
            Self::Subtract => "filament.op.integer.sub",
            Self::Multiply => "filament.op.integer.mul",
            Self::Negate => "filament.op.integer.negate",
        }
    }
}
