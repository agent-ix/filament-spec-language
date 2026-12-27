// SPDX-License-Identifier: AGPL-3.0-or-later

/// An exact proof technique a backend declares in its FSpec FR-349 manifest.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ObligationForm {
    /// An unbounded-collection quantification obligation (FR-346).
    Quantification,
    /// An induction obligation (FR-347).
    Induction,
    /// A composition obligation (FR-348).
    Composition,
    /// An obligation over mathematical integers (FR-147).
    MathematicalInteger,
}

impl ObligationForm {
    const ALL: [Self; 4] = [
        Self::Composition,
        Self::Induction,
        Self::MathematicalInteger,
        Self::Quantification,
    ];

    /// The exact FR-331 `obligation_forms` label.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Quantification => "unbounded-quantification",
            Self::Induction => "induction",
            Self::Composition => "compositional-discharge",
            Self::MathematicalInteger => "mathematical-integers",
        }
    }

    /// Read one exact FR-331 `obligation_forms` label.
    pub fn from_wire(label: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|form| form.as_str() == label)
    }
}

impl serde::Serialize for ObligationForm {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.as_str())
    }
}
