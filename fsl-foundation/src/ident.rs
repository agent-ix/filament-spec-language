// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored names and references used at FSL crate boundaries.

use alloc::string::String;
use core::fmt;
use filament_exact::Identifier;
use serde::{Deserialize, Serialize};

/// One authored population name segment.
#[derive(Clone, Debug, Deserialize, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(transparent)]
pub struct PopulationName(String);

impl PopulationName {
    /// Read the exact text accepted by the existing decoder.
    pub fn decode(text: String) -> Self {
        Self(text)
    }

    /// The authored population text.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for PopulationName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// An authored population reference, `M::P`.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct PopulationRef {
    /// The model alias.
    pub model: Identifier,
    /// The population declaration name.
    pub population: Identifier,
}

impl fmt::Display for PopulationRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}::{}", self.model.as_str(), self.population.as_str())
    }
}
