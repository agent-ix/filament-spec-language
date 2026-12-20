// SPDX-License-Identifier: AGPL-3.0-or-later
//! The request's clock-selection data, before spine checks it against a
//! parsed or checked package.

use std::collections::BTreeMap;

use filament_contract_model::ClockConfiguration;

/// FR-640: the clock configurations a request supplies, by clock name.
/// Member order is not kept: two selections with equal members are equal.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct RequestClocks {
    pub(crate) members: BTreeMap<String, ClockConfiguration>,
    pub(crate) dependency_members: BTreeMap<String, ClockConfiguration>,
    pub(crate) program_source: Option<(String, String)>,
}

impl RequestClocks {
    /// The selection of `members`, each a clock name and its configuration,
    /// or the first member whose name is empty or whose configuration is
    /// not well formed (an empty, oversized or noncanonical member, a
    /// non-positive `period`, a non-reduced rational).
    pub fn new(members: BTreeMap<String, ClockConfiguration>) -> Result<Self, InvalidClock> {
        for (name, clock) in &members {
            let field = if name.is_empty() {
                Some("name")
            } else {
                fsl_package_base::clock_configuration_invalid_field(clock)
            };
            if let Some(field) = field {
                return Err(InvalidClock {
                    clock: name.clone(),
                    field,
                });
            }
        }
        Ok(Self {
            dependency_members: members.clone(),
            members,
            program_source: None,
        })
    }

    /// The separate clock namespaces recorded by a proving package. Program
    /// rows serve only its source (`program_source`, an authority and an
    /// identity); dependency rows serve library sources. [`Self::get`] and
    /// [`Self::iter`] read the program rows.
    ///
    /// # Errors
    ///
    /// The first [`InvalidClock`] among the program rows, then the dependency
    /// rows.
    pub fn for_replay(
        program_source: (String, String),
        program: BTreeMap<String, ClockConfiguration>,
        dependencies: BTreeMap<String, ClockConfiguration>,
    ) -> Result<Self, InvalidClock> {
        let program = Self::new(program)?;
        let dependencies = Self::new(dependencies)?;
        Ok(Self {
            members: program.members,
            dependency_members: dependencies.members,
            program_source: Some(program_source),
        })
    }

    /// Whether the request supplied no member.
    pub fn is_empty(&self) -> bool {
        self.members.is_empty() && self.dependency_members.is_empty()
    }

    /// The configuration supplied for the clock `name`.
    pub fn get(&self, name: &str) -> Option<&ClockConfiguration> {
        self.members.get(name)
    }

    /// The named clock configurations in request order.
    pub fn iter(&self) -> impl Iterator<Item = (&str, &ClockConfiguration)> {
        self.members
            .iter()
            .map(|(name, clock)| (name.as_str(), clock))
    }
}

/// A `clocks` member that is not a well-formed clock configuration.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("clocks member {clock:?} has an invalid {field}")]
pub struct InvalidClock {
    /// The member's clock name.
    pub clock: String,
    /// The configuration member at fault, or `name` for an empty name.
    pub field: &'static str,
}

#[doc(hidden)]
pub trait RequestClocksExt {
    fn program_source(&self) -> Option<&(String, String)>;
    fn members(&self) -> &BTreeMap<String, ClockConfiguration>;
    fn dependency_members(&self) -> &BTreeMap<String, ClockConfiguration>;
}
impl RequestClocksExt for RequestClocks {
    fn program_source(&self) -> Option<&(String, String)> {
        self.program_source.as_ref()
    }
    fn members(&self) -> &BTreeMap<String, ClockConfiguration> {
        &self.members
    }
    fn dependency_members(&self) -> &BTreeMap<String, ClockConfiguration> {
        &self.dependency_members
    }
}
