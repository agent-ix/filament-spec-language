// SPDX-License-Identifier: AGPL-3.0-or-later

#[path = "counterpart/fixture.rs"]
mod fixture;
#[path = "counterpart/oracle.rs"]
mod oracle;

use fsl_bench::world::Model;
use serde_json::{json, Value};

const SEATS: usize = 9;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Counterpart {
    DieHard,
    LargerJugs,
    DiningPhilosophers,
}

#[derive(Clone, Copy)]
struct Jugs {
    small: u8,
    large: u8,
    target: u8,
}

impl Counterpart {
    pub(super) const ALL: [Self; 3] = [Self::DieHard, Self::LargerJugs, Self::DiningPhilosophers];

    pub(super) fn label(self) -> &'static str {
        match self {
            Self::DieHard => "die-hard",
            Self::LargerJugs => "die-hard-larger-jugs",
            Self::DiningPhilosophers => "dining-philosophers",
        }
    }

    pub(super) fn module_name(self) -> &'static str {
        match self {
            Self::DieHard | Self::LargerJugs => "DieHard",
            Self::DiningPhilosophers => "DiningPhilosophers",
        }
    }

    pub(super) fn module_source(self) -> &'static str {
        match self {
            Self::DieHard | Self::LargerJugs => {
                include_str!("../../../models/qsl-5123/DieHard.tla")
            }
            Self::DiningPhilosophers => {
                include_str!("../../../models/qsl-5123/DiningPhilosophers.tla")
            }
        }
    }

    pub(super) fn constants(self) -> String {
        match self.jugs() {
            Some(Jugs {
                small,
                large,
                target,
            }) => {
                format!(
                    "CONSTANTS SmallCapacity = {small} LargeCapacity = {large} Target = {target}\n"
                )
            }
            None => format!("CONSTANT N = {SEATS}\n"),
        }
    }

    pub(super) fn parameters(self) -> Value {
        match self.jugs() {
            Some(Jugs {
                small,
                large,
                target,
            }) => {
                json!({"small_capacity": small, "large_capacity": large, "large_target": target})
            }
            None => json!({"philosophers": SEATS}),
        }
    }

    pub(super) fn claim(self) -> &'static str {
        match self {
            Self::DieHard | Self::LargerJugs => "MeasureTarget",
            Self::DiningPhilosophers => "CircularWait",
        }
    }

    pub(super) fn model(self) -> Model {
        fixture::model(self)
    }

    fn jugs(self) -> Option<Jugs> {
        match self {
            Self::DieHard => Some(Jugs {
                small: 3,
                large: 5,
                target: 4,
            }),
            Self::LargerJugs => Some(Jugs {
                small: 7,
                large: 11,
                target: 6,
            }),
            Self::DiningPhilosophers => None,
        }
    }
}
