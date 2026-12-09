// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures of the zone_dense tests that other binaries use. A binary that does not hold those tests loads this file as `crate::zone_dense`.

use crate::timed_world::ident;
use crate::timed_world::symmetric_document;
use crate::timed_world::world_armed;
use crate::timed_world::World;
use crate::timed_world::DENSE;
use crate::timed_world::PACKAGE;
use crate::zone_search::INFINITE;
use filament_checked::key::DeclarationKey;
use fsl_route::reductions::Reductions;
use fsl_route::reductions::SymmetryDeclaration;

/// The population of [`timers`].
pub(crate) fn calls() -> DeclarationKey {
    DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident("calls"),
    }
}

/// A temporal profile and the header that reads a claim under it.
pub(crate) type ClaimHeader = (&'static str, &'static str);

/// A claim over `model-steps`, which reads no timed interval.
pub(crate) const STEPS: ClaimHeader = (
    INFINITE,
    "using inf over (t: M::Call) clock \"model-steps\"",
);

/// FR-430-AC-3's latching `Timer` pair, whose both-armed state is terminal,
/// with the model text `terminal` (a `terminal` declaration, or none)
/// (FR-411-AC-5).
pub(crate) fn latching_timers(terminal: &str) -> World {
    timers_declaring(
        true,
        "always holds(not t.inflight)",
        &["t1", "t2"],
        &[],
        terminal,
        STEPS,
    )
}

/// [`timers_over`] with the extra model text `terminal`.
pub(crate) fn timers_declaring(
    latching: bool,
    body: &str,
    keys: &[&str],
    armed: &[&str],
    terminal: &str,
    (profile, header): ClaimHeader,
) -> World {
    let arm: (&str, &[&str]) = ("arm", &["inflight", "x"]);
    let both = [arm, ("disarm", &["inflight", "x"])];
    let operations: &[(&str, &[&str])] = if latching { &both[..1] } else { &both };
    let disarm = if latching {
        ""
    } else {
        "pre Disarm using v on M::Call::disarm { self.inflight and self.x >= 1 ms }\n\
         post Disarmed using v on M::Call::disarm { not self.inflight and self.x = 0 ms }\n"
    };
    world_armed(
        &symmetric_document(&["x"], operations),
        profile,
        &format!(
            "{DENSE}\
             pre Arm using v on M::Call::arm {{ not self.inflight and self.x >= 1 ms }}\n\
             post Armed using v on M::Call::arm {{ self.inflight and self.x = 0 ms }}\n\
             {disarm}\
             {terminal}\
             temporal Unarmed {header} on origin {{ {body} }}\n"
        ),
        keys,
        armed,
    )
}

/// The symmetry `[[t1, t2]]` over [`calls`].
pub(crate) fn swap() -> Reductions {
    Reductions {
        symmetry: vec![SymmetryDeclaration {
            population: calls(),
            classes: vec![vec!["t1".to_owned(), "t2".to_owned()]],
        }],
        ..Reductions::default()
    }
}
