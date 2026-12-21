// SPDX-License-Identifier: AGPL-3.0-or-later
//! Probability checker operations over the shared native timed fixture.

use crate::timed_world::World;

impl World {
    /// The checker subject's input matching [`Self::request`].
    pub(crate) fn subject_input(&self) -> fsl_replay::ProbabilitySubjectInput<'_> {
        let request = self.request();
        fsl_replay::ProbabilitySubjectInput {
            packages: request.packages,
            snapshots: request.snapshots,
            initial: request.initial,
            universes: request.universes,
            limits: request.limits,
        }
    }

    /// The checker subject of the world's checked package (the source
    /// route), built as [`Self::system`] is.
    pub(crate) fn checker(&self) -> fsl_replay::ProbabilityCheckSubject<'_> {
        fsl_replay::ProbabilityCheckSubject::from_checked(
            &self.package,
            self.subject_input(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
    }
}
