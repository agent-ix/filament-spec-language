// SPDX-License-Identifier: AGPL-3.0-or-later
//! Probability checker operations over the shared native timed fixture.

use crate::timed_world::World;

impl World {
    /// The checker subject's input matching [`Self::request`].
    pub(crate) fn subject_input(&self) -> fsl_replay::ProbabilitySubjectInput<'_> {
        let request = self.request();
        fsl_replay::ProbabilitySubjectInput {
            packages: request.packages,
            normalization: request.normalization,
            snapshots: request.snapshots,
            initial: request.initial,
            universes: request.universes,
            observation: request.observation,
            expansion: request.expansion,
            meter: request.meter,
            emit: request.emit,
        }
    }

    /// The checker subject of the world's checked package (the source
    /// route), built as [`Self::system`] is.
    pub(crate) fn checker(&self) -> fsl_replay::ProbabilityCheckSubject<'_> {
        fsl_replay::ProbabilityCheckSubject::from_checked(
            &self.package,
            self.subject_input(),
            &filament_exact::Cancel::new(),
        )
        .expect("the subject admits")
    }
}
