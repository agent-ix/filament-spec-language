// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
use fsl_package_read::reference_catalog::ReferenceCatalog;
#[cfg(test)]
#[path = "../../../fsl-replay-spine/src/spine/carrier_fixture.rs"]
pub(crate) mod reference_codec_tests;
#[cfg(test)]
#[path = "../../../fsl-replay-spine/src/spine/composition_fixture.rs"]
mod composition_fixture;
#[cfg(test)]
pub(crate) use composition_fixture::{compose, ComposedUnit};
#[cfg(test)]
pub(crate) use fsl_replay_spine::spine::call::{run_compiled, CallSources};

pub(crate) use fsl_replay_spine::spine::*;
pub(crate) use fsl_replay_base::limits::spine_limits::ExternalPackageBytes;
pub(crate) use fsl_replay_spine::spine::{lifecycle::{parse_for_continuation,check_for_continuation,check_units_controlled,CheckControls},native_result::temporal::undefined_cause};
