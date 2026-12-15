// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay outcome inputs and the source-selected temporal report.

use crate::temporal_fixture::temporal_clock_selections;
use fsl_replay_spine::spine::clause_request::ClauseRunSourceExt as _;

include!("replay_temporal_inputs.rs");

pub(crate) fn report(request: ClauseRunRequest) -> ClauseRunReport {
    let unit = request.source.unit();
    let selections = temporal_clock_selections(unit.identity, unit.path, unit.bytes);
    report_with_selections(request, &selections)
}
