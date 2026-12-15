// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay outcome inputs and the source-selected temporal report.

use crate::temporal_fixture::temporal_clock_selections;
use fsl_replay_spine::spine::clause_request::ClauseRunSourceExt as _;

include!("replay_temporal_requests.rs");

#[derive(Clone, Copy)]
pub(crate) enum Unit {
    Bounded,
    Infinite,
    Undefined,
    Timestamped,
}

impl Unit {
    pub(crate) fn profile(self) -> &'static str {
        match self {
            Self::Bounded => BOUNDED_PROFILE,
            Self::Infinite => INFINITE_PROFILE,
            Self::Undefined => crate::temporal_fixture::UNDEFINED_PROFILE,
            Self::Timestamped => TIMESTAMPED_PROFILE,
        }
    }

    pub(crate) fn clauses(self) -> &'static str {
        match self {
            Self::Bounded => BOUNDED_CLAUSES,
            Self::Infinite => INFINITE_CLAUSES,
            Self::Undefined => crate::temporal_fixture::UNDEFINED_CLAUSE,
            Self::Timestamped => TIMESTAMPED_CLAUSES,
        }
    }
}

pub(crate) fn request(
    unit: Unit,
    selection: impl FnOnce(&[DocumentRef]) -> ClauseRunSelection,
    values: &[i64],
) -> ClauseRunRequest {
    crate::temporal_fixture::request_from_source(
        unit.profile(),
        unit.clauses(),
        false,
        selection,
        values,
    )
}

pub(crate) fn report(request: ClauseRunRequest) -> ClauseRunReport {
    let unit = request.source.unit();
    let selections = temporal_clock_selections(unit.identity, unit.path, unit.bytes);
    report_with_selections(request, &selections)
}
