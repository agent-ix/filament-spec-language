// SPDX-License-Identifier: AGPL-3.0-or-later
//! The fixed source-run scenario used by the existing outcome oracles.

use crate::temporal_fixture::{over, try_request, UNDEFINED_CLAUSE, UNDEFINED_PROFILE};
use fsl_replay_spine::spine::{ClauseRunRequest, ClauseRunSelection, TraceInput};
use ix_trace_rs::implements;

/// Run the canonical finite Undefined scenario over values 0, 1 and 2.
///
/// This operation takes no inputs. It retains the original source bytes,
/// package, clocks, accounting and limits and invokes the same private runner.
/// It grants no configurable checking mode or checker-evidence constructor.
#[implements("FR-059-AC-25")]
pub fn undefined_finite_kernel_report() -> Result<crate::spine::clause::ClauseRunReport, String> {
    use fsl_replay_spine::spine::clause_request::ClauseRunSourceExt as _;
    let request = undefined_finite_request()?;
    let unit = request.source.unit();
    let selections =
        crate::temporal_fixture::try_clock_selections(unit.identity, unit.path, unit.bytes)?;
    let modes = std::collections::BTreeMap::from([(
        "temporal_mod_undefined".to_owned(),
        filament_semantic_value::checking::CheckMode::Kernel,
    )]);
    crate::spine::clause::run_clause_with_function_modes(request, &selections, &modes)
        .map_err(|error| format!("finite Undefined source run refused: {error:?}"))
}

/// The one canonical request shared by the four existing upper oracles.
fn undefined_finite_request() -> Result<ClauseRunRequest, String> {
    try_request(
        UNDEFINED_PROFILE,
        UNDEFINED_CLAUSE,
        false,
        |labels| ClauseRunSelection::Temporal {
            name: "Undefined".to_owned(),
            trace: TraceInput::Finite(labels.to_vec()),
            over: over("c1"),
            ledger: None,
        },
        &[0, 1, 2],
    )
}
