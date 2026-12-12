// SPDX-License-Identifier: AGPL-3.0-or-later
//! The run and emission requests the temporal tests share.

use fsl_replay_spine::spine::clause_request::ClauseRunSourceExt as _;
use super::*;

pub(in crate::spine::clause::tests) fn report(request: ClauseRunRequest) -> ClauseRunReport {
    let unit = request.source.unit();
    let temporal_selections = temporal_clock_selections(unit.identity, unit.path, unit.bytes);
    let mut modes = BTreeMap::new();
    for name in [
        "temporal_mod_undefined",
        "refusingCount",
        "InUnit",
        "InUnitAny",
    ] {
        let call = format!("{name}(");
        if request
            .source
            .unit()
            .bytes
            .windows(call.len())
            .any(|part| part == call.as_bytes())
        {
            modes.insert(
                name.to_owned(),
                filament_semantic_value::checking::CheckMode::Kernel,
            );
        }
    }
    if !modes.is_empty() {
        return super::super::super::run_clause_with_function_modes(
            request,
            &temporal_selections,
            &modes,
        )
        .expect("a well-formed request always reports");
    }
    fsl_replay_spine::spine::run_clause(crate::spine::clause::ClauseRun {
        temporal_selections: &temporal_selections,
        ..crate::spine::clause::ClauseRun::from(request)
    })
    .expect("a well-formed request always reports")
}

/// `package` emitted under `selections` through its original source operation.
pub(super) fn emit_original(
    package: &fsl_package::CheckedPackage,
    selections: &[fsl_package_base::TemporalClockSelection],
) -> Result<fsl_package_base::Emission, fsl_package_base::EmitRefusal> {
    let limits = fsl_package_base::EmitLimits::fixture();
    let request = fsl_package::EmitRequest::original(limits).selections(selections);
    fsl_package::emit(package, &request)
}
