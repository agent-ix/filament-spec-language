// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real source preparation for private checker tests. Only the producer
//! binding is fixed here. The caller supplies its original inputs and limits.

use filament_exact::Cancel;
use fsl_foundation::diagnostic::Staged;
use fsl_package::UseEmissionBudget;

use super::{
    CheckSubject, CheckedUnit, CompileRefusal, EmittedUnit, FrontEndFailure, PackageEmissionLimits,
    ParsedUnitSource, RequestClocks, TemporalClockSelection, UnitCheckOptions,
};

/// Check and link one parsed unit under the same source-use owner.
pub fn fixture_check(
    subject: CheckSubject<'_>,
    options: UnitCheckOptions<'_>,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    super::check::<UseEmissionBudget>(subject, options)
}

/// Use the compiler's protocol continuation mode with no function-mode override.
pub fn fixture_continuation(
    subject: CheckSubject<'_>,
    options: UnitCheckOptions<'_>,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    super::check_for_continuation::<UseEmissionBudget>(subject, options, None)
}

/// Resolve the request's actual clock selections against its checked declarations.
pub fn fixture_selections(
    clocks: &RequestClocks,
    checked: &CheckedUnit,
    parsed: &[&ParsedUnitSource],
) -> Result<Vec<TemporalClockSelection>, Box<CompileRefusal>> {
    super::request_package_selections::<UseEmissionBudget>(clocks, checked, parsed)
}

/// Run the production E4 operation with the supplied selections and allowance.
pub fn fixture_package(
    checked: &CheckedUnit,
    selections: &[TemporalClockSelection],
    limits: PackageEmissionLimits,
    cancel: &Cancel,
) -> Result<Staged<EmittedUnit>, FrontEndFailure> {
    super::package_with_temporal_selections::<UseEmissionBudget>(
        checked, selections, limits, cancel,
    )
}
