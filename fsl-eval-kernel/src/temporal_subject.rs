// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pure admission predicates for temporal subject forms.

use filament_checked::model::temporal::CheckedTemporalClause;
use filament_exact::ValueType;
use ix_trace_rs::implements;

/// Whether a selected clause admits the monitor's record-sample subject mode.
#[implements("FR-283-AC-11", "FR-330-AC-17")]
pub fn samples_subject_admitted(
    clause: &CheckedTemporalClause,
    has_over_selector: bool,
) -> bool {
    !has_over_selector && !matches!(clause.over().1, ValueType::Reference(_))
}
