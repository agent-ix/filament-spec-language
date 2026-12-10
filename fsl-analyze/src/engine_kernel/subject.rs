// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's plain-data subject of a producer's model subject, and the
//! allowance an engine run takes when its caller supplies none (ADR-040 D-1).

use filament_exact::{Cancel, ScalarLimits};
use fsl_foundation::budget::Budget;
use fsl_foundation::{Setting, SettingLimits};
use ix_trace_rs::implements;

/// [`checked_subject`] of a producer's model `subject`, with its proof bounds.
pub fn checked_model_subject<'a>(
    subject: &fsl_eval::model_subject::ModelSubject<'a>,
) -> Option<fsl_replay::CheckedSubject<'a>> {
    fsl_replay::checked_subject(&subject.simulation, subject.proof_bounds.clone())
}

/// No caller settings: every setting stands at its published default.
struct Published;

impl SettingLimits for Published {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        Vec::new()
    }

    fn set_bound(&mut self, _: Setting, _: u64) -> bool {
        false
    }
}

/// One analysis item's allowance under no caller bound, polling `cancel`.
#[implements("FR-255-AC-49")]
pub(crate) fn published_item_budget(accounting: ScalarLimits, cancel: &Cancel) -> Budget {
    Budget::from_settings(&Published, accounting, cancel)
}
