// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315's caller-selected bounds on temporal SMT query encoding.

use ix_trace_rs::implements;

use super::{Measure, Refusal, SmtEncodingRefusal};

/// The route-local allowance for an application's candidate expansion.
#[derive(Clone, Copy)]
pub(super) struct Candidates {
    pub(super) limit: u64,
}

/// Size limits for one temporal SMT query encoding (FR-315).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SmtEncodingLimits {
    /// The most declared state and monitor constants.
    pub max_constants: u64,
    /// The most applications in one transition.
    pub max_applications: u64,
    /// The most atoms in a monitor letter.
    pub max_monitor_atoms: u64,
    /// The most reachable monitor states.
    pub max_monitor_states: u64,
    /// The most candidates expanded for one application.
    pub max_candidates: u64,
    /// The most bytes in a printed query.
    pub max_script_bytes: u64,
}

impl Default for SmtEncodingLimits {
    fn default() -> Self {
        Self {
            max_constants: 1 << 20,
            max_applications: 1 << 16,
            max_monitor_atoms: 8,
            max_monitor_states: 64,
            max_candidates: 1 << 16,
            max_script_bytes: 1 << 28,
        }
    }
}

/// Preflight declarations without forming an overflowing position count.
#[implements("FR-315-AC-40", "FR-315-AC-44")]
pub(super) fn admit_constants(
    depth: u64,
    per_position: u64,
    limit: u64,
) -> Result<(), SmtEncodingRefusal> {
    let total = (u128::from(depth) + 1) * u128::from(per_position);
    if total > u128::from(limit) {
        return Err(Refusal::TooLarge {
            measure: Measure::Constants,
            value: u64::try_from(total).unwrap_or(u64::MAX),
            limit,
            setting: Measure::Constants.setting(),
        }
        .into());
    }
    Ok(())
}

/// A counted encoding phase may size its entire output before materializing
/// it. Report the first unpaid emission, even if the sizing pass found later
/// emissions too. Script bytes have their own sizing rule.
pub(super) fn encoding_stop(mut failure: SmtEncodingRefusal) -> SmtEncodingRefusal {
    if let SmtEncodingRefusal::Refused(Refusal::TooLarge {
        measure,
        value,
        limit,
        ..
    }) = &mut failure
    {
        *value = match measure {
            Measure::ScriptBytes => *value,
            _ => limit.saturating_add(1),
        };
    }
    failure
}
