// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-208 meaning-to-binder dispatch for the model intake reader.

use std::collections::HashMap;

use serde_json::Value;

use filament_exact::{Bounds, StorageBudget};

use super::domain_package::DomainPackageRecord;
use super::intake::{meaning, PendingFrame, ReadFailure};
use super::normalize::Refusals;

/// Shared inputs for a meaning-specific binder. Every binder receives the
/// same admitted occurrence, package-wide meaning index, output records and
/// pending operation frames.
pub(super) struct MeaningBindingContext<'a, 'm> {
    pub(super) package: &'a str,
    pub(super) type_value: &'a Value,
    pub(super) node: &'a str,
    pub(super) at: &'a str,
    pub(super) meanings_by_node: &'a HashMap<&'m str, &'m str>,
    /// The unbounded `Rational` value types of the document (FR-505).
    pub(super) unbounded_rationals: &'a std::collections::BTreeSet<String>,
    /// The `shape` of the type's own construct, when it declares one.
    pub(super) construct_shape: Option<&'a str>,
    pub(super) records: &'a mut Vec<DomainPackageRecord>,
    pub(super) pending: &'a mut Vec<PendingFrame>,
    /// The caller's bounds for every kernel value the binder reads.
    pub(super) bounds: &'a Bounds,
    /// The caller's storage owner for every kernel value the binder retains.
    pub(super) storage: &'a StorageBudget,
}

/// Route the FR-208 meanings with dedicated binder modules. `None` leaves
/// other meanings to the existing reader dispatch; every returned refusal
/// retains the binder's typed intake result.
#[ix_trace_rs::string_edge]
pub(super) fn bind(
    meaning_id: &str,
    context: &mut MeaningBindingContext<'_, '_>,
) -> Option<Result<(), ReadFailure<Refusals>>> {
    Some(match meaning_id {
        meaning::RECORD_VALUE_TYPE => super::record_value::bind(context).map_err(ReadFailure::from),
        meaning::EVENT_TYPE => super::event::bind(context).map_err(ReadFailure::from),
        meaning::STATE_MACHINE => super::state_machine::bind(context).map_err(ReadFailure::from),
        meaning::PROCESS => super::process::bind(context).map_err(ReadFailure::from),
        meaning::PERSISTENCE_INTERFACE => {
            super::persistence_interface::bind(context).map_err(ReadFailure::from)
        }
        meaning::NAMESPACE => super::namespace::bind(context).map_err(ReadFailure::from),
        meaning::VARIANT_TYPE => super::variant_type::bind(context).map_err(ReadFailure::from),
        meaning::TUPLE_VALUE_TYPE => {
            super::tuple_value_type::bind(context).map_err(ReadFailure::from)
        }
        _ => return None,
    })
}
