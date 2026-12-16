// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-531: compact refusals and allocation precharges for selected row adapters.

use filament_contract_model::{
    CheckedNodeId, CheckedNodeOwner, CheckedNodePathSegment, CheckedSourceMapEntry,
    NativeJoinBudget, NativeJoinChargeKind, NativeJoinDeniedCharge, NativeJoinLocus,
    NativeJoinLocusSource,
};
use filament_exact::{EffectiveId, EnumShape, Integer, UnitId, ValueType};
use ix_trace_rs::implements;

use crate::SelectedSourceCollectionRow;

/// Stable conditions returned by selected-row materialization.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeRowErrorCode {
    /// The caller's original work allowance was exhausted.
    WorkLimit,
    /// The caller's original logical-storage allowance was exhausted.
    StorageLimit,
    /// The emission does not retain exactly one member for each enum variant.
    IncompleteEnum,
}

impl NativeRowErrorCode {
    /// Stable spelling of this condition.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::WorkLimit => "native-row-work-limit",
            Self::StorageLimit => "native-row-storage-limit",
            Self::IncompleteEnum => "native-row-incomplete-enum",
        }
    }

    /// Every condition, in catalog order.
    #[must_use]
    pub fn all() -> &'static [Self] {
        &[Self::WorkLimit, Self::StorageLimit, Self::IncompleteEnum]
    }

    /// Decode an exact stable condition spelling.
    #[must_use]
    #[ix_trace_rs::string_edge]
    pub fn from_code(code: &str) -> Option<Self> {
        Self::all()
            .iter()
            .copied()
            .find(|item| item.as_str() == code)
    }
}

/// A fixed-size selected-row refusal, requiring no diagnostic allocation.
///
/// Budget refusals retain the original owner charge and non-owning locus. The
/// envelope deliberately owns no message, node or context map: it must remain
/// returnable when the caller has no storage allowance.
#[derive(Clone, Copy, Eq, PartialEq, thiserror::Error)]
#[error("native selected row refused: {code:?} at {locus:?}")]
pub struct NativeRowError {
    code: NativeRowErrorCode,
    // Keep all denial bits without imposing u128's alignment on the carrier.
    amount: [u64; 2],
    locus: Option<NativeJoinLocus>,
    configured_bound: u64,
}

impl core::fmt::Debug for NativeRowError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("NativeRowError")
            .field("code", &self.code)
            .field("denied", &self.denied())
            .field("locus", &self.locus)
            .field("configured_bound", &self.configured_bound())
            .finish()
    }
}

/// Convert one selected source collection row to the corresponding contract
/// model row, charging the caller's shared native-join budget before cloning.
///
/// The conversion preserves a map's original key node and charges the
/// structural node, base node, optional key, element node, and value type in
/// that order. The caller supplies the locus for this selected row.
///
/// # Errors
///
/// Returns the original budget denial if the budget was already exhausted or
/// if any charge for this row cannot be admitted.
#[implements("FR-531-AC-30")]
pub fn selected_source_collection_row_to_ir(
    row: &SelectedSourceCollectionRow,
    budget: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
) -> Result<filament_contract_model::SelectedSourceCollectionRow, NativeRowError> {
    // Convert this already-selected collection row to IR's native row type.
    // Other retained collections in the emission are neither inspected nor
    // materialized. A map retains its original key before its value node.
    start(budget, locus.form)?;
    work(budget, locus, 1)?;
    let (structural_node, base_node, key_node, element_node, row_value_type) =
        crate::internal::source_collection_fields(row);
    node(budget, locus, structural_node)?;
    node(budget, locus, base_node)?;
    if let Some(key) = key_node {
        node(budget, locus, key)?;
    }
    node(budget, locus, element_node)?;
    value_type(budget, locus, row_value_type)?;
    Ok(filament_contract_model::SelectedSourceCollectionRow {
        structural_node: structural_node.clone(),
        base_node: base_node.clone(),
        key_node: key_node.cloned(),
        element_node: element_node.clone(),
        value_type: row_value_type.clone(),
    })
}

impl NativeRowError {
    /// Retain an actual denial from its original allowance, without allocating.
    #[must_use]
    pub fn from_budget(budget: &NativeJoinBudget) -> Option<Self> {
        budget
            .first_unpaid()
            .map(|denied| Self::exhausted(denied, budget))
    }

    /// Stable typed condition.
    #[must_use]
    pub fn code(self) -> NativeRowErrorCode {
        self.code
    }

    /// The owner's original first unpaid resource and attempted amount.
    #[must_use]
    pub fn denied(self) -> Option<NativeJoinDeniedCharge> {
        let kind = match self.code {
            NativeRowErrorCode::WorkLimit => NativeJoinChargeKind::Work,
            NativeRowErrorCode::StorageLimit => NativeJoinChargeKind::Storage,
            NativeRowErrorCode::IncompleteEnum => return None,
        };
        Some(NativeJoinDeniedCharge {
            kind,
            amount: u128::from(self.amount[0]) | (u128::from(self.amount[1]) << 64),
        })
    }

    /// The owner's original non-owning denial locus.
    #[must_use]
    pub fn locus(self) -> Option<NativeJoinLocus> {
        self.locus
    }

    /// Original configured ceiling for the owner's denied resource.
    #[must_use]
    pub fn configured_bound(self) -> Option<u64> {
        match self.code {
            NativeRowErrorCode::WorkLimit | NativeRowErrorCode::StorageLimit => {
                Some(self.configured_bound)
            }
            NativeRowErrorCode::IncompleteEnum => None,
        }
    }

    #[doc(hidden)]
    pub fn exhausted(denied: NativeJoinDeniedCharge, budget: &NativeJoinBudget) -> Self {
        Self {
            code: match denied.kind {
                NativeJoinChargeKind::Work => NativeRowErrorCode::WorkLimit,
                NativeJoinChargeKind::Storage => NativeRowErrorCode::StorageLimit,
            },
            amount: [denied.amount as u64, (denied.amount >> 64) as u64],
            locus: budget.first_unpaid_locus(),
            configured_bound: match denied.kind {
                NativeJoinChargeKind::Work => budget.work_limit(),
                NativeJoinChargeKind::Storage => budget.storage_limit(),
            },
        }
    }

    #[doc(hidden)]
    pub fn incomplete_enum(locus: NativeJoinLocus) -> Self {
        Self {
            code: NativeRowErrorCode::IncompleteEnum,
            amount: [0; 2],
            locus: Some(locus),
            configured_bound: 0,
        }
    }
}

/// Continue an unrefused caller phase without reconstructing its allowance.
#[doc(hidden)]
pub fn start(
    budget: &mut NativeJoinBudget,
    form: &'static str,
) -> Result<NativeJoinLocus, NativeRowError> {
    if let Some(denied) = budget.first_unpaid() {
        return Err(NativeRowError::exhausted(denied, budget));
    }
    budget.resume();
    Ok(NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form,
    })
}

#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn work<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    amount: u128,
) -> Result<(), B::Error> {
    charge(budget, locus, NativeJoinChargeKind::Work, amount)
}

/// The existing row-copy schedule borrows its caller's admission capability.
/// Implementations retain their original typed stop and create no allowance.
pub trait NativeRowFunding {
    /// The original caller's failure.
    type Error;
    /// Admit the actual next row operation before it is performed.
    fn row_charge(
        &mut self,
        locus: NativeJoinLocus,
        kind: NativeJoinChargeKind,
        amount: u128,
    ) -> Result<(), Self::Error>;
}

impl<B: NativeRowFunding + ?Sized> NativeRowFunding for &mut B {
    type Error = B::Error;

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn row_charge(
        &mut self,
        locus: NativeJoinLocus,
        kind: NativeJoinChargeKind,
        amount: u128,
    ) -> Result<(), Self::Error> {
        (**self).row_charge(locus, kind, amount)
    }
}

impl NativeRowFunding for NativeJoinBudget {
    type Error = NativeRowError;

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn row_charge(
        &mut self,
        locus: NativeJoinLocus,
        kind: NativeJoinChargeKind,
        amount: u128,
    ) -> Result<(), Self::Error> {
        self.accounted_charge(kind, amount, locus)
            .map_err(|denied| NativeRowError::exhausted(denied, self))
    }
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn charge<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    kind: NativeJoinChargeKind,
    amount: u128,
) -> Result<(), B::Error> {
    budget.row_charge(locus, kind, amount)
}

/// Logical ownership is one container plus its initialized entries; copied text
/// and numeric payload bytes are charged separately. Shared handles are charged
/// in their containing row, and borrowed inspections own no additional storage.
#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn items<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    count: usize,
) -> Result<(), B::Error> {
    if count != 0 {
        charge(
            budget,
            locus,
            NativeJoinChargeKind::Storage,
            1_u128.saturating_add(count as u128),
        )?;
    }
    Ok(())
}

#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn text<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    value: &str,
) -> Result<(), B::Error> {
    text_length(budget, locus, value.len())
}

/// The same owned-text schedule before an original formatting constructor.
#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn text_length<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    length: usize,
) -> Result<(), B::Error> {
    work(budget, locus, (length as u128).saturating_add(1))?;
    if length != 0 {
        charge(
            budget,
            locus,
            NativeJoinChargeKind::Storage,
            1_u128.saturating_add(length as u128),
        )?;
    }
    Ok(())
}

#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn node<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    value: &CheckedNodeId,
) -> Result<(), B::Error> {
    text(budget, locus, &value.package)?;
    items(budget, locus, value.path.len())?;
    for segment in &value.path {
        work(budget, locus, 1)?;
        match segment {
            CheckedNodePathSegment::Name(value) => text(budget, locus, value)?,
            CheckedNodePathSegment::Dependency { package, .. } => text(budget, locus, package)?,
            CheckedNodePathSegment::Node(_)
            | CheckedNodePathSegment::Index(_)
            | CheckedNodePathSegment::Operand(_) => {}
        }
    }
    Ok(())
}

#[implements("FSpec-FR-322-AC-666")]
#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn source_map<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    value: &CheckedSourceMapEntry,
) -> Result<(), B::Error> {
    node(budget, locus, &value.node_id)?;
    items(budget, locus, value.regions.len())?;
    for region in &value.regions {
        text(budget, locus, &region.source.authority)?;
        text(budget, locus, &region.source.identity)?;
    }
    if let Some(intervals) = &value.temporal_intervals {
        items(budget, locus, intervals.len())?;
        for interval in intervals {
            work(budget, locus, 1)?;
            for region in [&interval.operator_region, &interval.region] {
                text(budget, locus, &region.source.authority)?;
                text(budget, locus, &region.source.identity)?;
            }
        }
    }
    Ok(())
}

#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn owner<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    value: &CheckedNodeOwner,
) -> Result<(), B::Error> {
    match value {
        CheckedNodeOwner::Source {
            authority,
            identity,
        } => {
            text(budget, locus, authority)?;
            text(budget, locus, identity)
        }
        CheckedNodeOwner::Model { identity, node } => {
            text(budget, locus, identity)?;
            text(budget, locus, node)
        }
        CheckedNodeOwner::ModelRoot { identity } => text(budget, locus, identity),
    }
}

#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn enum_shape<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    value: &EnumShape,
) -> Result<(), B::Error> {
    let count = value.variants().count();
    items(budget, locus, count)?;
    for variant in value.variants() {
        text(budget, locus, variant.case())?;
    }
    Ok(())
}

#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn texts<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    values: &[Box<str>],
) -> Result<(), B::Error> {
    items(budget, locus, values.len())?;
    for value in values {
        text(budget, locus, value)?;
    }
    Ok(())
}

#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn source_unit<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    value: &filament_contract_model::SelectedSourceUnitRow,
) -> Result<(), B::Error> {
    node(budget, locus, &value.structural_node)?;
    text(budget, locus, &value.source_authority)?;
    text(budget, locus, &value.source_identity)?;
    texts(budget, locus, &value.qualified_declaration)?;
    unit(budget, locus, &value.unit_id)
}

#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn enum_declaration<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    value: &filament_contract_model::SelectedEnumDeclarationRow,
) -> Result<(), B::Error> {
    node(budget, locus, &value.structural_node)?;
    text(budget, locus, &value.source_authority)?;
    text(budget, locus, &value.source_identity)?;
    texts(budget, locus, &value.qualified_declaration)?;
    enum_shape(budget, locus, &value.shape)
}

#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn enum_member<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    value: &filament_contract_model::SelectedEnumMemberRow,
) -> Result<(), B::Error> {
    node(budget, locus, &value.structural_node)?;
    node(budget, locus, &value.declaration_node)?;
    text(budget, locus, &value.source_authority)?;
    text(budget, locus, &value.source_identity)?;
    texts(budget, locus, &value.declaration_qualified_name)?;
    text(budget, locus, &value.case)?;
    text(budget, locus, value.variant.case())
}

#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn integer<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    value: &Integer,
) -> Result<(), B::Error> {
    work(budget, locus, 1)?;
    let footprint = value.copy_footprint();
    if footprint.bytes != 0 {
        charge(
            budget,
            locus,
            NativeJoinChargeKind::Storage,
            1_u128.saturating_add(footprint.bytes as u128),
        )?;
    }
    Ok(())
}

#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn unit<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    value: &UnitId,
) -> Result<(), B::Error> {
    match value {
        UnitId::Declared(_) => work(budget, locus, 1),
        UnitId::Compound(terms) => {
            items(budget, locus, terms.len())?;
            for (_, exponent) in terms.iter() {
                integer(budget, locus, exponent)?;
            }
            Ok(())
        }
    }
}

/// The existing effective-identity owned-copy schedule.
#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn effective<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    value: &EffectiveId,
) -> Result<(), B::Error> {
    items(budget, locus, value.owner_chain().len())?;
    for original in value.owner_chain() {
        text(budget, locus, original.package())?;
        text(budget, locus, original.node())?;
    }
    Ok(())
}

#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn value_type<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    value: &ValueType,
) -> Result<(), B::Error> {
    work(budget, locus, 1)?;
    match value {
        ValueType::Int(value) => {
            integer(budget, locus, value.lower())?;
            integer(budget, locus, value.upper())
        }
        ValueType::Rational(value) => {
            for interval in [value.numerator(), value.denominator()] {
                integer(budget, locus, interval.lower())?;
                integer(budget, locus, interval.upper())?;
            }
            Ok(())
        }
        ValueType::Decimal(value) => {
            integer(budget, locus, value.lower())?;
            integer(budget, locus, value.upper())
        }
        ValueType::Quantity(value) => unit(budget, locus, value),
        ValueType::Enum(value) => enum_shape(budget, locus, value),
        ValueType::Reference(value) => effective(budget, locus, value),
        // These payloads are shared through Arc or contain only inline data.
        // Cloning does not traverse or copy the nested value type.
        ValueType::Option(_)
        | ValueType::Collection(_)
        | ValueType::Map(_)
        | ValueType::CarriedQuantity(_)
        | ValueType::BoundedQuantity(_)
        | ValueType::Boolean
        | ValueType::Integer
        | ValueType::Float(_)
        | ValueType::Text(_)
        | ValueType::String
        | ValueType::Uuid
        | ValueType::Timestamp
        | ValueType::Bytes
        | ValueType::JsonObject
        | ValueType::Composite(_)
        // The kernel's clock-place reference holds its text in its own value,
        // not in the type: nothing to charge here.
        | ValueType::ClockReference
        | ValueType::Population(_) => Ok(()),
    }
}

#[cfg(test)]
mod integer_budget_tests {
    use super::*;
    use ix_trace_rs::trace;

    const LOCUS: NativeJoinLocus = NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::AdapterRow(1),
        form: "equality_fact_row",
    };

    #[trace("TC-1331", "FR-531-AC-29")]
    #[test]
    fn signed_integer_boundaries_charge_the_owned_storage_their_copy_actually_allocates() {
        let _ = allocation_counter::measure(|| {});
        for spelling in [
            "170141183460469231731687303715884105727",
            "-170141183460469231731687303715884105728",
            "170141183460469231731687303715884105728",
            "-170141183460469231731687303715884105729",
            "340282366920938463463374607431768211457",
            "-340282366920938463463374607431768211457",
        ] {
            let value: Integer = spelling.parse().expect("exact signed boundary");
            let cold = value.try_clone().expect("cold owned digits");
            for value in [value, cold] {
                let footprint = value.copy_footprint();
                let mut budget = NativeJoinBudget::new(1_000_000, 1_000_000);
                start(&mut budget, LOCUS.form).expect("fresh phase");
                integer(&mut budget, LOCUS, &value).expect("copy precharge");
                let mut copied = None;
                let allocations = allocation_counter::measure(|| copied = Some(value.clone()));
                assert_eq!(copied.expect("real owned copy"), value);
                assert_eq!(
                    allocations.bytes_total as u128, footprint.bytes as u128,
                    "actual copy payload agrees with owner footprint"
                );
                let expected_storage = if allocations.count_total == 0 {
                    0
                } else {
                    1 + allocations.bytes_total as u128
                };
                assert_eq!(
                    u128::from(budget.consumed().storage),
                    expected_storage,
                    "charge the actual owned buffer and payload at {spelling}"
                );
            }
        }
    }

    #[trace("TC-1331", "FR-531-AC-29")]
    #[test]
    fn cold_fallibly_copied_integer_refuses_storage_without_warming_or_allocating() {
        let original: Integer = "680564733841876926926749214863536422912".parse().unwrap();
        // Exact's fallible copy deliberately returns uncached owned digits.
        // No comparison, formatting, sizing or ample-budget visit touches it.
        let cold = original.try_clone().expect("real fallible owner copy");
        let mut budget = NativeJoinBudget::new(1_000_000, 0);
        start(&mut budget, LOCUS.form).expect("fresh phase");
        let _ = allocation_counter::measure(|| {});
        let mut result = None;
        let allocations = allocation_counter::measure(|| {
            result = Some(integer(&mut budget, LOCUS, &cold));
        });
        let refusal = result
            .expect("preflight ran")
            .expect_err("owned storage is unavailable");
        assert_eq!(
            allocations.count_total, 0,
            "even footprint inspection must not allocate before storage admission"
        );
        assert_eq!(refusal.code(), NativeRowErrorCode::StorageLimit);
        assert_eq!(refusal.locus(), Some(LOCUS));
        assert_eq!(budget.consumed().storage, 0);
        assert_eq!(refusal.denied(), budget.first_unpaid());
    }
}

#[cfg(test)]
mod identity_integer_budget_tests {
    use super::*;
    use ix_trace_rs::trace;

    const LOCUS: NativeJoinLocus = NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "identity_integer_copy",
    };

    #[test]
    #[trace("TC-1331", "FR-531-AC-33")]
    fn cold_signed_integer_copies_pay_the_exact_owned_buffer_before_copying() {
        let _ = allocation_counter::measure(|| {});
        for spelling in [
            "-170141183460469231731687303715884105728",
            "170141183460469231731687303715884105728",
            "-170141183460469231731687303715884105729",
            "340282366920938463463374607431768211457",
            "-340282366920938463463374607431768211457",
        ] {
            let original: Integer = spelling.parse().expect("valid exact integer");
            let cold = original.try_clone().expect("owner-produced cold digits");
            let mut budget = NativeJoinBudget::new(1_000_000, 1_000_000);
            let mut copy = None;
            let observed = allocation_counter::measure(|| {
                integer(&mut budget, LOCUS, &cold).expect("actual payload precharged");
                copy = Some(cold.clone());
            });
            assert_eq!(copy.expect("owned copy"), original);
            let expected = if observed.count_total == 0 {
                0
            } else {
                1 + observed.bytes_total
            };
            assert_eq!(budget.consumed().storage, expected);
            assert_eq!(
                observed.bytes_total as usize,
                original.copy_footprint().bytes
            );
            let cold = original.try_clone().expect("fresh cold control");
            let mut zero = NativeJoinBudget::new(1_000_000, 0);
            let mut refusal = None;
            let observed =
                allocation_counter::measure(|| refusal = Some(integer(&mut zero, LOCUS, &cold)));
            if expected == 0 {
                refusal
                    .expect("call ran")
                    .expect("inline integer needs no storage");
            } else {
                let refused = refusal
                    .expect("call ran")
                    .expect_err("heap buffer must be paid first");
                assert_eq!(refused.code(), NativeRowErrorCode::StorageLimit);
                assert_eq!(refused.configured_bound(), Some(0));
                assert_eq!(refused.locus(), Some(LOCUS));
            }
            assert_eq!(observed.count_total, 0);
            assert_eq!(observed.bytes_total, 0);
        }
    }
}

#[cfg(test)]
mod error_catalog_tests {
    use super::NativeRowErrorCode;

    #[test]
    #[ix_trace_rs::trace("TC-1331", "FR-531-AC-31")]
    fn compact_identity_row_error_codes_have_a_closed_stable_catalog() {
        let expected = [
            (NativeRowErrorCode::WorkLimit, "native-row-work-limit"),
            (NativeRowErrorCode::StorageLimit, "native-row-storage-limit"),
            (
                NativeRowErrorCode::IncompleteEnum,
                "native-row-incomplete-enum",
            ),
        ];
        assert_eq!(NativeRowErrorCode::all().len(), expected.len());
        for (code, spelling) in expected {
            assert!(NativeRowErrorCode::all().contains(&code));
            assert_eq!(code.as_str(), spelling);
            assert_eq!(NativeRowErrorCode::from_code(spelling), Some(code));
        }
        assert_eq!(NativeRowErrorCode::from_code("work-limit"), None);
        assert_eq!(
            NativeRowErrorCode::from_code("native-row-unsupported-map"),
            None
        );
        assert_eq!(NativeRowErrorCode::from_code(""), None);
    }
}

#[cfg(test)]
mod refusal_storage_tests {
    use super::*;
    use ix_trace_rs::trace;

    const LOCUS: NativeJoinLocus = NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(usize::MAX),
        form: "selected-row",
    };

    #[test]
    #[trace("FR-531-AC-30")]
    fn compact_refusal_preserves_full_denial_facts_and_original_debug() {
        for (kind, code) in [
            (NativeJoinChargeKind::Work, NativeRowErrorCode::WorkLimit),
            (
                NativeJoinChargeKind::Storage,
                NativeRowErrorCode::StorageLimit,
            ),
        ] {
            for bound in [0, u64::MAX] {
                let (work, storage) = match kind {
                    NativeJoinChargeKind::Work => (bound, u64::MAX - bound),
                    NativeJoinChargeKind::Storage => (u64::MAX - bound, bound),
                };
                for located in [false, true] {
                    let mut budget = NativeJoinBudget::new(work, storage);
                    if located {
                        budget
                            .accounted_charge(NativeJoinChargeKind::Work, u128::MAX, LOCUS)
                            .expect_err("the full-width attempt exceeds either original bound");
                    }
                    let locus = located.then_some(LOCUS);
                    for amount in [
                        0,
                        1,
                        u128::from(u64::MAX),
                        u128::from(u64::MAX) + 1,
                        u128::MAX,
                    ] {
                        let denied = NativeJoinDeniedCharge { kind, amount };
                        let refusal = NativeRowError::exhausted(denied, &budget);
                        let copied = refusal;
                        assert_eq!(copied, refusal);
                        assert_eq!(refusal.code(), code);
                        assert_eq!(refusal.denied(), Some(denied));
                        assert_eq!(refusal.locus(), locus);
                        assert_eq!(refusal.configured_bound(), Some(bound));
                        assert_eq!(
                            format!("{refusal:?}"),
                            format!(
                                "NativeRowError {{ code: {code:?}, denied: {:?}, locus: {locus:?}, configured_bound: {:?} }}",
                                Some(denied), Some(bound)
                            )
                        );
                    }
                }
            }
        }
        let incomplete = NativeRowError::incomplete_enum(LOCUS);
        assert_eq!(incomplete.code(), NativeRowErrorCode::IncompleteEnum);
        assert_eq!(incomplete.denied(), None);
        assert_eq!(incomplete.configured_bound(), None);
        assert_eq!(incomplete.locus(), Some(LOCUS));
        assert_eq!(
            format!("{incomplete:?}"),
            format!("NativeRowError {{ code: IncompleteEnum, denied: None, locus: {:?}, configured_bound: None }}", Some(LOCUS))
        );
    }

    #[test]
    #[trace("FR-531-AC-30")]
    fn latched_row_refusal_keeps_the_first_owner_without_allocating() {
        let _ = allocation_counter::measure(|| {});
        for kind in [NativeJoinChargeKind::Work, NativeJoinChargeKind::Storage] {
            let mut budget = NativeJoinBudget::new(0, 0);
            let denied = budget
                .accounted_charge(kind, u128::MAX, LOCUS)
                .expect_err("the original caller cannot fund the first row charge");
            let consumed = budget.consumed();
            let later_kind = match kind {
                NativeJoinChargeKind::Work => NativeJoinChargeKind::Storage,
                NativeJoinChargeKind::Storage => NativeJoinChargeKind::Work,
            };
            let later_locus = NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "later-row",
            };
            let mut retained = None;
            let mut later = None;
            let allocations = allocation_counter::measure(|| {
                retained = NativeRowError::from_budget(&budget);
                later = Some(budget.row_charge(later_locus, later_kind, 1));
            });
            assert_eq!(allocations.count_total, 0);
            assert_eq!(allocations.bytes_total, 0);
            assert_eq!(budget.consumed(), consumed);
            assert_eq!(budget.first_unpaid(), Some(denied));
            assert_eq!(budget.first_unpaid_locus(), Some(LOCUS));
            for refusal in [retained.unwrap(), later.unwrap().unwrap_err()] {
                assert_eq!(refusal.denied(), Some(denied));
                assert_eq!(refusal.locus(), Some(LOCUS));
                assert_eq!(refusal.configured_bound(), Some(0));
            }
        }
    }
}
