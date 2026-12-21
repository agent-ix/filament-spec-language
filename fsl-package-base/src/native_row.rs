// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-531: compact refusals and allocation precharges for selected row adapters.

use filament_contract_model::{
    CheckedNodeId, CheckedNodeOwner, CheckedNodePathSegment, CheckedSourceMapEntry,
    CheckedTraversalBudget, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::{
    Bounds, EffectiveId, EnumShape, Integer, Stop, StorageBudget, StorageLease, UnitId, ValueType,
};
use ix_trace_rs::implements;

#[cfg(any(test, feature = "test-support"))]
use crate::SelectedSourceCollectionRow;

/// Stable conditions returned by selected-row materialization.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeRowErrorCode {
    /// The caller's value bounds, cancellation or live storage owner stopped
    /// the next row operation.
    Stopped,
    /// The emission does not retain exactly one member for each enum variant.
    IncompleteEnum,
}

impl NativeRowErrorCode {
    /// Stable spelling of this condition.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Stopped => "native-row-stopped",
            Self::IncompleteEnum => "native-row-incomplete-enum",
        }
    }

    /// Every condition, in catalog order.
    #[must_use]
    pub fn all() -> &'static [Self] {
        &[Self::Stopped, Self::IncompleteEnum]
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

/// A selected-row refusal carrying the caller's original stop.
///
/// The envelope owns no message, node or context map: it must remain
/// returnable when the caller has no storage allowance.
#[derive(Clone, Eq, PartialEq, thiserror::Error)]
#[error("native selected row refused: {code:?} at {locus:?}")]
pub struct NativeRowError {
    code: NativeRowErrorCode,
    stop: Option<Stop>,
    locus: Option<NativeJoinLocus>,
}

impl core::fmt::Debug for NativeRowError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("NativeRowError")
            .field("code", &self.code)
            .field("stop", &self.stop)
            .field("locus", &self.locus)
            .finish()
    }
}

/// The resource a row-copy charge is paid from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeChargeKind {
    /// Cancellation is observed before the next unit of copying.
    Work,
    /// Bytes the copy owns are reserved from the live storage owner.
    Storage,
}

/// The first charge a caller's allowance refused: its resource and amount.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeDeniedCharge {
    /// The refused resource.
    pub kind: NativeChargeKind,
    /// The amount the refused charge asked for.
    pub amount: u128,
}

/// Convert one selected source collection row to the corresponding contract
/// model row, reserving the caller's storage before cloning.
///
/// The conversion preserves a map's original key node and admits the
/// structural node, base node, optional key, element node, and value type in
/// that order. The caller supplies the locus for this selected row.
///
/// # Errors
///
/// Returns the caller's original stop if cancellation was observed or any
/// reservation for this row cannot be admitted.
#[implements("FR-531-AC-30")]
#[cfg(any(test, feature = "test-support"))]
pub fn selected_source_collection_row_to_ir(
    row: &SelectedSourceCollectionRow,
    bounds: &Bounds,
    storage: &StorageBudget,
    locus: NativeJoinLocus,
) -> Result<filament_contract_model::SelectedSourceCollectionRow, NativeRowError> {
    // Convert this already-selected collection row to IR's native row type.
    // Other retained collections in the emission are neither inspected nor
    // materialized. A map retains its original key before its value node.
    let mut ledger =
        NativeLedger::new(bounds, storage).map_err(|stop| NativeRowError::stopped(stop, locus))?;
    let locus = start(&mut ledger, locus.form)?;
    work(&mut ledger, locus, 1)?;
    let (structural_node, base_node, key_node, element_node, row_value_type) =
        crate::internal::source_collection_fields(row);
    node(&mut ledger, locus, structural_node)?;
    node(&mut ledger, locus, base_node)?;
    if let Some(key) = key_node {
        node(&mut ledger, locus, key)?;
    }
    node(&mut ledger, locus, element_node)?;
    value_type(&mut ledger, locus, row_value_type)?;
    Ok(filament_contract_model::SelectedSourceCollectionRow {
        structural_node: structural_node.clone(),
        base_node: base_node.clone(),
        key_node: key_node.cloned(),
        element_node: element_node.clone(),
        value_type: std::sync::Arc::clone(row_value_type),
    })
}

impl NativeRowError {
    /// Retain the caller's stop at its non-owning locus.
    #[must_use]
    pub fn stopped(stop: Stop, locus: NativeJoinLocus) -> Self {
        Self {
            code: NativeRowErrorCode::Stopped,
            stop: Some(stop),
            locus: Some(locus),
        }
    }

    /// Stable typed condition.
    #[must_use]
    pub fn code(&self) -> NativeRowErrorCode {
        self.code
    }

    /// The caller's original stop, when the caller refused the operation.
    #[must_use]
    pub fn stop(&self) -> Option<&Stop> {
        self.stop.as_ref()
    }

    /// Take the caller's original stop, retaining non-stop refusals.
    pub fn into_stop(self) -> Result<Stop, Self> {
        let Self { code, stop, locus } = self;
        match stop {
            Some(stop) => Ok(stop),
            None => Err(Self { code, stop, locus }),
        }
    }

    /// The owner's original non-owning denial locus.
    #[must_use]
    pub fn locus(&self) -> Option<NativeJoinLocus> {
        self.locus
    }

    #[doc(hidden)]
    pub fn incomplete_enum(locus: NativeJoinLocus) -> Self {
        Self {
            code: NativeRowErrorCode::IncompleteEnum,
            stop: None,
            locus: Some(locus),
        }
    }
}

/// The caller's bounds and storage owner with the bytes one native phase has
/// reserved so far. Dropping it returns those bytes to the owner.
pub struct NativeLedger<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    held: StorageLease,
}

impl<'a> NativeLedger<'a> {
    /// Begin a phase over the caller's bounds and live storage owner.
    ///
    /// # Errors
    ///
    /// The caller's stop if cancellation was already observed.
    pub fn new(bounds: &'a Bounds, storage: &'a StorageBudget) -> Result<Self, Stop> {
        bounds.poll()?;
        Ok(Self {
            bounds,
            storage,
            held: storage.reserve(0)?,
        })
    }

    /// Begin a phase over a traversal budget's bounds and storage owner.
    ///
    /// # Errors
    ///
    /// The caller's stop if cancellation was already observed.
    pub fn of<B: CheckedTraversalBudget + ?Sized>(budget: &'a B) -> Result<Self, Stop> {
        Self::new(budget.bounds(), budget.storage())
    }

    /// Observe cancellation before the next unit of work.
    ///
    /// # Errors
    ///
    /// The caller's cancellation stop.
    pub fn work(&self) -> Result<(), Stop> {
        self.bounds.poll()
    }

    /// Reserve `bytes` more from the live storage owner for this phase.
    ///
    /// # Errors
    ///
    /// The owner's stop; a denied reservation leaves the ledger unchanged.
    pub fn charge_bytes(&mut self, bytes: u128) -> Result<(), Stop> {
        self.bounds.poll()?;
        let total = u128::from(self.held.bytes()).saturating_add(bytes);
        let total = u64::try_from(total).map_err(|_| {
            Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Unrepresentable,
            })
        })?;
        self.held.resize(total)
    }

    /// The caller's value bounds.
    #[must_use]
    pub fn bounds(&self) -> &'a Bounds {
        self.bounds
    }

    /// The caller's live storage owner.
    #[must_use]
    pub fn owner(&self) -> &'a StorageBudget {
        self.storage
    }
}

/// Continue an unrefused caller phase.
#[doc(hidden)]
pub fn start<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    form: &'static str,
) -> Result<NativeJoinLocus, B::Error> {
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form,
    };
    budget.row_charge(locus, NativeChargeKind::Work, 0)?;
    Ok(locus)
}

#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub fn work<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    amount: u128,
) -> Result<(), B::Error> {
    charge(budget, locus, NativeChargeKind::Work, amount)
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
        kind: NativeChargeKind,
        amount: u128,
    ) -> Result<(), Self::Error>;
}

impl<B: NativeRowFunding + ?Sized> NativeRowFunding for &mut B {
    type Error = B::Error;

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn row_charge(
        &mut self,
        locus: NativeJoinLocus,
        kind: NativeChargeKind,
        amount: u128,
    ) -> Result<(), Self::Error> {
        (**self).row_charge(locus, kind, amount)
    }
}

impl CheckedTraversalBudget for NativeLedger<'_> {
    type Error = Stop;
    fn bounds(&self) -> &Bounds {
        self.bounds
    }
    fn storage(&self) -> &StorageBudget {
        self.storage
    }
}

impl NativeRowFunding for NativeLedger<'_> {
    type Error = NativeRowError;

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn row_charge(
        &mut self,
        locus: NativeJoinLocus,
        kind: NativeChargeKind,
        amount: u128,
    ) -> Result<(), Self::Error> {
        match kind {
            NativeChargeKind::Work => self.work(),
            NativeChargeKind::Storage => self.charge_bytes(amount),
        }
        .map_err(|stop| NativeRowError::stopped(stop, locus))
    }
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn charge<B: NativeRowFunding + ?Sized>(
    budget: &mut B,
    locus: NativeJoinLocus,
    kind: NativeChargeKind,
    amount: u128,
) -> Result<(), B::Error> {
    budget.row_charge(locus, kind, amount)
}

/// Bytes charged for one container header or initialized entry whose size the
/// schedule does not know: one machine word.
const WORD: u128 = core::mem::size_of::<usize>() as u128;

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
            NativeChargeKind::Storage,
            WORD.saturating_mul(1_u128.saturating_add(count as u128)),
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
            NativeChargeKind::Storage,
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
            NativeChargeKind::Storage,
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
mod tests {
    use super::*;
    use alloc::format;
    use filament_exact::{Cancel, CancelCause, StorageClass, ValueLimits};
    use ix_trace_rs::trace;

    const LOCUS: NativeJoinLocus = NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "row-integer",
    };

    fn bounds(cancel: Cancel) -> Bounds {
        Bounds::new(
            ValueLimits {
                integer_bits: 1 << 16,
                decimal_digits: 1 << 16,
                scale_expansion: 1 << 16,
                text_input_bytes: 1 << 16,
                text_scalars: 1 << 16,
                normalized_scalars: 1 << 16,
                unit_edges: 1 << 16,
                value_occurrences: 1 << 16,
            },
            cancel,
        )
    }

    fn owner(bound: u64) -> StorageBudget {
        StorageBudget::new(StorageClass::Workspace, bound)
    }

    /// A cold heap integer's copy is admitted against the caller's storage
    /// before anything is allocated, and the ledger returns what it held.
    #[trace("TC-1331", "FR-531-AC-29", "FR-531-AC-33")]
    #[test]
    fn a_cold_integer_copy_is_refused_by_a_short_owner_without_allocating() {
        let bounds = bounds(Cancel::new());
        let fixture = owner(1 << 20);
        let cold = Integer::parse_canonical(
            "-340282366920938463463374607431768211457",
            &bounds,
            &fixture,
        )
        .expect("exact integer")
        .checked_copy(&bounds, &fixture)
        .expect("cold owned digits");
        let funded = owner(1 << 20);
        let mut ledger = NativeLedger::new(&bounds, &funded).expect("phase opens");
        integer(&mut ledger, LOCUS, &cold).expect("funded copy");
        let held = funded.live();
        assert!(held > 0, "the heap payload is charged");
        drop(ledger);
        assert_eq!(funded.live(), 0);

        let exact = owner(held);
        let mut ledger = NativeLedger::new(&bounds, &exact).expect("phase opens");
        integer(&mut ledger, LOCUS, &cold).expect("a bound equal to the need admits");
        drop(ledger);
        assert_eq!(exact.live(), 0);

        let short = owner(held - 1);
        let mut ledger = NativeLedger::new(&bounds, &short).expect("phase opens");
        let _ = allocation_counter::measure(|| {});
        let mut result = None;
        let allocations = allocation_counter::measure(|| {
            result = Some(integer(&mut ledger, LOCUS, &cold));
        });
        let refusal = result
            .expect("preflight ran")
            .expect_err("owned storage is unavailable");
        assert_eq!(allocations.count_total, 0);
        assert_eq!(refusal.code(), NativeRowErrorCode::Stopped);
        assert_eq!(refusal.locus(), Some(LOCUS));
        assert!(matches!(refusal.stop(), Some(Stop::Physical(_))));
        assert_eq!(short.live(), 0, "a refused charge holds nothing");
    }

    #[trace("TC-1331", "FR-531-AC-31")]
    #[test]
    fn compact_identity_row_error_codes_have_a_closed_stable_catalog() {
        let expected = [
            (NativeRowErrorCode::Stopped, "native-row-stopped"),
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

    #[trace("FR-531-AC-30")]
    #[test]
    fn compact_refusal_preserves_the_original_stop_and_locus() {
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Deadline);
        let cancelled = NativeLedger::new(&bounds(cancel), &owner(0))
            .map(|_| ())
            .expect_err("a pre-cancelled handle opens no phase");
        let exhausted = owner(0).reserve(1).map(|_| ()).expect_err("no storage");
        for stop in [cancelled, exhausted] {
            let refusal = NativeRowError::stopped(stop.clone(), LOCUS);
            assert_eq!(refusal.clone(), refusal);
            assert_eq!(refusal.code(), NativeRowErrorCode::Stopped);
            assert_eq!(refusal.stop(), Some(&stop));
            assert_eq!(refusal.locus(), Some(LOCUS));
            assert_eq!(
                format!("{refusal:?}"),
                format!(
                    "NativeRowError {{ code: Stopped, stop: {:?}, locus: {:?} }}",
                    Some(&stop),
                    Some(LOCUS)
                )
            );
        }
        let incomplete = NativeRowError::incomplete_enum(LOCUS);
        assert_eq!(incomplete.code(), NativeRowErrorCode::IncompleteEnum);
        assert_eq!(incomplete.stop(), None);
        assert_eq!(incomplete.locus(), Some(LOCUS));
    }
}
