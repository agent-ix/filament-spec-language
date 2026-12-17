// SPDX-License-Identifier: AGPL-3.0-or-later
//! Caller-owned input retention for native diagnostic preparation (FR-226).

use ix_trace_rs::implements;

use filament_exact::{
    EffectiveId, Integer, IntegerDecimalBudget, NodeKey, NodeKeyConstructionError, ObjectReference,
    ReservationDenied, UnitId, Value, ValueRetention, ValueType,
};

mod type_copy;
pub use type_copy::{admit_effective_copy_work, admit_exact_type_copy};

/// The same request's primitive admission and native input-backing ledger.
///
/// Implementations admit the actual descriptor copy's logical owned fields
/// and retain original borrowed shared payloads through the existing ledger,
/// before cloning. These hooks create no allowance or counter and are not
/// prepaid receipts. The actual copy work and each new outgoing reference
/// remain the copier's responsibility; native physical copy requests are not
/// a second retained debit for the same owned descriptor. Native values and
/// identities stay unchanged. Denial preserves the first original typed stop.
///
/// A preparation borrows this capability alongside its actual invocation
/// Meter; it cannot construct a replacement grant or silently omit a hook.
pub trait DiagnosticPreparationBudget: IntegerDecimalBudget {
    /// Admit one whole original Value COPY input before its actual clone.
    /// The existing logical walker pays the new header, nonshared fields and
    /// outgoing references, while shared backing is retained once through the
    /// same request ledger. This is not the payload-only borrowed seed hook.
    /// Physical allocation requests remain separate permission.
    ///
    /// # Errors
    /// The generic marker after retaining the first original typed stop.
    fn retain_value_input(&mut self, value: &Value) -> Result<(), ReservationDenied>;

    /// Admit one original standalone reference COPY input before cloning it.
    /// This uses the same native reference-retention walk and logical root /
    /// metadata policy as whole Value retention, without a temporary Value.
    /// It is not a physical byte claim or a replacement backing ledger.
    ///
    /// # Errors
    /// The generic marker after preserving the first original typed stop.
    fn retain_reference_input(
        &mut self,
        reference: &ObjectReference,
    ) -> Result<(), ReservationDenied>;

    /// Register this original native enum index and its actual member-owner
    /// graph through the SAME retention ledger before its shallow native copy.
    /// Sharing follows the native shares_storage_with/member-owner relation;
    /// equal contents and wrapper addresses do not identify a shared payload.
    /// The actual new outgoing index reference and clone work remain the
    /// copier's responsibility. This is input admission, not a paid receipt.
    ///
    /// # Errors
    /// The generic marker after preserving the first original typed stop.
    fn retain_enum_members_input(
        &mut self,
        members: &filament_semantic_value::enumeration::EnumMemberIndex,
    ) -> Result<(), ReservationDenied>;

    /// Admit this actual type copy's logical owned fields and retain its
    /// original borrowed shared backing in the same existing ledger.
    ///
    /// # Errors
    /// The caller retains its first exact native/resource stop before
    /// returning this generic unwinding marker.
    fn retain_type_input(&mut self, value_type: &ValueType) -> Result<(), ReservationDenied>;

    /// Register/fund this original native node backing in that same ledger.
    ///
    /// # Errors
    /// The caller retains its first exact native/resource stop before
    /// returning this generic unwinding marker.
    fn retain_node_input(&mut self, node: &NodeKey) -> Result<(), ReservationDenied>;

    /// Admit the actual owned chain/text fields of a borrowed effective
    /// identity before its original native copy. Physical requests remain
    /// allocation permission, not a second logical ownership debit.
    ///
    /// # Errors
    /// The generic marker after preserving the first original typed stop.
    fn retain_effective_input(&mut self, identity: &EffectiveId) -> Result<(), ReservationDenied>;

    /// Admit actual owned compound terms/exponents and borrowed shared node
    /// backing through the same original ledger before the native unit copy.
    /// New outgoing node references remain the copier's responsibility.
    ///
    /// # Errors
    /// The generic marker after preserving the first original typed stop.
    fn retain_unit_input(&mut self, unit: &UnitId) -> Result<(), ReservationDenied>;

    /// Check the same owner's existing cancellation/first-stop state before
    /// an actual native allocation request. Logical initialized ownership was
    /// admitted by the controlled caller before construction; this permission
    /// does not debit the allocator's physical request as retained data again.
    ///
    /// # Errors
    /// The unchanged generic marker after preserving the first original stop.
    fn permit_allocation(&mut self, requested: usize) -> Result<(), ReservationDenied>;

    /// Run exactly one ORIGINAL descriptor factory and pin its actual returned
    /// new shared descriptor root in this same ledger. Owned inputs and the
    /// new root/header/first reference must be admitted BEFORE the factory.
    /// All borrowed descendant backings must already belong to this ledger.
    /// This edge must never wrap a borrowed descriptor clone or a getter.
    /// The original native constructor's allocator contract remains unchanged.
    ///
    /// # Errors
    /// Generic unwind only after preserving the first original typed stop;
    /// no failed or foreign descriptor is published as an adopted root.
    fn construct_type_input(
        &mut self,
        build: &mut dyn FnMut(
            &mut dyn DiagnosticPreparationBudget,
        ) -> Result<ValueType, ReservationDenied>,
    ) -> Result<ValueType, ReservationDenied>;

    /// Run exactly one original native node constructor after its caller has
    /// admitted the actual logical node/path ownership, then register that
    /// returned root in the same existing retained-backing ledger. The closure
    /// receives allocation permission only, never a replacement allowance.
    /// This controlled edge must not wrap a borrowed-root clone.
    ///
    /// # Errors
    /// Original native construction/allocation failure or the unchanged caller
    /// marker; the implementation retains its first exact typed stop.
    // This callback shape is deliberately explicit to preserve the public API
    // while exposing both the allocation permit and typed constructor failure.
    #[allow(clippy::type_complexity)]
    fn construct_node_input(
        &mut self,
        build: &mut dyn FnMut(
            &mut dyn FnMut(usize) -> Result<(), ReservationDenied>,
        )
            -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>>,
    ) -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>>;
}

/// Admit the existing logical ownership of one original native Integer buffer.
///
/// This is the same scalar operation used by diagnostic value retention:
/// inspect the native physical limb-length WITHOUT allocation, fund the actual
/// magnitude-bit scan, then admit eight bytes per logical64-bit limb. Physical
/// copy requests remain separate; they are not another retained-data debit.
/// The original Integer/provenance is borrowed unchanged and never normalized.
///
/// # Errors
/// Original caller denial through `denied`, or its typed arithmetic/length
/// overflow through `overflow`. No allowance or private counter is created.
#[implements("FR-226-AC-13")]
pub fn admit_integer_logical_storage<Error>(
    value: &Integer,
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
    denied: &mut impl FnMut() -> Error,
    overflow: &mut impl FnMut() -> Error,
) -> Result<(), Error> {
    let scan = u64::try_from(value.copy_footprint().limbs.max(1)).map_err(|_| overflow())?;
    budget.work(scan).map_err(|_| denied())?;
    let bits = value.magnitude_bits();
    let bytes = bits
        .div_ceil(64)
        .checked_mul(8)
        .ok_or_else(&mut *overflow)?;
    let bytes = usize::try_from(bytes).map_err(|_| overflow())?;
    budget.reserve(bytes).map_err(|_| denied())
}

/// Forward one original native value request through this actual preparation
/// owner. Mechanical native events do not invent a scalar Meter charge.
/// Initialize events describe NEW logical length; allocation permission is a
/// separate original physical event. A moved/replaced slot owes no new LEN.
///
/// # Errors
/// Original caller denial through `denied`, or checked local arithmetic
/// failure through `overflow`. No owner, allowance or counter is created.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub fn admit_value_funding_request<Error>(
    request: filament_exact::ValueFundingRequest,
    budget: &mut (impl DiagnosticPreparationBudget + ?Sized),
    denied: &mut impl FnMut() -> Error,
    overflow: &mut impl FnMut() -> Error,
) -> Result<(), Error> {
    // These are stack-only loans of the same owner, not new allowances.
    let budget = core::cell::RefCell::new(budget);
    let denied = core::cell::RefCell::new(denied);
    admit_value_funding_request_using(
        request,
        &mut |units| {
            budget
                .borrow_mut()
                .work(units)
                .map_err(|_| (denied.borrow_mut())())
        },
        &mut |bytes| {
            budget
                .borrow_mut()
                .reserve(bytes)
                .map_err(|_| (denied.borrow_mut())())
        },
        &mut |bytes| {
            budget
                .borrow_mut()
                .permit_allocation(bytes)
                .map_err(|_| (denied.borrow_mut())())
        },
        overflow,
    )
}

/// Dispatch native events through the actual owner's primitive actions.
/// This shares the original Integer rounding recipe with native hosts that
/// borrow work/storage/allocation callbacks rather than a typed-input ledger.
/// No action creates an allowance, input adoption capability or counter.
///
/// # Errors
/// Returns the original action error or the caller's overflow error immediately.
#[implements("FR-226-AC-13")]
pub fn admit_value_funding_request_using<Error>(
    request: filament_exact::ValueFundingRequest,
    work: &mut impl FnMut(u64) -> Result<(), Error>,
    initialize: &mut impl FnMut(usize) -> Result<(), Error>,
    allocate: &mut impl FnMut(usize) -> Result<(), Error>,
    overflow: &mut impl FnMut() -> Error,
) -> Result<(), Error> {
    use filament_exact::ValueFundingRequest;
    match request {
        ValueFundingRequest::Work { units } => work(units),
        ValueFundingRequest::InitializePayload {
            retention,
            initialized_bytes,
        } => match retention {
            ValueRetention::Temporary => {
                let units = u64::try_from(initialized_bytes).map_err(|_| overflow())?;
                work(units)
            }
            ValueRetention::Kept => initialize(initialized_bytes),
        },
        ValueFundingRequest::InitializeInteger {
            previous_limbs32,
            initialized_limbs32,
        } => {
            let after = previous_limbs32
                .checked_add(initialized_limbs32)
                .ok_or_else(&mut *overflow)?;
            let bytes = after
                .div_ceil(2)
                .checked_sub(previous_limbs32.div_ceil(2))
                .and_then(|new| new.checked_mul(8))
                .ok_or_else(&mut *overflow)?;
            initialize(bytes)
        }
        ValueFundingRequest::Reserve { bytes } => allocate(bytes),
    }
}
