// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed product storage that preserves the native evaluator's owners.

use std::mem::{swap, take};
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_exact::{Value, ValueType};
use fsl_eval_kernel::model_rows::{ModelRowArena, ProductKey};
use fsl_semantics::model::state::{ModelState, StateObjects};
use ix_trace_rs::implements;

use super::{retained, ModelSimState, ModelSystem};

const PRODUCT_RECORD_BYTES: usize = 64;
const PRODUCT_POPULATIONS: usize = 8;

/// The checked scalar record and native population handles of one product node.
/// The retaining product keeps the state's other fields in their original owner.
pub struct PackedProductDirectory {
    rows: ModelRowArena,
    key: ProductKey,
    populations: [Option<Arc<StateObjects>>; PRODUCT_POPULATIONS],
    population_count: usize,
}

/// Fallibly backed directory storage awaiting the original native handles.
pub struct PreparedProductDirectory(PackedProductDirectory);

impl PreparedProductDirectory {
    /// Release the original directory and move its population handles into
    /// the backed sidecar. The caller supplies the state used at preparation.
    ///
    /// # Panics
    ///
    /// Panics if the state no longer has the prepared population count.
    #[must_use]
    pub fn retain(mut self, state: &mut ModelSimState) -> PackedProductDirectory {
        assert_eq!(state.population_directory().len(), self.0.population_count);
        for (slot, population) in self
            .0
            .populations
            .iter_mut()
            .zip(take(state.population_directory()).into_values())
        {
            *slot = Some(population);
        }
        #[cfg(feature = "test-support")]
        test_support::retained();
        self.0
    }
}

impl ModelSystem<'_> {
    #[implements("FR-101-AC-21")]
    fn product_key_schema_bytes(&self) -> Option<usize> {
        let mut bytes = 1_usize;
        for population in &self.populations {
            bytes = identity_text_len(bytes, population.key.package.len())?;
            bytes = identity_text_len(bytes, population.key.node.len())?;
            let [member_type] = population.member_types.as_slice() else {
                return None;
            };
            bytes = identity_text_len(bytes, member_type.package.len())?;
            bytes = identity_text_len(bytes, member_type.node.len())?;
            let universe = self.universes.get(&population.key)?;
            bytes = bytes.checked_add(8)?;
            for object in universe {
                bytes = identity_text_len(bytes, object.len())?;
            }
            let fields = self.fields.get(member_type)?;
            bytes = bytes.checked_add(8)?;
            for field in fields.iter() {
                bytes = identity_text_len(bytes, field.key.package.len())?;
                bytes = identity_text_len(bytes, field.key.node.len())?;
                bytes = bytes.checked_add(2)?;
                match &*field.value_type {
                    ValueType::Boolean => {}
                    ValueType::Int(interval) => {
                        interval.lower().to_u64()?;
                        interval.upper().to_u64()?;
                        bytes = bytes.checked_add(16)?;
                    }
                    _ => return None,
                }
            }
        }
        Some(bytes)
    }

    #[implements("FR-101-AC-21")]
    fn product_key_schema(&self) -> Option<Vec<u8>> {
        let schema_bytes = self.product_key_schema_bytes()?;
        let mut identity = Vec::new();
        identity.try_reserve_exact(schema_bytes).ok()?;
        identity.push(1);
        for population in &self.populations {
            append_identity_text(&mut identity, &population.key.package)?;
            append_identity_text(&mut identity, &population.key.node)?;
            let [member_type] = population.member_types.as_slice() else {
                return None;
            };
            append_identity_text(&mut identity, &member_type.package)?;
            append_identity_text(&mut identity, &member_type.node)?;
            let universe = self.universes.get(&population.key)?;
            identity.try_reserve(8).ok()?;
            identity.extend_from_slice(&u64::try_from(universe.len()).ok()?.to_le_bytes());
            for object in universe {
                append_identity_text(&mut identity, object)?;
            }
            let fields = self.fields.get(member_type)?;
            identity.try_reserve(8).ok()?;
            identity.extend_from_slice(&u64::try_from(fields.len()).ok()?.to_le_bytes());
            for field in fields.iter() {
                append_identity_text(&mut identity, &field.key.package)?;
                append_identity_text(&mut identity, &field.key.node)?;
                identity.push(u8::from(field.optional));
                match &*field.value_type {
                    ValueType::Boolean => identity.push(0),
                    ValueType::Int(interval) => {
                        let lower = interval.lower().to_u64()?;
                        let upper = interval.upper().to_u64()?;
                        identity.try_reserve(16).ok()?;
                        identity.push(1);
                        identity.extend_from_slice(&lower.to_le_bytes());
                        identity.extend_from_slice(&upper.to_le_bytes());
                    }
                    _ => return None,
                }
            }
        }
        (identity.len() == schema_bytes).then_some(identity)
    }

    /// The conservative backing envelope of an existing native donor directory.
    /// The donor remains a live native node for every restoration that uses it.
    #[must_use]
    fn product_packing_shell_bytes(&self, donor: &ModelSimState) -> usize {
        let populations = &donor.state().populations;
        populations.keys().fold(
            retained::map::<DeclarationKey, Arc<StateObjects>>(populations.len()),
            |bytes, key| bytes.saturating_add(retained::declaration(key)),
        )
    }

    /// Conversion scratch plus the conservative backing envelope of an
    /// existing native donor. The retaining engine accounts for its own
    /// inline retained slot before passing the remaining capacity.
    #[doc(hidden)]
    #[must_use]
    pub fn product_packing_conversion_bytes(&self, donor: &ModelSimState) -> usize {
        let Some(schema_bytes) = self.product_key_schema_bytes() else {
            return usize::MAX;
        };
        self.product_packing_conversion_bytes_with_schema(donor, schema_bytes)
    }

    #[implements("FR-101-AC-22")]
    fn product_packing_conversion_bytes_with_schema(
        &self,
        donor: &ModelSimState,
        schema_bytes: usize,
    ) -> usize {
        self.product_packing_shell_bytes(donor)
            .saturating_add(std::mem::size_of::<PreparedProductDirectory>())
            .saturating_add(ModelRowArena::one_row_storage_bytes(PRODUCT_RECORD_BYTES))
            .saturating_add(schema_bytes)
            .saturating_add(2 * std::mem::size_of::<usize>())
    }

    /// Initialize a complete packed sidecar without changing the original state.
    /// The product already accounts for its inline row and keeps a compatible
    /// donor live through its last restoration. The remaining optional
    /// capacity must also cover that donor's existing native directory.
    #[must_use]
    #[implements("FR-101-AC-22")]
    pub fn prepare_product_directory(
        &self,
        state: &ModelSimState,
        donor: &ModelSimState,
        available: usize,
    ) -> Option<PreparedProductDirectory> {
        #[cfg(feature = "test-support")]
        if test_support::packing_is_off() {
            return None;
        }
        let schema_bytes = self.product_key_schema_bytes()?;
        available
            .checked_sub(self.product_packing_conversion_bytes_with_schema(donor, schema_bytes))?;
        let schema = self.product_key_schema()?;
        available.checked_sub(
            self.product_packing_conversion_bytes_with_schema(donor, schema.capacity()),
        )?;
        let populations = &state.state().populations;
        let donor_populations = &donor.state().populations;
        if populations.is_empty()
            || populations.len() > PRODUCT_POPULATIONS
            || populations.len() != donor_populations.len()
            || !populations
                .keys()
                .zip(donor_populations.keys())
                .all(|(original, shell)| {
                    original == shell
                        && original.package.capacity() == shell.package.capacity()
                        && original.node.capacity() == shell.node.capacity()
                })
        {
            return None;
        }
        let mut record = [0; PRODUCT_RECORD_BYTES];
        let mut offset = 0;
        self.product_bits(state.state(), |word, width| {
            for bit in 0..width {
                let slot = record.get_mut(offset / 8)?;
                if word & (1 << bit) != 0 {
                    *slot |= 1 << (offset % 8);
                }
                offset += 1;
            }
            Some(())
        })?;
        let rows = ModelRowArena::try_new().ok()?;
        let Ok(row) = rows.intern_bytes(&record) else {
            return None;
        };
        let mut product_rows = Vec::new();
        if product_rows.try_reserve_exact(1).is_err() {
            return None;
        }
        product_rows.push(row);
        let Ok(key) = ProductKey::new_scoped(&rows, product_rows, schema) else {
            return None;
        };
        let prepared = PreparedProductDirectory(PackedProductDirectory {
            rows,
            key,
            populations: std::array::from_fn(|_| None),
            population_count: populations.len(),
        });
        #[cfg(feature = "test-support")]
        if test_support::decline_backed(state) {
            return None;
        }
        Some(prepared)
    }

    /// Lend a product node through the native evaluator interface. The donor
    /// directory and both sets of original handles are returned on unwind.
    ///
    /// # Panics
    ///
    /// Panics if the caller supplies an incompatible donor or mismatches the
    /// archived directory and its original state.
    #[implements("FR-101-AC-22")]
    pub fn with_restored_product_state<R>(
        &self,
        state: &mut ModelSimState,
        donor: &mut ModelSimState,
        packed: &mut PackedProductDirectory,
        use_state: impl FnOnce(&ModelSimState) -> R,
    ) -> R {
        let archived = packed
            .key
            .rows()
            .first()
            .and_then(|row| {
                packed
                    .rows
                    .with_row(row, |bytes| {
                        let mut archived = [0; PRODUCT_RECORD_BYTES];
                        archived.copy_from_slice(bytes);
                        archived
                    })
                    .ok()
            })
            .expect("packed product has one archived row");
        let loan = Loan::new(state, donor, packed);
        let mut offset = 0;
        let agrees = self.product_bits(loan.state.state(), |word, width| {
            for bit in 0..width {
                let stored = *archived.get(offset / 8)? & (1 << (offset % 8)) != 0;
                if stored != (word & (1 << bit) != 0) {
                    return None;
                }
                offset += 1;
            }
            Some(())
        });
        assert!(
            agrees.is_some(),
            "packed product state and native custody agree"
        );
        #[cfg(feature = "test-support")]
        test_support::restored();
        use_state(loan.state)
    }

    /// Walk a fixed checked layout without allocating or touching evaluation
    /// context. Product archives support monomorphic populations with Boolean
    /// and nonnegative machine-sized bounded integer fields.
    fn product_bits(
        &self,
        state: &ModelState,
        mut bits: impl FnMut(u64, u8) -> Option<()>,
    ) -> Option<()> {
        if !state.extents.is_empty() || state.populations.len() != self.populations.len() {
            return None;
        }
        for population in &self.populations {
            let [identity] = population.member_types.as_slice() else {
                return None;
            };
            let fields = self.fields.get(identity)?;
            let members = state.populations.get(&population.key)?;
            let mut matched_members = 0;
            for key in self.universes.get(&population.key)? {
                let object = members.get(key.as_str());
                if object.is_some_and(|object| object.type_identity != *identity) {
                    return None;
                }
                bits(u64::from(object.is_some()), 1)?;
                let mut matched_fields = 0;
                for field in fields.iter() {
                    let value = object.and_then(|object| object.fields.get(&field.key));
                    if field.optional {
                        bits(u64::from(value.is_some()), 1)?;
                    } else if object.is_some() && value.is_none() {
                        return None;
                    }
                    matched_fields += usize::from(value.is_some());
                    let (word, width) = scalar(&field.value_type, value.map(|value| &**value))?;
                    bits(word, width)?;
                }
                if let Some(object) = object {
                    if matched_fields != object.fields.len() {
                        return None;
                    }
                    matched_members += 1;
                }
            }
            if matched_members != members.len() {
                return None;
            }
        }
        Some(())
    }
}

#[implements("FR-101-AC-21")]
fn append_identity_text(identity: &mut Vec<u8>, value: &str) -> Option<()> {
    identity
        .try_reserve(8_usize.checked_add(value.len())?)
        .ok()?;
    identity.extend_from_slice(&u64::try_from(value.len()).ok()?.to_le_bytes());
    identity.extend_from_slice(value.as_bytes());
    Some(())
}

#[implements("FR-101-AC-21")]
fn identity_text_len(current: usize, text_len: usize) -> Option<usize> {
    current.checked_add(8)?.checked_add(text_len)
}

fn scalar(ty: &ValueType, value: Option<&Value>) -> Option<(u64, u8)> {
    match ty {
        ValueType::Boolean => match value {
            None => Some((0, 1)),
            Some(Value::Boolean(value)) => Some((u64::from(*value), 1)),
            _ => None,
        },
        ValueType::Int(interval) => {
            let lower = interval.lower().to_u64()?;
            let upper = interval.upper().to_u64()?;
            let span = upper.checked_sub(lower)?;
            let width = u8::try_from(u64::BITS - span.leading_zeros()).ok()?;
            let word = match value {
                None => 0,
                Some(Value::Integer(value)) => value.to_u64()?.checked_sub(lower)?,
                _ => return None,
            };
            (word <= span).then_some((word, width))
        }
        _ => None,
    }
}

struct Loan<'a> {
    state: &'a mut ModelSimState,
    donor: &'a mut ModelSimState,
    packed: &'a mut PackedProductDirectory,
}

impl<'a> Loan<'a> {
    fn new(
        state: &'a mut ModelSimState,
        donor: &'a mut ModelSimState,
        packed: &'a mut PackedProductDirectory,
    ) -> Self {
        assert!(
            state.population_directory().is_empty(),
            "packed node has no native directory"
        );
        assert_eq!(
            donor.population_directory().len(),
            packed.population_count,
            "the donor remains compatible",
        );
        swap(state.population_directory(), donor.population_directory());
        let mut loan = Self {
            state,
            donor,
            packed,
        };
        loan.swap_populations();
        loan
    }

    fn swap_populations(&mut self) {
        for (native, retained) in self
            .state
            .population_directory()
            .values_mut()
            .zip(&mut self.packed.populations)
        {
            swap(
                native,
                retained.as_mut().expect("occupied packed population"),
            );
        }
    }
}

impl Drop for Loan<'_> {
    fn drop(&mut self) {
        self.swap_populations();
        swap(
            self.state.population_directory(),
            self.donor.population_directory(),
        );
    }
}

#[cfg(feature = "test-support")]
pub(super) mod test_support {
    use std::cell::{Cell, RefCell};
    use std::sync::Arc;

    use crate::simulation::test_probe::{probe, with_seen_set_probe, Packing, SeenSetProbe};

    use super::ModelSimState;

    /// Observed checked product directory storage operations.
    #[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
    pub struct ProductPackingEvents {
        /// Native directory releases backed by the packed row.
        pub retained: usize,
        /// Restorations through the original evaluator state's native owners.
        pub restored: usize,
        /// Number of ordinary charge attempts before the first restoration
        /// when a charge observer is active in the same execution.
        pub charges_before_first_restore: Option<usize>,
        /// Inline conversion attempts refused after backing and layout checks.
        pub declined_after_backing: usize,
        /// Native uses of the declined row under its original population owner.
        pub declined_row_native_uses: usize,
    }

    /// A charge attempted by the ordinary typed model product route.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub enum ProductRouteCharge {
        /// Retained bytes requested by the route.
        RetainedBytes(u64),
        /// A transition examined at the given zero-based charge ordinal.
        Transition(usize),
    }

    /// Ordinary product-route boundaries, observed without calling its
    /// cancellation handle or retaining any state.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub enum ProductRouteBoundary {
        /// Entry to the checked product before optional packing.
        Entered,
        /// The given discovered row is about to be expanded by its evaluator.
        BeforeExpansion(usize),
        /// The checked product returned to its caller.
        Exited,
    }

    type BoundaryObserver = Box<dyn Fn(ProductRouteBoundary)>;

    #[derive(Clone, Copy, Default)]
    struct Observation {
        events: ProductPackingEvents,
        decline_next_backed: bool,
        declined_population: Option<usize>,
    }

    thread_local! {
        static OBSERVED: Cell<Option<Observation>> = const { Cell::new(None) };
        static CHARGES: RefCell<Option<Vec<ProductRouteCharge>>> = const { RefCell::new(None) };
        static BOUNDARIES: RefCell<Option<BoundaryObserver>> = const { RefCell::new(None) };
    }

    /// Observe the actual typed product storage operations on this thread
    /// for the duration of the given checked product execution.
    pub fn observe_product_packing<R>(
        packing: Packing,
        run: impl FnOnce() -> R,
    ) -> (R, ProductPackingEvents) {
        with_seen_set_probe(SeenSetProbe { packing, ..probe() }, || observe(false, run))
    }

    /// Decline the first fully backed inline conversion before releasing its
    /// native directory. A subsequent candidate gets the same workspace.
    pub fn observe_first_backed_product_decline<R>(
        run: impl FnOnce() -> R,
    ) -> (R, ProductPackingEvents) {
        with_seen_set_probe(
            SeenSetProbe {
                packing: Packing::Auto,
                ..probe()
            },
            || observe(true, run),
        )
    }

    fn observe<R>(decline_next_backed: bool, run: impl FnOnce() -> R) -> (R, ProductPackingEvents) {
        struct Restore(Option<Observation>);
        impl Drop for Restore {
            fn drop(&mut self) {
                OBSERVED.set(self.0);
            }
        }

        let _restore = Restore(OBSERVED.replace(Some(Observation {
            decline_next_backed,
            ..Observation::default()
        })));
        let result = run();
        (result, product_packing_events().unwrap_or_default())
    }

    /// Read the active observer from an ordinary caller poll callback.
    #[must_use]
    pub fn product_packing_events() -> Option<ProductPackingEvents> {
        OBSERVED.get().map(|observation| observation.events)
    }

    /// Observe checked product dispatch boundaries under the ordinary entry.
    pub fn observe_product_boundaries<R>(
        observer: impl Fn(ProductRouteBoundary) + 'static,
        run: impl FnOnce() -> R,
    ) -> R {
        struct Restore(Option<BoundaryObserver>);
        impl Drop for Restore {
            fn drop(&mut self) {
                let _ = BOUNDARIES.replace(self.0.take());
            }
        }

        let _restore = Restore(BOUNDARIES.replace(Some(Box::new(observer))));
        run()
    }

    /// Mark entry and exit of an ordinary checked product for a test.
    #[doc(hidden)]
    #[must_use]
    pub fn begin_product_observation() -> ProductObservation {
        record_product_boundary(ProductRouteBoundary::Entered);
        ProductObservation(())
    }

    /// Scope of one observed product.
    #[doc(hidden)]
    pub struct ProductObservation(());

    impl Drop for ProductObservation {
        fn drop(&mut self) {
            record_product_boundary(ProductRouteBoundary::Exited);
        }
    }

    /// Mark an ordinary evaluation boundary for a test.
    #[doc(hidden)]
    pub fn record_product_boundary(boundary: ProductRouteBoundary) {
        BOUNDARIES.with_borrow(|observer| {
            if let Some(observer) = observer {
                observer(boundary);
            }
        });
    }

    /// Observe the ordinary route's ordered product charges and first attempt
    /// refused by its product budget.
    pub fn observe_product_charges<R>(run: impl FnOnce() -> R) -> (R, Vec<ProductRouteCharge>) {
        struct Restore(Option<Vec<ProductRouteCharge>>);
        impl Drop for Restore {
            fn drop(&mut self) {
                let _ = CHARGES.replace(self.0.take());
            }
        }

        let _restore = Restore(CHARGES.replace(Some(Vec::new())));
        let result = run();
        (result, CHARGES.take().unwrap_or_default())
    }

    /// Record a route charge attempt for the current test observer.
    #[doc(hidden)]
    pub fn record_product_charge(charge: ProductRouteCharge) {
        CHARGES.with_borrow_mut(|charges| {
            if let Some(charges) = charges {
                charges.push(charge);
            }
        });
    }

    pub(super) fn packing_is_off() -> bool {
        probe().packing == Packing::Off
    }

    fn population_identity(state: &ModelSimState) -> Option<usize> {
        state
            .state()
            .populations
            .values()
            .next()
            .map(|handle| Arc::as_ptr(handle) as usize)
    }

    pub(super) fn decline_backed(state: &ModelSimState) -> bool {
        let Some(mut test) = OBSERVED.get() else {
            return false;
        };
        if !test.decline_next_backed {
            return false;
        }
        test.decline_next_backed = false;
        test.events.declined_after_backing += 1;
        test.declined_population = population_identity(state);
        OBSERVED.set(Some(test));
        true
    }

    /// Observe the original owner at the native evaluation boundary.
    #[doc(hidden)]
    pub fn record_native_product_state(state: &ModelSimState) {
        if let Some(mut test) = OBSERVED.get() {
            if test.declined_population.is_some()
                && test.declined_population == population_identity(state)
            {
                test.events.declined_row_native_uses += 1;
                OBSERVED.set(Some(test));
            }
        }
    }

    pub(super) fn retained() {
        if let Some(mut test) = OBSERVED.get() {
            test.events.retained += 1;
            OBSERVED.set(Some(test));
        }
    }

    pub(super) fn restored() {
        if let Some(mut test) = OBSERVED.get() {
            if test.events.restored == 0 {
                test.events.charges_before_first_restore =
                    CHARGES.with_borrow(|charges| charges.as_ref().map(Vec::len));
            }
            test.events.restored += 1;
            OBSERVED.set(Some(test));
        }
    }
}
