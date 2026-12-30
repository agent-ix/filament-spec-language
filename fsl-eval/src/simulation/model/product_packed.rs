// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical packed rows for finite typed model products.

use filament_checked::key::DeclarationKey;
use filament_exact::{Value, ValueType};
use fsl_eval_kernel::model_rows::{ModelRowArena, ModelRowError, ModelRowId, ProductKey};
use fsl_eval_kernel::row_view::{RowBuffer, RowRef, RowSchema, RowSchemaId};
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;

use super::{ModelSimState, ModelSystem};

const PRODUCT_RECORD_BYTES: usize = 64;

/// A product key and its owner-scoped canonical row storage.
#[derive(Debug)]
pub struct PackedProductDirectory {
    rows: ModelRowArena,
    key: ProductKey,
}

impl PackedProductDirectory {
    /// Ordered identity of the rows retained by this directory.
    #[must_use]
    pub fn key(&self) -> &ProductKey {
        &self.key
    }

    /// Borrow one canonical product row while its arena remains borrowed.
    pub fn row(&self, id: ModelRowId) -> Result<RowRef<'_>, ModelRowError> {
        self.rows.row(id)
    }

    /// Compare product identity with another owner by exact schema and row contents.
    pub fn structurally_eq(&self, other: &Self) -> Result<bool, ModelRowError> {
        self.key
            .structurally_eq(&self.rows, &other.key, &other.rows)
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

    /// Encode one finite product state into its owner-scoped canonical row.
    #[must_use]
    #[implements("FR-101-AC-21")]
    pub fn pack_product_directory(
        &self,
        state: &ModelSimState,
    ) -> Result<Option<PackedProductDirectory>, ModelRowError> {
        let Some(schema_bytes) = self.product_key_schema() else {
            return Ok(None);
        };
        let mut record = [0; PRODUCT_RECORD_BYTES];
        let mut offset = 0;
        if self
            .product_bits(state.state(), |word, width| {
                for bit in 0..width {
                    let slot = record.get_mut(offset / 8)?;
                    if word & (1 << bit) != 0 {
                        *slot |= 1 << (offset % 8);
                    }
                    offset += 1;
                }
                Some(())
            })
            .is_none()
        {
            return Ok(None);
        }
        let schema = RowSchema::new(
            product_row_schema_id(&schema_bytes),
            PRODUCT_RECORD_BYTES,
            PRODUCT_RECORD_BYTES * 8,
        );
        let mut buffer = RowBuffer::new();
        buffer
            .try_extend_from_slice(&record)
            .map_err(|_| ModelRowError::Allocation)?;
        let row = buffer.try_row(schema)?;
        let mut rows = ModelRowArena::try_new()?;
        let row_id = rows.intern(row)?;
        let mut product_rows = Vec::new();
        product_rows
            .try_reserve_exact(1)
            .map_err(|_| ModelRowError::Allocation)?;
        product_rows.push(row_id);
        let key = ProductKey::new_scoped(&rows, product_rows, schema_bytes)?;
        Ok(Some(PackedProductDirectory { rows, key }))
    }

    /// Walk the checked finite scalar shape in its canonical field order.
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

fn product_row_schema_id(bytes: &[u8]) -> RowSchemaId {
    use std::hash::{Hash, Hasher};

    let mut first = std::collections::hash_map::DefaultHasher::new();
    bytes.hash(&mut first);
    let mut second = std::collections::hash_map::DefaultHasher::new();
    1_u8.hash(&mut second);
    bytes.hash(&mut second);
    RowSchemaId((u128::from(first.finish()) << 64) | u128::from(second.finish()))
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

#[cfg(feature = "test-support")]
pub(super) mod test_support {
    use std::cell::RefCell;

    /// Ordinary checked product dispatch boundaries observed by traversal tests.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub enum ProductRouteBoundary {
        /// Entry to the checked product.
        Entered,
        /// A discovered row is about to be expanded.
        BeforeExpansion(usize),
        /// Return from the checked product.
        Exited,
    }

    type BoundaryObserver = Box<dyn Fn(ProductRouteBoundary)>;

    thread_local! {
        static BOUNDARIES: RefCell<Option<BoundaryObserver>> = const { RefCell::new(None) };
    }

    /// Scope of one observed checked product.
    #[must_use]
    pub struct ProductObservation(());

    impl Drop for ProductObservation {
        fn drop(&mut self) {
            record_product_boundary(ProductRouteBoundary::Exited);
        }
    }

    /// Observe checked product dispatch boundaries.
    pub fn observe_product_boundaries<R>(
        observer: impl Fn(ProductRouteBoundary) + 'static,
        run: impl FnOnce() -> R,
    ) -> R {
        struct Restore(Option<BoundaryObserver>);
        impl Drop for Restore {
            fn drop(&mut self) {
                BOUNDARIES.with_borrow_mut(|observer| {
                    *observer = self.0.take();
                });
            }
        }

        let previous =
            BOUNDARIES.with_borrow_mut(|slot| std::mem::replace(slot, Some(Box::new(observer))));
        let _restore = Restore(previous);
        run()
    }

    /// Mark entry and exit of an ordinary checked product for a test.
    #[must_use]
    pub fn begin_product_observation() -> ProductObservation {
        record_product_boundary(ProductRouteBoundary::Entered);
        ProductObservation(())
    }

    /// Record an ordinary evaluation boundary for a test observer.
    pub fn record_product_boundary(boundary: ProductRouteBoundary) {
        BOUNDARIES.with_borrow(|observer| {
            if let Some(observer) = observer {
                observer(boundary);
            }
        });
    }
}
