// SPDX-License-Identifier: AGPL-3.0-or-later
//! Immutable operation operands whose addresses are embedded in generated code.

pub(crate) use fsl_plan::executor_data::{OperandMeta, OperandRecord};

pub(crate) trait RetainedRecord: Send + Sync {}

impl<T: Send + Sync> RetainedRecord for T {}

/// Stable allocations retained beside the executable machine.
pub(crate) struct OperandPool<'p> {
    records: Vec<Box<dyn RetainedRecord + 'p>>,
    shallow_record_bytes: u64,
}

impl<'p> OperandPool<'p> {
    pub(crate) fn new() -> Self {
        Self {
            records: Vec::new(),
            shallow_record_bytes: 0,
        }
    }

    /// Retain a typed record and return its stable address for generated code.
    pub(crate) fn retain<T: Send + Sync + 'p>(
        &mut self,
        record: OperandRecord<T>,
    ) -> *const OperandRecord<T> {
        self.shallow_record_bytes = self
            .shallow_record_bytes
            .saturating_add(std::mem::size_of::<OperandRecord<T>>() as u64);
        let record = Box::new(record);
        let address = &*record as *const OperandRecord<T>;
        self.records.push(record);
        address
    }

    /// Number of stable operand records retained by the prepared machine.
    pub(crate) fn record_count(&self) -> usize {
        self.records.len()
    }

    /// Shallow sizes of retained record values, excluding their owned payloads
    /// and allocator overhead.
    pub(crate) const fn shallow_record_bytes(&self) -> u64 {
        self.shallow_record_bytes
    }
}
