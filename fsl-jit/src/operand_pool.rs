// SPDX-License-Identifier: AGPL-3.0-or-later
//! Immutable operation operands whose addresses are embedded in generated code.

pub(crate) use fsl_plan::executor_data::{OperandMeta, OperandRecord};

pub(crate) trait RetainedRecord: Send + Sync {}

impl<T: Send + Sync> RetainedRecord for T {}

/// Stable allocations retained beside the executable machine.
pub(crate) struct OperandPool<'p> {
    records: Vec<Box<dyn RetainedRecord + 'p>>,
}

impl<'p> OperandPool<'p> {
    pub(crate) fn new() -> Self {
        Self {
            records: Vec::new(),
        }
    }

    /// Retain a typed record and return its stable address for generated code.
    pub(crate) fn retain<T: Send + Sync + 'p>(
        &mut self,
        record: OperandRecord<T>,
    ) -> *const OperandRecord<T> {
        let record = Box::new(record);
        let address = &*record as *const OperandRecord<T>;
        self.records.push(record);
        address
    }
}
