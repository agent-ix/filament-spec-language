// SPDX-License-Identifier: AGPL-3.0-or-later
//! Immutable operation operands whose addresses are embedded in generated code.

use filament_semantic_value::location::ExpressionLocation;
use fsl_plan::Repr;

/// Metadata shared by an operation's typed constant record.
pub(crate) struct OperandMeta {
    pub(crate) operands: [Repr; 2],
    pub(crate) location: ExpressionLocation,
    pub(crate) sites: [Option<ExpressionLocation>; 2],
}

/// The immutable record passed to one operation-specific shim.
pub(crate) struct OperandRecord<T> {
    pub(crate) data: T,
    pub(crate) meta: OperandMeta,
}

pub(crate) trait RetainedRecord: Send + Sync {}

impl<T: Send + Sync> RetainedRecord for T {}

/// Stable allocations retained beside the executable machine.
pub(crate) struct OperandPool<'p> {
    records: Vec<Box<dyn RetainedRecord + 'p>>,
}

impl<'p> OperandPool<'p> {
    pub(crate) fn new() -> Self {
        Self { records: Vec::new() }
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
