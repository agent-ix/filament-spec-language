// SPDX-License-Identifier: AGPL-3.0-or-later
//! The facade's stable structural-ID module and package-internal accessors.

pub(crate) use fsl_package_base::internal::wire_id::*;
#[cfg(any(test, feature = "test-support"))]
pub use fsl_package_base::wire_id::resolved_package_value;
pub use fsl_package_base::wire_id::{
    certificate_identity, check_component_key_package, component_key_held,
    component_key_structural, component_key_structural_accounted, declared_id,
    foreign_id_container, key_holds_index_segment, key_subject_package, resolve_operand_slots,
    structural_id, structural_key, try_structural_id, write_operand_rows, AssumptionsRefusal,
    ComponentKeyRefusal, OperandIndexError, StructuralIdMaterializationError,
    StructuralKeyMaterializationError, StructuralKeys, WireGraph, WireGraphError,
    WireGraphPreparationError, WireIdError,
};
