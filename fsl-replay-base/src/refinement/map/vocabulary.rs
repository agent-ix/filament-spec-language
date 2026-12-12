// SPDX-License-Identifier: AGPL-3.0-or-later
//! The values mapping a concrete state returns (ADR-039 rank 0). The mapping
//! and lifting rules stay in the parent module.

use filament_checked::key::DeclarationKey;
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::temporal::UndefinedCause;
use fsl_semantics::model::state::ModelState;

use crate::model_check::counterexample::{MappingRowRef, ObjectKey};
use crate::proof_result::refinement_values::MappingUndetermined;

/// An abstract field a refinement leaves open, on one abstract object
/// (ADR-020 AX-2).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct HiddenSlot {
    /// The abstract object.
    pub object: ObjectKey,
    /// The abstract field no row defines.
    pub field: DeclarationKey,
}

/// Why `map_state` returned no state (FR-140).
#[derive(Debug)]
pub enum MappingFailure {
    /// A row evaluated undefined: the refinement is refuted at this state
    /// (ADR-020 RE-5).
    Undefined {
        /// The row.
        row: MappingRowRef,
        /// The concrete object it was evaluated for.
        object: Option<ObjectKey>,
        /// The evaluator's undefined cause.
        cause: Box<UndefinedCause>,
    },
    /// A row was refused or incomplete: the mapping is undetermined here
    /// (ADR-020 RE-4).
    Undetermined(MappingUndetermined),
    /// A system that is not the refinement's own was passed:
    /// `invalid_runtime_input`/`wrong-role-mapping`. It is not a verdict;
    /// the caller passed the wrong system, an internal fault of the calling
    /// code (FR-141).
    WrongSystem(CatalogCode),
    /// The evaluator hit an internal fault, with this catalog code. It is
    /// no row's outcome and takes no part in the failure order; the item
    /// settles `failed` (FSpec FR-383).
    Fault(CatalogCode),
}

/// The abstract state a concrete state maps to.
#[derive(Clone, Debug)]
pub struct MappedState {
    /// The abstract state with every hidden field unset.
    pub visible: ModelState,
    /// The abstract fields left open, in (object, field) order.
    pub hidden: Vec<HiddenSlot>,
}

/// Why a row's value could not be lifted into the abstract model.
#[derive(Debug)]
pub enum Lifting {
    /// A reference names an object whose most-specific type no object row
    /// names.
    Unmapped(DeclarationKey),
    /// The concrete state names an object its own system cannot reference.
    Fault,
}
