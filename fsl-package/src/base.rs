// SPDX-License-Identifier: AGPL-3.0-or-later
//! Facade aliases for shared base records used by the retained reader/writer modules.

pub(crate) use fsl_package_base::{
    ClockSelectionCause, ClockSelectionDeclaration, ClockSelectionRefusal, Emission,
    EmissionIdentity, EmissionIdentityKind, EmitRefusal, EqualityFactWitness,
    EqualityFactWitnessRow, EqualityOperandTypeRole, EqualityProducerEmissionRow, EqualityUnitRole,
    NativeJoinLimitError, OmissionCause, OmittedNode, OrderFault, SelectedModelEnumShapeCaseRow,
    SelectedModelEnumShapeRow, SelectedSourceCollectionRow, SelectedSourceRecordMemberRow,
    SelectedSourceRecordRow, SourceMapDefect, SourceObjectMemberFacts, SourceObjectOperationFacts,
    TemporalBindingRows, TemporalClauseRef, TemporalClockSelection, TemporalRows, UnsupportedWire,
    V2ReadRefusal,
};

pub(crate) use fsl_package_base::internal::{IdentityRowSelection, RetainedNodes};
