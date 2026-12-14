// SPDX-License-Identifier: AGPL-3.0-or-later
//! Every existing execution backend runs the same contract cases.
use filament_eval::ExecutionBackendChoice;
use fsl_qualification::backend_conformance;
use ix_trace_rs::trace;

#[trace("FR-294-AC-8", "FR-279-AC-7", "FR-296-AC-4")]
#[test]
fn common_scalars_and_actual_identity() {
    backend_conformance::scalar(
        ExecutionBackendChoice::Interpreter,
        &fsl_eval::execution::Interpreter,
    );
}

#[trace("FR-294-AC-8", "FR-294-AC-4", "FR-296-AC-2")]
#[test]
fn cancellation_bounds_and_typed_unsupported() {
    backend_conformance::operational(
        ExecutionBackendChoice::Interpreter,
        &fsl_eval::execution::Interpreter,
    );
}

#[trace("FR-294-AC-8")]
#[test]
fn state_clause_and_object_read() {
    backend_conformance::model(
        ExecutionBackendChoice::Interpreter,
        &fsl_eval::execution::Interpreter,
    );
}

#[trace("FR-294-AC-8")]
#[test]
#[should_panic(expected = "required common scalar executes")]
fn conformance_rejects_a_faulting_backend() {
    backend_conformance::scalar(
        ExecutionBackendChoice::Jit,
        &fsl_qualification::FaultInjectingBackend,
    );
}
