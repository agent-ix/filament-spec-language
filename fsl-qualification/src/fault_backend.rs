// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-564's `execute` tool-failure cell: a backend outside FSL's evaluator
//! that faults.

use filament_eval::{CallFailure, Evaluation, UnsupportedEntry};
use filament_exact::{Cancel, ScalarLimits, Value};
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::execution::{
    CallLimits, EntrySelection, ExecutionBackend, PrepareFailure, PrepareLimits, PreparedEntries,
};
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::AdmittedObservations;

/// A test backend whose `prepare` succeeds and whose `call` returns
/// [`CallFailure::Fault`] (FR-564, FR-565). The driver links it into `fsl`
/// as a supplied backend, behind its test-only feature, so the cell reaches
/// the CLI.
#[derive(Clone, Copy, Debug, Default)]
pub struct FaultInjectingBackend;

/// What [`FaultInjectingBackend`] prepared: nothing, and no unsupported
/// entry.
#[derive(Clone, Copy, Debug)]
pub struct FaultInjectingPrepared;

impl ExecutionBackend for FaultInjectingBackend {
    fn backend_kind(&self) -> filament_eval::ExecutionBackendChoice {
        filament_eval::ExecutionBackendChoice::Jit
    }

    type Prepared<'p> = FaultInjectingPrepared;

    fn prepare<'p>(
        &self,
        _package: &'p CheckedPackage,
        _entries: &[EntrySelection],
        _limits: &PrepareLimits,
        _cancel: &Cancel,
    ) -> Result<Self::Prepared<'p>, PrepareFailure> {
        Ok(FaultInjectingPrepared)
    }
}

impl PreparedEntries for FaultInjectingPrepared {
    fn unsupported(&self) -> &[(EntrySelection, UnsupportedEntry)] {
        &[]
    }

    fn call(
        &self,
        _request: fsl_eval::execution::PreparedCall<'_>,
    ) -> Result<Evaluation, CallFailure> {
        Err(fault())
    }

    fn evaluate(
        &self,
        _clause: &QualifiedName,
        _input: &AdmittedObservations,
        _meter: &mut filament_exact::Meter,
        _cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure> {
        Err(fault())
    }

    fn evaluate_expression(
        &self,
        _expression: &filament_checked::model::expression::ExpressionRecord,
        _arguments: &[Value],
        _environment: &ObjectEnvironment,
        _limits: &CallLimits,
        _meter: &mut filament_exact::Meter,
        _cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure> {
        Err(fault())
    }
}

/// Builds the controlled backend fault used by the conformance matrix.
fn fault() -> CallFailure {
    CallFailure::Fault(InternalFault::new(
        "fsl-conformance",
        "the fault-injecting backend faults on every call",
    ))
}

#[cfg(test)]
mod tests {
    use super::FaultInjectingBackend;
    use filament_eval::{ExecutionBackendChoice, UnsupportedCause};
    use fsl_eval::execution::SuppliedBackends;
    use ix_trace_rs::trace;

    /// FR-296-AC-6: the fault backend fills the slot of the kind it declares
    /// and is not supplied under the other slot.
    #[trace("FR-296-AC-6", "FR-564-AC-3")]
    #[test]
    fn the_fault_backend_is_supplied_only_under_its_declared_kind() {
        let fault = FaultInjectingBackend;
        let jit_slot = SuppliedBackends {
            aot: None,
            jit: Some(&fault),
        };
        assert!(matches!(
            jit_slot.member(ExecutionBackendChoice::Jit),
            Ok(Some(_))
        ));
        let aot_slot = SuppliedBackends {
            aot: Some(&fault),
            jit: None,
        };
        let refused = aot_slot
            .member(ExecutionBackendChoice::Aot)
            .err()
            .expect("a kind mismatch is not supplied");
        assert_eq!(refused.cause, UnsupportedCause::NotSupplied);
    }
}
