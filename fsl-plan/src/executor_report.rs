// SPDX-License-Identifier: AGPL-3.0-or-later
//! Optional per-call observations from the shared executor.

use filament_checked::node::RecordField;
use filament_exact::ObjectReference;
use filament_exact::{Stop, Value};
use filament_semantic_value::declaration::FieldRef;
use filament_semantic_value::location::ExpressionLocation;
use fsl_eval::context::EvalContext;
use ix_trace_rs::implements;

/// Receives selected clause-report events while one executor call is running.
///
/// The observer is attached to one executor instance and is never retained by
/// a prepared value. An implementation can copy the event data under the
/// supplied execution context's bounds and storage budget. Returning a stop
/// ends the same execution with that stop.
pub trait ExecutorObserver {
    /// Original positions retained by a checked sequence expression.
    #[implements("FR-560-AC-7")]
    fn sequence_origins(
        &mut self,
        _location: &ExpressionLocation,
        _element: &ExpressionLocation,
        _indices: &[usize],
        _exec: &EvalContext<'_>,
    ) -> Result<(), Stop> {
        Ok(())
    }

    /// Original positions retained by a checked map or filter result.
    #[implements("FR-560-AC-7")]
    fn computed_origins(
        &mut self,
        _location: &ExpressionLocation,
        _source: &ExpressionLocation,
        _indices: &[usize],
        _exec: &EvalContext<'_>,
    ) -> Result<(), Stop> {
        Ok(())
    }

    /// A checked query or fold binder entered an element, or its iteration
    /// completed and the binder left scope.
    fn iteration_element(
        &mut self,
        _source: &ExpressionLocation,
        _binder: usize,
        _position: Option<usize>,
        _element: Option<&Value>,
        _exec: &EvalContext<'_>,
    ) -> Result<(), Stop> {
        Ok(())
    }

    /// A checked call entered from the current expression.
    fn call_enter(
        &mut self,
        _location: &ExpressionLocation,
        _exec: &EvalContext<'_>,
    ) -> Result<(), Stop> {
        Ok(())
    }

    /// A checked call returned to the current expression.
    fn call_exit(&mut self, _location: &ExpressionLocation) -> Result<(), Stop> {
        Ok(())
    }

    /// The left operand that selected a short-circuit connective or `if` arm.
    #[implements("FR-560-AC-7")]
    fn decision(
        &mut self,
        location: &ExpressionLocation,
        value: bool,
        exec: &EvalContext<'_>,
    ) -> Result<(), Stop>;

    /// A checked field selection completed.
    #[implements("FR-560-AC-7")]
    fn field_read(
        &mut self,
        location: &ExpressionLocation,
        operand: &ExpressionLocation,
        record: &Value,
        field: &RecordField,
        value: &Value,
        exec: &EvalContext<'_>,
    ) -> Result<(), Stop>;

    /// A checked model-attribute selection completed.
    #[implements("FR-560-AC-7")]
    fn attribute_read(
        &mut self,
        location: &ExpressionLocation,
        operand: &ExpressionLocation,
        receiver: &ObjectReference,
        field: &FieldRef,
        value: &Value,
        exec: &EvalContext<'_>,
    ) -> Result<(), Stop>;

    /// An authored comparison completed.
    #[implements("FR-560-AC-7")]
    fn comparison(
        &mut self,
        location: &ExpressionLocation,
        left: &Value,
        right: &Value,
        result: bool,
        exec: &EvalContext<'_>,
    ) -> Result<(), Stop>;

    /// A quantifier decided early at one visited source position.
    #[implements("FR-560-AC-7")]
    fn quantifier_stop(
        &mut self,
        location: &ExpressionLocation,
        source_location: Option<&ExpressionLocation>,
        index: usize,
        element: &Value,
        result: bool,
        exec: &EvalContext<'_>,
    ) -> Result<(), Stop>;
}
