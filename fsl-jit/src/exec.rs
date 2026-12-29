// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-568 (ADR-035): the one module of `fsl-jit` that holds `unsafe` code.
//!
//! Three things need it, and nothing else in the crate does:
//!
//! 1. the `extern "C"` kernel shim, which turns the context pointer generated
//!    code passes into a reference;
//! 2. the cast of a finalized function's address to a callable entry, and the
//!    call through it;
//! 3. releasing the executable memory of a module on drop.
//!
//! The translator ([`crate::translate`]) and every kernel operation
//! ([`crate::kernel`]) are safe code. Generated code reads
//! `EntryFrame::failed` and leaves the function when a shim set it; the
//! offsets it uses are the `offset_of!` constants below.
//!
//! The shim is the one place the execution's step counter advances and
//! cancellation is polled. Every loop iteration and every call in generated
//! code calls a shim (`IterationNext`, `FrameEnter`), so no compiled backedge
//! bypasses it.

use std::ffi::c_void;
use std::io;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};
use std::sync::Arc;
use std::sync::Mutex;

use cranelift_codegen::ir::{types, AbiParam};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_jit::{
    BranchProtection, JITBuilder, JITMemoryKind, JITMemoryProvider, JITModule, SystemMemoryProvider,
};
use cranelift_module::{FuncId, Linkage, Module, ModuleResult};
use filament_eval::StopRecord;
use filament_exact::Stop;
use filament_semantic_value::incomplete::UnavailableObservation;
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::loss::LocatedLoss;
use fsl_eval::context::EvalContext;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;

use crate::kernel::{Halt as KernelHalt, KernelState};
use crate::operand_pool::{OperandMeta, OperandRecord};

/// Why the backend stopped a run.
pub(crate) enum Halt {
    /// A kernel stop, at the node that made the call, with the execution's
    /// frame stack and step when it arose.
    Stop(Stop, ExpressionLocation, Box<StopRecord>),
    /// A semantic refusal owned by an evaluation family.
    FamilyRefused(
        Box<dyn filament_semantic_value::catalog::CatalogCoded>,
        ExpressionLocation,
        Box<StopRecord>,
    ),
    /// A semantic undefined result owned by an evaluation family.
    FamilyUndefined(
        Box<dyn filament_semantic_value::catalog::UndefinedCoded>,
        ExpressionLocation,
        Box<StopRecord>,
    ),
    /// A semantic incomplete result from a collection operation.
    FamilyIncomplete(
        Box<UnavailableObservation>,
        ExpressionLocation,
        Box<StopRecord>,
    ),
    /// A backend invariant broke.
    Fault(&'static str),
}

/// FR-568: the frame generated code runs over. Generated code reads
/// `failed`, `arguments` and `result` at the offsets [`FAILED_OFFSET`],
/// [`ARGUMENTS_OFFSET`] and [`RESULT_OFFSET`]; every other field is read only
/// by `exec`.
#[repr(C)]
pub(crate) struct EntryFrame<'a, 'e> {
    failed: u64,
    arguments: *const i64,
    result: i64,
    state: KernelState<'a, 'e>,
    halt: Option<Halt>,
    root_frame_base: Option<usize>,
    #[cfg(feature = "test-support")]
    checkpoint: Option<&'a (dyn Fn(crate::CallCheckpoint) + Send + Sync)>,
}

/// The `repr(C)` offset of `EntryFrame::failed`.
pub(crate) const FAILED_OFFSET: i32 =
    std::mem::offset_of!(EntryFrame<'static, 'static>, failed) as i32;
/// The `repr(C)` offset of `EntryFrame::arguments`.
pub(crate) const ARGUMENTS_OFFSET: i32 =
    std::mem::offset_of!(EntryFrame<'static, 'static>, arguments) as i32;
/// The `repr(C)` offset of `EntryFrame::result`.
pub(crate) const RESULT_OFFSET: i32 =
    std::mem::offset_of!(EntryFrame<'static, 'static>, result) as i32;

impl<'a, 'e> EntryFrame<'a, 'e> {
    /// A frame with nothing failed, running under `exec`.
    #[implements("NFR-130-AC-5")]
    pub(crate) fn new(
        exec: &'a mut EvalContext<'e>,
        graph: &'a SourceCheckedGraph,
        environment: Option<&'a ObjectEnvironment>,
        initial_live_occurrences: u64,
        live_occurrence_limit: u64,
    ) -> Self {
        Self::new_observed(
            exec,
            graph,
            environment,
            initial_live_occurrences,
            live_occurrence_limit,
            None,
        )
    }

    pub(crate) fn new_observed(
        exec: &'a mut EvalContext<'e>,
        graph: &'a SourceCheckedGraph,
        environment: Option<&'a ObjectEnvironment>,
        initial_live_occurrences: u64,
        live_occurrence_limit: u64,
        observer: Option<&'a mut dyn fsl_plan::ExecutorObserver>,
    ) -> Self {
        let state = KernelState::new(
            exec,
            graph,
            environment,
            initial_live_occurrences,
            live_occurrence_limit,
        );
        let state = match observer {
            Some(observer) => state.with_observer(observer),
            None => state,
        };
        Self {
            failed: 0,
            arguments: std::ptr::null(),
            result: 0,
            state,
            halt: None,
            root_frame_base: None,
            #[cfg(feature = "test-support")]
            checkpoint: None,
        }
    }

    #[cfg(feature = "test-support")]
    pub(crate) fn with_checkpoint(
        mut self,
        checkpoint: Option<&'a (dyn Fn(crate::CallCheckpoint) + Send + Sync)>,
    ) -> Self {
        self.checkpoint = checkpoint;
        self
    }

    #[cfg(feature = "test-support")]
    pub(crate) fn observe(&self, checkpoint: crate::CallCheckpoint) {
        if let Some(observe) = self.checkpoint {
            observe(checkpoint);
        }
    }

    /// Why the run stopped, if it did.
    pub(crate) fn into_halt(&mut self) -> Option<Halt> {
        self.halt.take()
    }

    pub(crate) fn set_root_frame_base(&mut self, base: usize) {
        self.root_frame_base = Some(base);
    }

    #[implements("FR-1056-AC-3")]
    fn finish_entry(&mut self, status: u32) -> Result<Status, EntryRefusal> {
        if let Err(invariant) = self.state.unwind_calls() {
            self.halt = Some(Halt::Fault(invariant.invariant()));
            self.failed = 1;
            return Err(EntryRefusal::Status);
        }
        match status {
            0 => Ok(Status::Completed),
            1 => Ok(Status::Stopped),
            _ => Err(EntryRefusal::Status),
        }
    }

    pub(crate) fn peak_live_occurrences(&self) -> u64 {
        self.state.peak_live_occurrences
    }

    /// Count the root call frame after its arguments have been copied into
    /// this frame.
    pub(crate) fn argument_occurrences(
        &self,
        arguments: &[&filament_exact::Value],
    ) -> Result<Option<u64>, Stop> {
        crate::kernel::frame_occurrences(arguments, self.state.exec())
    }

    /// Admit a root frame after parameter binding has completed.
    pub(crate) fn admit_initial_frame(
        &mut self,
        next: Option<u64>,
        live_limit: u64,
    ) -> Result<(), Stop> {
        self.state.admit_initial_frame(next, live_limit)
    }

    /// The value the entry returned.
    pub(crate) fn result(&self) -> i64 {
        self.result
    }

    /// Store an exact value and return its register handle.
    pub(crate) fn store_value(&mut self, value: &filament_exact::Value) -> Result<i64, Stop> {
        self.state.store_value(value)
    }

    /// Retain a value the clause binder has already admitted.
    pub(crate) fn store_admitted_reference(
        &mut self,
        value: &filament_exact::ObjectReference,
    ) -> Result<i64, Stop> {
        self.state.store_admitted_reference(value)
    }

    /// The original execution handle at the result-copy boundary.
    pub(crate) fn cancel(&self) -> &filament_exact::Cancel {
        self.state.exec().bounds().cancel()
    }

    /// Copy the exact value returned in the result register under the
    /// execution's bounds.
    pub(crate) fn result_value(&self) -> Result<Option<filament_exact::Value>, Stop> {
        let exec = self.state.exec();
        self.state
            .value(self.result)
            .map(|value| value.checked_copy(exec.bounds(), exec.builder()))
            .transpose()
    }

    /// The loss records produced by completed kernel operations, moved out.
    pub(crate) fn take_losses(&mut self) -> Vec<LocatedLoss> {
        self.state.take_losses()
    }

    /// The record of a stop arising now: the frame stack and the step.
    pub(crate) fn stop_record(&self, stop: Option<&Stop>) -> Box<StopRecord> {
        self.state.stop_record(stop)
    }
}

impl Drop for EntryFrame<'_, '_> {
    fn drop(&mut self) {
        if let Some(base) = self.root_frame_base {
            self.state.pop_frames_to(base);
        }
    }
}

/// Adapt a typed kernel result into the generated caller's status frame.
fn invoke_operation(
    frame: &mut EntryFrame<'_, '_>,
    meta: &OperandMeta,
    (a, b): (i64, i64),
    operation: impl FnOnce(&mut KernelState<'_, '_>) -> Result<i64, KernelHalt>,
) -> i64 {
    let location = meta.location.clone();
    if let Err(stop) = frame.state.dispatch() {
        let stop_record = frame.state.stop_record(Some(&stop));
        frame.halt = Some(Halt::Stop(stop, location, stop_record));
        frame.failed = 1;
        return 0;
    }
    if let Some((stop, location)) = frame.state.operand_refusal_meta(meta, (a, b)) {
        let stop_record = frame.state.stop_record(Some(&stop));
        frame.halt = Some(Halt::Stop(stop, location, stop_record));
        frame.failed = 1;
        return 0;
    }
    match operation(&mut frame.state) {
        Ok(value) => {
            #[cfg(feature = "test-support")]
            frame.observe(crate::CallCheckpoint::KernelOperation);
            value
        }
        Err(KernelHalt::Stop(stop)) => {
            let stop_record = frame.state.stop_record(Some(&stop));
            frame.halt = Some(Halt::Stop(stop, location, stop_record));
            frame.failed = 1;
            0
        }
        Err(KernelHalt::MalformedNumber(stop, operation)) => {
            let mut stop_record = frame.state.stop_record(Some(&stop));
            stop_record.operation = Some(operation);
            frame.halt = Some(Halt::Stop(stop, location, stop_record));
            frame.failed = 1;
            0
        }
        Err(KernelHalt::LocatedStop(stop, location)) => {
            let stop_record = frame.state.stop_record(Some(&stop));
            frame.halt = Some(Halt::Stop(stop, location, stop_record));
            frame.failed = 1;
            0
        }
        Err(KernelHalt::FamilyRefused(cause)) => {
            let stop_record = frame.state.stop_record(None);
            frame.halt = Some(Halt::FamilyRefused(cause, location, stop_record));
            frame.failed = 1;
            0
        }
        Err(KernelHalt::FamilyUndefined(cause)) => {
            let stop_record = frame.state.stop_record(None);
            frame.halt = Some(Halt::FamilyUndefined(cause, location, stop_record));
            frame.failed = 1;
            0
        }
        Err(KernelHalt::FamilyIncomplete(cause)) => {
            let stop_record = frame.state.stop_record(None);
            frame.halt = Some(Halt::FamilyIncomplete(cause, location, stop_record));
            frame.failed = 1;
            0
        }
        Err(KernelHalt::Fault(invariant)) => {
            frame.halt = Some(Halt::Fault(invariant));
            frame.failed = 1;
            0
        }
    }
}

/// The immutable literal record read by `literal_shim`.
type LiteralRecord = OperandRecord<&'static filament_exact::Value>;

/// Store an exact literal through its operation-specific imported symbol.
///
/// # Safety
/// `frame` is the exclusively borrowed `EntryFrame` for the current generated
/// call, and `record` points into the immutable pool retained by its
/// `PreparedJit` for the lifetime of this machine code.
unsafe extern "C" fn literal_shim(
    frame: *mut c_void,
    record: *const LiteralRecord,
    a: i64,
    b: i64,
) -> i64 {
    // SAFETY: upheld by this shim's caller: the frame is unique for this call
    // and the record address is embedded from the prepared value's pool.
    let frame = unsafe { &mut *frame.cast::<EntryFrame<'_, '_>>() };
    // SAFETY: the pool allocation outlives the generated code and is immutable.
    let record = unsafe { &*record };
    invoke_operation(frame, &record.meta, (a, b), |state| {
        state.run_literal(record.data)
    })
}

macro_rules! typed_shim {
    ($name:ident, $data:ty, $operation:expr) => {
        #[implements("FR-561-AC-1")]
        unsafe extern "C" fn $name(
            frame: *mut c_void,
            record: *const OperandRecord<$data>,
            a: i64,
            b: i64,
        ) -> i64 {
            // SAFETY: generated code passes the unique active frame and the
            // stable record address embedded during translation.
            let frame = unsafe { &mut *frame.cast::<EntryFrame<'_, '_>>() };
            // SAFETY: the record is retained by PreparedJit after Machine.
            let record = unsafe { &*record };
            invoke_operation(frame, &record.meta, (a, b), |state| {
                ($operation)(state, record, a, b)
            })
        }
    };
}

typed_shim!(
    frame_start_shim,
    filament_exact::NodeKey,
    |state: &mut KernelState<'_, '_>, record: &OperandRecord<filament_exact::NodeKey>, _, _| {
        state.run_frame_start(&record.data)
    }
);
typed_shim!(
    frame_argument_shim,
    crate::shim::FrameArgumentData,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::FrameArgumentData>,
     a,
     b| { state.run_frame_argument(record, a, b) }
);
typed_shim!(frame_enter_shim, (), |state: &mut KernelState<'_, '_>,
                                   record: &OperandRecord<()>,
                                   a,
                                   _| {
    state.enter_frame(a)?;
    state.observe_call_enter(&record.meta.location)?;
    Ok(0)
});
typed_shim!(
    frame_address_shim,
    (),
    |state: &mut KernelState<'_, '_>, _, a, _| {
        let slots = state.run_frame_words(a)?;
        i64::try_from(slots.as_mut_ptr() as usize)
            .map_err(|_| KernelHalt::Fault("executor-call-frame-address"))
    }
);
typed_shim!(
    continuation_start_shim,
    (),
    |state: &mut KernelState<'_, '_>, _, a, _| state.run_continuation_start(a)
);
typed_shim!(
    continuation_store_shim,
    usize,
    |state: &mut KernelState<'_, '_>, record: &OperandRecord<usize>, a, b| {
        state.run_continuation_store(record.data, a, b)
    }
);
typed_shim!(
    continuation_load_shim,
    usize,
    |state: &mut KernelState<'_, '_>, record: &OperandRecord<usize>, a, _| {
        state.run_continuation_load(record.data, a)
    }
);
typed_shim!(
    continuation_release_shim,
    (),
    |state: &mut KernelState<'_, '_>, _, a, _| state.release_continuation(a)
);
typed_shim!(frame_leave_shim, (), |state: &mut KernelState<'_, '_>,
                                   record: &OperandRecord<()>,
                                   a,
                                   _| {
    state.leave_frame(a)?;
    state.observe_call_exit(&record.meta.location)?;
    Ok(0)
});
typed_shim!(
    check_native_shim,
    fsl_plan::NativeArithmetic,
    |state: &mut KernelState<'_, '_>, record: &OperandRecord<fsl_plan::NativeArithmetic>, a, b| {
        state.run_check_native(&record.data, a, b)
    }
);
typed_shim!(integer_add_shim, (), |state: &mut KernelState<'_, '_>,
                                   record: &OperandRecord<()>,
                                   a,
                                   b| {
    state.run_integer_add(record.meta.operands, a, b)
});
typed_shim!(
    integer_subtract_shim,
    (),
    |state: &mut KernelState<'_, '_>, record: &OperandRecord<()>, a, b| {
        state.run_integer_subtract(record.meta.operands, a, b)
    }
);
typed_shim!(
    integer_multiply_shim,
    (),
    |state: &mut KernelState<'_, '_>, record: &OperandRecord<()>, a, b| {
        state.run_integer_multiply(record.meta.operands, a, b)
    }
);
typed_shim!(
    rational_add_shim,
    &'static filament_exact::RationalDomain,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<&'static filament_exact::RationalDomain>,
     a,
     b| { state.run_rational_add(record.data, a, b) }
);
typed_shim!(
    rational_subtract_shim,
    &'static filament_exact::RationalDomain,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<&'static filament_exact::RationalDomain>,
     a,
     b| { state.run_rational_subtract(record.data, a, b) }
);
typed_shim!(
    rational_multiply_shim,
    &'static filament_exact::RationalDomain,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<&'static filament_exact::RationalDomain>,
     a,
     b| { state.run_rational_multiply(record.data, a, b) }
);
typed_shim!(
    rational_divide_shim,
    &'static filament_exact::RationalDomain,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<&'static filament_exact::RationalDomain>,
     a,
     b| { state.run_rational_divide(record.data, a, b) }
);
typed_shim!(
    rational_negate_shim,
    &'static filament_exact::RationalDomain,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<&'static filament_exact::RationalDomain>,
     a,
     _| { state.run_rational_negate(record.data, a) }
);
typed_shim!(
    decimal_add_shim,
    &'static filament_exact::DecimalType,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<&'static filament_exact::DecimalType>,
     a,
     b| { state.run_decimal_add(record.data, &record.meta.location, a, b) }
);
typed_shim!(
    decimal_subtract_shim,
    &'static filament_exact::DecimalType,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<&'static filament_exact::DecimalType>,
     a,
     b| { state.run_decimal_subtract(record.data, &record.meta.location, a, b) }
);
typed_shim!(
    decimal_multiply_shim,
    &'static filament_exact::DecimalType,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<&'static filament_exact::DecimalType>,
     a,
     b| { state.run_decimal_multiply(record.data, &record.meta.location, a, b) }
);
typed_shim!(
    decimal_divide_shim,
    &'static filament_exact::DecimalType,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<&'static filament_exact::DecimalType>,
     a,
     b| { state.run_decimal_divide(record.data, &record.meta.location, a, b) }
);
typed_shim!(
    decimal_negate_shim,
    &'static filament_exact::DecimalType,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<&'static filament_exact::DecimalType>,
     a,
     _| { state.run_decimal_negate(record.data, &record.meta.location, a) }
);
typed_shim!(negate_shim, (), |state: &mut KernelState<'_, '_>,
                              record: &OperandRecord<()>,
                              a,
                              _| {
    state.run_negate(record.meta.operands, a)
});
typed_shim!(
    divide_quotient_shim,
    crate::shim::DivideOperationData,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::DivideOperationData>,
     a,
     b| { state.run_divide_quotient(&record.data, record.meta.operands, a, b) }
);
typed_shim!(
    divide_remainder_shim,
    crate::shim::DivideOperationData,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::DivideOperationData>,
     a,
     b| { state.run_divide_remainder(&record.data, record.meta.operands, a, b) }
);
typed_shim!(modulo_shim, (), |state: &mut KernelState<'_, '_>,
                              record: &OperandRecord<()>,
                              a,
                              b| {
    state.run_modulo(record.meta.operands, a, b)
});
typed_shim!(
    exact_divide_shim,
    &'static filament_exact::RationalDomain,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<&'static filament_exact::RationalDomain>,
     a,
     b| { state.run_exact_divide(record.data, record.meta.operands, a, b) }
);
typed_shim!(
    order_less_shim,
    crate::shim::OrderOperationData,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::OrderOperationData>,
     a,
     b| {
        state.run_order(
            filament_exact::OrderingOperator::Less,
            filament_exact::ComparisonOperator::Less,
            record.data.kind,
            record.meta.operands,
            a,
            b,
            &record.meta.location,
        )
    }
);
typed_shim!(
    order_less_equal_shim,
    crate::shim::OrderOperationData,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::OrderOperationData>,
     a,
     b| {
        state.run_order(
            filament_exact::OrderingOperator::LessOrEqual,
            filament_exact::ComparisonOperator::LessOrEqual,
            record.data.kind,
            record.meta.operands,
            a,
            b,
            &record.meta.location,
        )
    }
);
typed_shim!(
    order_greater_shim,
    crate::shim::OrderOperationData,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::OrderOperationData>,
     a,
     b| {
        state.run_order(
            filament_exact::OrderingOperator::Greater,
            filament_exact::ComparisonOperator::Greater,
            record.data.kind,
            record.meta.operands,
            a,
            b,
            &record.meta.location,
        )
    }
);
typed_shim!(
    order_greater_equal_shim,
    crate::shim::OrderOperationData,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::OrderOperationData>,
     a,
     b| {
        state.run_order(
            filament_exact::OrderingOperator::GreaterOrEqual,
            filament_exact::ComparisonOperator::GreaterOrEqual,
            record.data.kind,
            record.meta.operands,
            a,
            b,
            &record.meta.location,
        )
    }
);
typed_shim!(
    equality_shim,
    crate::shim::EqualityOperationData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::EqualityOperationData<'static>>,
     a,
     b| {
        state.run_equality(
            &record.data,
            record.meta.operands,
            a,
            b,
            &record.meta.location,
        )
    }
);
typed_shim!(not_shim, (), |state: &mut KernelState<'_, '_>, _, a, _| {
    state.run_not(a)
});
typed_shim!(and_shim, (), |state: &mut KernelState<'_, '_>,
                           record: &OperandRecord<()>,
                           a,
                           b| {
    state.run_and(a, b, &record.meta.location)
});
typed_shim!(or_shim, (), |state: &mut KernelState<'_, '_>,
                          record: &OperandRecord<()>,
                          a,
                          b| {
    state.run_or(a, b, &record.meta.location)
});
typed_shim!(implies_shim, (), |state: &mut KernelState<'_, '_>,
                               record: &OperandRecord<()>,
                               a,
                               b| state
    .run_implies(a, b, &record.meta.location));

/// Observe an `if` selector without taking another execution dispatch.
#[implements("FR-560-AC-7")]
unsafe extern "C" fn observe_decision_shim(
    frame: *mut c_void,
    record: *const OperandRecord<()>,
    value: i64,
    _b: i64,
) -> i64 {
    // SAFETY: generated code passes the active, unique frame and a stable
    // operand record retained by PreparedJit.
    let frame = unsafe { &mut *frame.cast::<EntryFrame<'_, '_>>() };
    if frame.failed != 0 {
        return 0;
    }
    // SAFETY: the immutable operand record is retained for the entry's life.
    let record = unsafe { &*record };
    match frame
        .state
        .observe_decision(&record.meta.location, value != 0)
    {
        Ok(()) => 0,
        Err(KernelHalt::Stop(stop)) => {
            let stop_record = frame.state.stop_record(Some(&stop));
            frame.halt = Some(Halt::Stop(stop, record.meta.location.clone(), stop_record));
            frame.failed = 1;
            0
        }
        Err(_) => {
            frame.halt = Some(Halt::Fault("jit-clause-decision-observer-halt"));
            frame.failed = 1;
            0
        }
    }
}
typed_shim!(materialize_shim, (), |state: &mut KernelState<'_, '_>,
                                   record: &OperandRecord<()>,
                                   a,
                                   _| {
    state.run_materialize(record.meta.operands, a)
});
typed_shim!(unbox_shim, (), |state: &mut KernelState<'_, '_>,
                             _,
                             a,
                             _| state
    .run_unbox(a));
typed_shim!(size_shim, (), |state: &mut KernelState<'_, '_>, _, a, _| {
    state.run_size(a)
});
typed_shim!(
    population_objects_shim,
    crate::shim::PopulationObjectsData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::PopulationObjectsData<'static>>,
     _,
     _| { state.run_population_objects(&record.data) }
);
typed_shim!(
    named_all_instances_shim,
    crate::shim::NamedAllInstancesData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::NamedAllInstancesData<'static>>,
     _,
     _| { state.run_named_all_instances(&record.data) }
);
typed_shim!(
    sequence_bound_shim,
    (),
    |state: &mut KernelState<'_, '_>, record: &OperandRecord<()>, a, _| {
        state.run_sequence_bound(record.meta.operands, a)
    }
);
typed_shim!(
    sequence_start_shim,
    (),
    |state: &mut KernelState<'_, '_>, record: &OperandRecord<()>, a, b| {
        state.run_sequence_start(record.meta.operands, a, b)
    }
);
typed_shim!(
    sequence_has_next_shim,
    (),
    |state: &mut KernelState<'_, '_>, _, a, _| state.run_sequence_has_next(a)
);
typed_shim!(
    sequence_advance_shim,
    (),
    |state: &mut KernelState<'_, '_>, _, a, _| state.run_sequence_advance(a)
);
typed_shim!(
    sequence_push_shim,
    crate::shim::SequencePushData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::SequencePushData<'static>>,
     a,
     b| { state.run_sequence_push(&record.data, record.meta.operands, a, b) }
);
typed_shim!(
    sequence_finish_shim,
    &'static filament_exact::CollectionType,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<&'static filament_exact::CollectionType>,
     a,
     _| { state.run_sequence_finish(record.data, a, &record.meta.location) }
);
typed_shim!(build_start_shim, (), |state: &mut KernelState<'_, '_>,
                                   _,
                                   _,
                                   _| {
    state.run_build_start()
});
typed_shim!(
    build_value_shim,
    crate::shim::BuildValueData,
    |state: &mut KernelState<'_, '_>, record: &OperandRecord<crate::shim::BuildValueData>, a, b| {
        state.run_build_value(&record.data, record.meta.operands, a, b)
    }
);
typed_shim!(
    build_record_shim,
    crate::shim::BuildRecordData<()>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::BuildRecordData<()>>,
     a,
     _| state.run_build_record(&record.data, a)
);
typed_shim!(
    build_tuple_shim,
    crate::shim::BuildTupleData,
    |state: &mut KernelState<'_, '_>, record: &OperandRecord<crate::shim::BuildTupleData>, a, _| {
        state.run_build_tuple(&record.data, a)
    }
);
typed_shim!(
    build_union_shim,
    crate::shim::BuildUnionData,
    |state: &mut KernelState<'_, '_>, record: &OperandRecord<crate::shim::BuildUnionData>, a, _| {
        state.run_build_union(&record.data, a)
    }
);
typed_shim!(
    build_collection_shim,
    crate::shim::BuildCollectionData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::BuildCollectionData<'static>>,
     a,
     _| state.run_build_collection(&record.data, a)
);
typed_shim!(
    union_is_member_shim,
    crate::shim::UnionMemberData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::UnionMemberData<'static>>,
     a,
     _| { state.run_union_is_member(&record.data, a) }
);
typed_shim!(
    union_payload_shim,
    crate::shim::UnionPayloadData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::UnionPayloadData<'static>>,
     a,
     _| { state.run_union_payload(&record.data, a) }
);
typed_shim!(
    field_shim,
    crate::shim::FieldData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::FieldData<'static>>,
     a,
     _| state.run_field(&record.data, a, &record.meta.location)
);
typed_shim!(present_shim, (), |state: &mut KernelState<'_, '_>,
                               _,
                               a,
                               _| {
    state.run_present(a)
});
typed_shim!(
    option_value_shim,
    (),
    |state: &mut KernelState<'_, '_>, _, a, _| { state.run_option_value(a) }
);
typed_shim!(
    option_some_shim,
    crate::shim::OptionSomeData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::OptionSomeData<'static>>,
     a,
     _| { state.run_option_some(&record.data, a) }
);
typed_shim!(
    attribute_shim,
    crate::shim::AttributeData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::AttributeData<'static>>,
     a,
     _| { state.run_attribute(&record.data, a, &record.meta.location) }
);
typed_shim!(
    navigate_shim,
    crate::shim::NavigateData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::NavigateData<'static>>,
     a,
     _| { state.run_navigate(&record.data, a) }
);
typed_shim!(
    contains_shim,
    crate::shim::ContainsData,
    |state: &mut KernelState<'_, '_>, record: &OperandRecord<crate::shim::ContainsData>, a, b| {
        state.run_contains(&record.data, record.meta.operands, a, b)
    }
);
typed_shim!(
    tuple_project_shim,
    crate::shim::TupleProjectData,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::TupleProjectData>,
     a,
     _| state.run_tuple_project(&record.data, a)
);
typed_shim!(index_shim, (), |state: &mut KernelState<'_, '_>,
                             record: &OperandRecord<()>,
                             a,
                             b| {
    state.run_index(record.meta.operands, a, b)
});
typed_shim!(drop_first_shim, (), |state: &mut KernelState<'_, '_>,
                                  _,
                                  a,
                                  _| {
    state.run_drop_first(a)
});
typed_shim!(
    remove_one_shim,
    crate::shim::RemoveOneData,
    |state: &mut KernelState<'_, '_>, record: &OperandRecord<crate::shim::RemoveOneData>, a, b| {
        state.run_remove_one(&record.data, record.meta.operands, a, b)
    }
);
typed_shim!(
    flatten_shim,
    crate::shim::FlattenData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::FlattenData<'static>>,
     a,
     _| state.run_flatten(&record.data, a)
);
typed_shim!(
    convert_collection_shim,
    crate::shim::ConvertCollectionData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::ConvertCollectionData<'static>>,
     a,
     _| state.run_convert_collection(&record.data, a)
);
typed_shim!(
    convert_decimal_shim,
    crate::shim::ConvertDecimalData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::ConvertDecimalData<'static>>,
     a,
     _| state.run_convert_decimal(&record.data, &record.meta.location, a)
);
typed_shim!(
    convert_text_shim,
    crate::shim::ConvertTextData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::ConvertTextData<'static>>,
     a,
     _| state.run_convert_text(&record.data, &record.meta.location, record.meta.operands, a)
);
typed_shim!(
    convert_scalar_shim,
    crate::shim::ConvertScalarData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::ConvertScalarData<'static>>,
     a,
     _| state.run_convert_scalar(&record.data, record.meta.operands, a)
);
typed_shim!(
    reaches_shim,
    crate::shim::ReachesData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::ReachesData<'static>>,
     a,
     b| state.run_reaches(&record.data, a, b)
);
typed_shim!(
    coerce_shim,
    crate::shim::CoerceData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::CoerceData<'static>>,
     a,
     _| state.run_coerce(&record.data, record.meta.operands, a)
);
typed_shim!(
    iteration_start_shim,
    crate::shim::IterationStartData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::IterationStartData<'static>>,
     a,
     b| state.run_iteration_start(&record.data, record.meta.operands, a, b)
);
typed_shim!(
    iteration_next_shim,
    crate::shim::IterationNextData,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::IterationNextData>,
     a,
     _| state.run_iteration_next(&record.data, a)
);
typed_shim!(
    iteration_accumulator_shim,
    crate::shim::IterationAccumulatorData,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::IterationAccumulatorData>,
     a,
     _| state.run_iteration_accumulator(&record.data, a)
);
typed_shim!(
    iteration_absorb_shim,
    crate::shim::IterationAbsorbData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::IterationAbsorbData<'static>>,
     a,
     b| state.run_iteration_absorb(
        &record.data,
        record.meta.operands,
        a,
        b,
        &record.meta.location
    )
);
typed_shim!(
    iteration_finish_shim,
    crate::shim::IterationFinishData<'static>,
    |state: &mut KernelState<'_, '_>,
     record: &OperandRecord<crate::shim::IterationFinishData<'static>>,
     a,
     _| state.run_iteration_finish(&record.data, a, &record.meta.location)
);

/// The declared kernel shim of a module.
#[derive(Clone, Copy)]
pub(crate) struct Shim {
    literal: FuncId,
    check_native: FuncId,
    integer_add: FuncId,
    integer_subtract: FuncId,
    integer_multiply: FuncId,
    rational_add: FuncId,
    rational_subtract: FuncId,
    rational_multiply: FuncId,
    rational_divide: FuncId,
    rational_negate: FuncId,
    decimal_add: FuncId,
    decimal_subtract: FuncId,
    decimal_multiply: FuncId,
    decimal_divide: FuncId,
    decimal_negate: FuncId,
    negate: FuncId,
    divide_quotient: FuncId,
    divide_remainder: FuncId,
    modulo: FuncId,
    exact_divide: FuncId,
    order_less: FuncId,
    order_less_equal: FuncId,
    order_greater: FuncId,
    order_greater_equal: FuncId,
    equality: FuncId,
    not: FuncId,
    and: FuncId,
    or: FuncId,
    implies: FuncId,
    observe_decision: FuncId,
    materialize: FuncId,
    unbox: FuncId,
    size: FuncId,
    population_objects: FuncId,
    named_all_instances: FuncId,
    sequence_bound: FuncId,
    sequence_start: FuncId,
    sequence_has_next: FuncId,
    sequence_advance: FuncId,
    sequence_push: FuncId,
    sequence_finish: FuncId,
    build_start: FuncId,
    build_value: FuncId,
    union_is_member: FuncId,
    union_payload: FuncId,
    field: FuncId,
    present: FuncId,
    option_value: FuncId,
    option_some: FuncId,
    attribute: FuncId,
    navigate: FuncId,
    contains: FuncId,
    tuple_project: FuncId,
    build_record: FuncId,
    build_tuple: FuncId,
    build_union: FuncId,
    build_collection: FuncId,
    index: FuncId,
    drop_first: FuncId,
    remove_one: FuncId,
    flatten: FuncId,
    convert_collection: FuncId,
    convert_decimal: FuncId,
    convert_text: FuncId,
    convert_scalar: FuncId,
    reaches: FuncId,
    coerce: FuncId,
    iteration_start: FuncId,
    iteration_next: FuncId,
    iteration_accumulator: FuncId,
    iteration_absorb: FuncId,
    iteration_finish: FuncId,
    frame_start: FuncId,
    frame_argument: FuncId,
    frame_enter: FuncId,
    frame_address: FuncId,
    continuation_start: FuncId,
    continuation_store: FuncId,
    continuation_load: FuncId,
    continuation_release: FuncId,
    frame_leave: FuncId,
}

impl Shim {
    pub(crate) fn function_ids(&self) -> Vec<FuncId> {
        vec![
            self.literal,
            self.check_native,
            self.integer_add,
            self.integer_subtract,
            self.integer_multiply,
            self.rational_add,
            self.rational_subtract,
            self.rational_multiply,
            self.rational_divide,
            self.rational_negate,
            self.decimal_add,
            self.decimal_subtract,
            self.decimal_multiply,
            self.decimal_divide,
            self.decimal_negate,
            self.negate,
            self.divide_quotient,
            self.divide_remainder,
            self.modulo,
            self.exact_divide,
            self.order_less,
            self.order_less_equal,
            self.order_greater,
            self.order_greater_equal,
            self.equality,
            self.not,
            self.and,
            self.or,
            self.implies,
            self.observe_decision,
            self.materialize,
            self.unbox,
            self.size,
            self.population_objects,
            self.named_all_instances,
            self.sequence_bound,
            self.sequence_start,
            self.sequence_has_next,
            self.sequence_advance,
            self.sequence_push,
            self.sequence_finish,
            self.build_start,
            self.build_value,
            self.union_is_member,
            self.union_payload,
            self.field,
            self.present,
            self.option_value,
            self.option_some,
            self.attribute,
            self.navigate,
            self.contains,
            self.tuple_project,
            self.build_record,
            self.build_tuple,
            self.build_union,
            self.build_collection,
            self.index,
            self.drop_first,
            self.remove_one,
            self.flatten,
            self.convert_collection,
            self.convert_decimal,
            self.convert_text,
            self.convert_scalar,
            self.reaches,
            self.coerce,
            self.iteration_start,
            self.iteration_next,
            self.iteration_accumulator,
            self.iteration_absorb,
            self.iteration_finish,
            self.frame_start,
            self.frame_argument,
            self.frame_enter,
            self.frame_address,
            self.continuation_start,
            self.continuation_store,
            self.continuation_load,
            self.continuation_release,
            self.frame_leave,
        ]
    }

    pub(crate) fn literal(&self) -> FuncId {
        self.literal
    }

    pub(crate) fn check_native(&self) -> FuncId {
        self.check_native
    }

    pub(crate) fn integer_add(&self) -> FuncId {
        self.integer_add
    }

    pub(crate) fn integer_subtract(&self) -> FuncId {
        self.integer_subtract
    }

    pub(crate) fn integer_multiply(&self) -> FuncId {
        self.integer_multiply
    }

    pub(crate) fn rational_add(&self) -> FuncId {
        self.rational_add
    }
    pub(crate) fn rational_subtract(&self) -> FuncId {
        self.rational_subtract
    }
    pub(crate) fn rational_multiply(&self) -> FuncId {
        self.rational_multiply
    }
    pub(crate) fn rational_divide(&self) -> FuncId {
        self.rational_divide
    }
    pub(crate) fn rational_negate(&self) -> FuncId {
        self.rational_negate
    }
    pub(crate) fn decimal_add(&self) -> FuncId {
        self.decimal_add
    }
    pub(crate) fn decimal_subtract(&self) -> FuncId {
        self.decimal_subtract
    }
    pub(crate) fn decimal_multiply(&self) -> FuncId {
        self.decimal_multiply
    }
    pub(crate) fn decimal_divide(&self) -> FuncId {
        self.decimal_divide
    }
    pub(crate) fn decimal_negate(&self) -> FuncId {
        self.decimal_negate
    }
    pub(crate) fn negate(&self) -> FuncId {
        self.negate
    }
    pub(crate) fn divide_quotient(&self) -> FuncId {
        self.divide_quotient
    }
    pub(crate) fn divide_remainder(&self) -> FuncId {
        self.divide_remainder
    }
    pub(crate) fn modulo(&self) -> FuncId {
        self.modulo
    }
    pub(crate) fn exact_divide(&self) -> FuncId {
        self.exact_divide
    }
    pub(crate) fn order_less(&self) -> FuncId {
        self.order_less
    }
    pub(crate) fn order_less_equal(&self) -> FuncId {
        self.order_less_equal
    }
    pub(crate) fn order_greater(&self) -> FuncId {
        self.order_greater
    }
    pub(crate) fn order_greater_equal(&self) -> FuncId {
        self.order_greater_equal
    }
    pub(crate) fn equality(&self) -> FuncId {
        self.equality
    }
    pub(crate) fn not(&self) -> FuncId {
        self.not
    }
    pub(crate) fn and(&self) -> FuncId {
        self.and
    }
    pub(crate) fn or(&self) -> FuncId {
        self.or
    }
    pub(crate) fn implies(&self) -> FuncId {
        self.implies
    }
    pub(crate) fn observe_decision(&self) -> FuncId {
        self.observe_decision
    }
    pub(crate) fn materialize(&self) -> FuncId {
        self.materialize
    }
    pub(crate) fn unbox(&self) -> FuncId {
        self.unbox
    }
    pub(crate) fn size(&self) -> FuncId {
        self.size
    }
    pub(crate) fn population_objects(&self) -> FuncId {
        self.population_objects
    }
    pub(crate) fn named_all_instances(&self) -> FuncId {
        self.named_all_instances
    }
    pub(crate) fn sequence_bound(&self) -> FuncId {
        self.sequence_bound
    }
    pub(crate) fn sequence_start(&self) -> FuncId {
        self.sequence_start
    }
    pub(crate) fn sequence_has_next(&self) -> FuncId {
        self.sequence_has_next
    }
    pub(crate) fn sequence_advance(&self) -> FuncId {
        self.sequence_advance
    }
    pub(crate) fn sequence_push(&self) -> FuncId {
        self.sequence_push
    }
    pub(crate) fn sequence_finish(&self) -> FuncId {
        self.sequence_finish
    }
    pub(crate) fn build_start(&self) -> FuncId {
        self.build_start
    }
    pub(crate) fn build_value(&self) -> FuncId {
        self.build_value
    }
    pub(crate) fn union_is_member(&self) -> FuncId {
        self.union_is_member
    }
    pub(crate) fn union_payload(&self) -> FuncId {
        self.union_payload
    }
    pub(crate) fn field(&self) -> FuncId {
        self.field
    }
    pub(crate) fn present(&self) -> FuncId {
        self.present
    }
    pub(crate) fn option_value(&self) -> FuncId {
        self.option_value
    }
    pub(crate) fn option_some(&self) -> FuncId {
        self.option_some
    }
    pub(crate) fn attribute(&self) -> FuncId {
        self.attribute
    }
    pub(crate) fn navigate(&self) -> FuncId {
        self.navigate
    }
    pub(crate) fn contains(&self) -> FuncId {
        self.contains
    }
    pub(crate) fn tuple_project(&self) -> FuncId {
        self.tuple_project
    }
    pub(crate) fn build_record(&self) -> FuncId {
        self.build_record
    }
    pub(crate) fn build_tuple(&self) -> FuncId {
        self.build_tuple
    }
    pub(crate) fn build_union(&self) -> FuncId {
        self.build_union
    }
    pub(crate) fn build_collection(&self) -> FuncId {
        self.build_collection
    }
    pub(crate) fn index(&self) -> FuncId {
        self.index
    }
    pub(crate) fn drop_first(&self) -> FuncId {
        self.drop_first
    }
    pub(crate) fn remove_one(&self) -> FuncId {
        self.remove_one
    }
    pub(crate) fn flatten(&self) -> FuncId {
        self.flatten
    }
    pub(crate) fn convert_collection(&self) -> FuncId {
        self.convert_collection
    }
    pub(crate) fn convert_decimal(&self) -> FuncId {
        self.convert_decimal
    }
    pub(crate) fn convert_text(&self) -> FuncId {
        self.convert_text
    }
    pub(crate) fn convert_scalar(&self) -> FuncId {
        self.convert_scalar
    }
    pub(crate) fn reaches(&self) -> FuncId {
        self.reaches
    }
    pub(crate) fn coerce(&self) -> FuncId {
        self.coerce
    }
    pub(crate) fn iteration_start(&self) -> FuncId {
        self.iteration_start
    }
    pub(crate) fn iteration_next(&self) -> FuncId {
        self.iteration_next
    }
    pub(crate) fn iteration_accumulator(&self) -> FuncId {
        self.iteration_accumulator
    }
    pub(crate) fn iteration_absorb(&self) -> FuncId {
        self.iteration_absorb
    }
    pub(crate) fn iteration_finish(&self) -> FuncId {
        self.iteration_finish
    }

    pub(crate) fn frame_start(&self) -> FuncId {
        self.frame_start
    }
    pub(crate) fn frame_argument(&self) -> FuncId {
        self.frame_argument
    }
    pub(crate) fn frame_enter(&self) -> FuncId {
        self.frame_enter
    }
    pub(crate) fn frame_address(&self) -> FuncId {
        self.frame_address
    }
    pub(crate) fn continuation_start(&self) -> FuncId {
        self.continuation_start
    }
    pub(crate) fn continuation_store(&self) -> FuncId {
        self.continuation_store
    }
    pub(crate) fn continuation_load(&self) -> FuncId {
        self.continuation_load
    }
    pub(crate) fn continuation_release(&self) -> FuncId {
        self.continuation_release
    }
    pub(crate) fn frame_leave(&self) -> FuncId {
        self.frame_leave
    }
}

/// A module of generated functions and the executable memory behind them.
pub(crate) struct Machine {
    module: Option<JITModule>,
    executable_allocation_request_bytes: Arc<AtomicU64>,
}

struct MeasuredSystemMemoryProvider {
    inner: SystemMemoryProvider,
    executable_allocation_request_bytes: Arc<AtomicU64>,
}

impl JITMemoryProvider for MeasuredSystemMemoryProvider {
    fn allocate(&mut self, size: usize, align: u64, kind: JITMemoryKind) -> io::Result<*mut u8> {
        let executable = matches!(kind, JITMemoryKind::Executable);
        let pointer = self.inner.allocate(size, align, kind)?;
        if executable {
            self.executable_allocation_request_bytes.fetch_add(
                u64::try_from(size).unwrap_or(u64::MAX),
                AtomicOrdering::Relaxed,
            );
        }
        Ok(pointer)
    }

    unsafe fn free_memory(&mut self) {
        // SAFETY: forwarded to the provider with the same module-lifetime
        // contract as JITModule::free_memory.
        unsafe { self.inner.free_memory() };
    }

    fn finalize(&mut self, branch_protection: BranchProtection) -> ModuleResult<()> {
        self.inner.finalize(branch_protection)
    }
}

/// Why a machine could not be initialized or finalized.
pub(crate) enum MachineError {
    /// The target/configuration is unavailable or inconsistent.
    Unavailable,
    /// The OS refused an executable allocation.
    ExecutableMemoryRefused,
}

impl Machine {
    /// A module with the kernel shim declared, built for the host. The
    /// generated code is position-dependent only through the shim's address,
    /// and Cranelift reads no ambient clock, so equal inputs give equal code.
    #[implements("FR-1056-AC-2")]
    pub(crate) fn new() -> Result<(Self, Shim), MachineError> {
        let mut flags = settings::builder();
        flags
            .set("opt_level", "speed")
            .map_err(|_| MachineError::Unavailable)?;
        flags
            .set("is_pic", "false")
            .map_err(|_| MachineError::Unavailable)?;
        flags
            .set("preserve_frame_pointers", "true")
            .map_err(|_| MachineError::Unavailable)?;
        let isa = cranelift_native::builder()
            .map_err(|_| MachineError::Unavailable)?
            .finish(settings::Flags::new(flags))
            .map_err(|_| MachineError::Unavailable)?;
        let mut builder = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        let executable_allocation_request_bytes = Arc::new(AtomicU64::new(0));
        builder.memory_provider(Box::new(MeasuredSystemMemoryProvider {
            inner: SystemMemoryProvider::new(),
            executable_allocation_request_bytes: Arc::clone(&executable_allocation_request_bytes),
        }));
        builder.symbol("fsl_jit_literal", literal_shim as *const u8);
        builder.symbol("fsl_jit_check_native", check_native_shim as *const u8);
        builder.symbol("fsl_jit_integer_add", integer_add_shim as *const u8);
        builder.symbol(
            "fsl_jit_integer_subtract",
            integer_subtract_shim as *const u8,
        );
        builder.symbol(
            "fsl_jit_integer_multiply",
            integer_multiply_shim as *const u8,
        );
        builder.symbol("fsl_jit_rational_add", rational_add_shim as *const u8);
        builder.symbol(
            "fsl_jit_rational_subtract",
            rational_subtract_shim as *const u8,
        );
        builder.symbol(
            "fsl_jit_rational_multiply",
            rational_multiply_shim as *const u8,
        );
        builder.symbol("fsl_jit_rational_divide", rational_divide_shim as *const u8);
        builder.symbol("fsl_jit_rational_negate", rational_negate_shim as *const u8);
        builder.symbol("fsl_jit_decimal_add", decimal_add_shim as *const u8);
        builder.symbol(
            "fsl_jit_decimal_subtract",
            decimal_subtract_shim as *const u8,
        );
        builder.symbol(
            "fsl_jit_decimal_multiply",
            decimal_multiply_shim as *const u8,
        );
        builder.symbol("fsl_jit_decimal_divide", decimal_divide_shim as *const u8);
        builder.symbol("fsl_jit_decimal_negate", decimal_negate_shim as *const u8);
        builder.symbol("fsl_jit_negate", negate_shim as *const u8);
        builder.symbol("fsl_jit_divide_quotient", divide_quotient_shim as *const u8);
        builder.symbol(
            "fsl_jit_divide_remainder",
            divide_remainder_shim as *const u8,
        );
        builder.symbol("fsl_jit_modulo", modulo_shim as *const u8);
        builder.symbol("fsl_jit_exact_divide", exact_divide_shim as *const u8);
        builder.symbol("fsl_jit_order_less", order_less_shim as *const u8);
        builder.symbol(
            "fsl_jit_order_less_equal",
            order_less_equal_shim as *const u8,
        );
        builder.symbol("fsl_jit_order_greater", order_greater_shim as *const u8);
        builder.symbol(
            "fsl_jit_order_greater_equal",
            order_greater_equal_shim as *const u8,
        );
        builder.symbol("fsl_jit_equality", equality_shim as *const u8);
        builder.symbol("fsl_jit_not", not_shim as *const u8);
        builder.symbol("fsl_jit_and", and_shim as *const u8);
        builder.symbol("fsl_jit_or", or_shim as *const u8);
        builder.symbol("fsl_jit_implies", implies_shim as *const u8);
        builder.symbol(
            "fsl_jit_observe_decision",
            observe_decision_shim as *const u8,
        );
        builder.symbol("fsl_jit_materialize", materialize_shim as *const u8);
        builder.symbol("fsl_jit_unbox", unbox_shim as *const u8);
        builder.symbol("fsl_jit_size", size_shim as *const u8);
        builder.symbol(
            "fsl_jit_population_objects",
            population_objects_shim as *const u8,
        );
        builder.symbol(
            "fsl_jit_named_all_instances",
            named_all_instances_shim as *const u8,
        );
        builder.symbol("fsl_jit_sequence_bound", sequence_bound_shim as *const u8);
        builder.symbol("fsl_jit_sequence_start", sequence_start_shim as *const u8);
        builder.symbol(
            "fsl_jit_sequence_has_next",
            sequence_has_next_shim as *const u8,
        );
        builder.symbol(
            "fsl_jit_sequence_advance",
            sequence_advance_shim as *const u8,
        );
        builder.symbol("fsl_jit_sequence_push", sequence_push_shim as *const u8);
        builder.symbol("fsl_jit_sequence_finish", sequence_finish_shim as *const u8);
        builder.symbol("fsl_jit_build_start", build_start_shim as *const u8);
        builder.symbol("fsl_jit_build_value", build_value_shim as *const u8);
        builder.symbol("fsl_jit_union_is_member", union_is_member_shim as *const u8);
        builder.symbol("fsl_jit_union_payload", union_payload_shim as *const u8);
        builder.symbol("fsl_jit_field", field_shim as *const u8);
        builder.symbol("fsl_jit_present", present_shim as *const u8);
        builder.symbol("fsl_jit_option_value", option_value_shim as *const u8);
        builder.symbol("fsl_jit_option_some", option_some_shim as *const u8);
        builder.symbol("fsl_jit_attribute", attribute_shim as *const u8);
        builder.symbol("fsl_jit_navigate", navigate_shim as *const u8);
        builder.symbol("fsl_jit_contains", contains_shim as *const u8);
        builder.symbol("fsl_jit_tuple_project", tuple_project_shim as *const u8);
        builder.symbol("fsl_jit_build_record", build_record_shim as *const u8);
        builder.symbol("fsl_jit_build_tuple", build_tuple_shim as *const u8);
        builder.symbol("fsl_jit_build_union", build_union_shim as *const u8);
        builder.symbol(
            "fsl_jit_build_collection",
            build_collection_shim as *const u8,
        );
        builder.symbol("fsl_jit_index", index_shim as *const u8);
        builder.symbol("fsl_jit_drop_first", drop_first_shim as *const u8);
        builder.symbol("fsl_jit_remove_one", remove_one_shim as *const u8);
        builder.symbol("fsl_jit_flatten", flatten_shim as *const u8);
        builder.symbol(
            "fsl_jit_convert_collection",
            convert_collection_shim as *const u8,
        );
        builder.symbol("fsl_jit_convert_decimal", convert_decimal_shim as *const u8);
        builder.symbol("fsl_jit_convert_text", convert_text_shim as *const u8);
        builder.symbol("fsl_jit_convert_scalar", convert_scalar_shim as *const u8);
        builder.symbol("fsl_jit_reaches", reaches_shim as *const u8);
        builder.symbol("fsl_jit_coerce", coerce_shim as *const u8);
        builder.symbol("fsl_jit_iteration_start", iteration_start_shim as *const u8);
        builder.symbol("fsl_jit_iteration_next", iteration_next_shim as *const u8);
        builder.symbol(
            "fsl_jit_iteration_accumulator",
            iteration_accumulator_shim as *const u8,
        );
        builder.symbol(
            "fsl_jit_iteration_absorb",
            iteration_absorb_shim as *const u8,
        );
        builder.symbol(
            "fsl_jit_iteration_finish",
            iteration_finish_shim as *const u8,
        );
        builder.symbol("fsl_jit_frame_start", frame_start_shim as *const u8);
        builder.symbol("fsl_jit_frame_argument", frame_argument_shim as *const u8);
        builder.symbol("fsl_jit_frame_enter", frame_enter_shim as *const u8);
        builder.symbol("fsl_jit_frame_address", frame_address_shim as *const u8);
        builder.symbol(
            "fsl_jit_continuation_start",
            continuation_start_shim as *const u8,
        );
        builder.symbol(
            "fsl_jit_continuation_store",
            continuation_store_shim as *const u8,
        );
        builder.symbol(
            "fsl_jit_continuation_load",
            continuation_load_shim as *const u8,
        );
        builder.symbol(
            "fsl_jit_continuation_release",
            continuation_release_shim as *const u8,
        );
        builder.symbol("fsl_jit_frame_leave", frame_leave_shim as *const u8);
        let mut module = JITModule::new(builder);
        let pointer = module.target_config().pointer_type();
        let mut literal_signature = module.make_signature();
        for ty in [pointer, pointer, types::I64, types::I64] {
            literal_signature.params.push(AbiParam::new(ty));
        }
        literal_signature.returns.push(AbiParam::new(types::I64));
        let literal = module
            .declare_function("fsl_jit_literal", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let check_native = module
            .declare_function("fsl_jit_check_native", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let integer_add = module
            .declare_function("fsl_jit_integer_add", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let integer_subtract = module
            .declare_function(
                "fsl_jit_integer_subtract",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let integer_multiply = module
            .declare_function(
                "fsl_jit_integer_multiply",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let rational_add = module
            .declare_function("fsl_jit_rational_add", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let rational_subtract = module
            .declare_function(
                "fsl_jit_rational_subtract",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let rational_multiply = module
            .declare_function(
                "fsl_jit_rational_multiply",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let rational_divide = module
            .declare_function(
                "fsl_jit_rational_divide",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let rational_negate = module
            .declare_function(
                "fsl_jit_rational_negate",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let decimal_add = module
            .declare_function("fsl_jit_decimal_add", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let decimal_subtract = module
            .declare_function(
                "fsl_jit_decimal_subtract",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let decimal_multiply = module
            .declare_function(
                "fsl_jit_decimal_multiply",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let decimal_divide = module
            .declare_function(
                "fsl_jit_decimal_divide",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let decimal_negate = module
            .declare_function(
                "fsl_jit_decimal_negate",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let negate = module
            .declare_function("fsl_jit_negate", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let divide_quotient = module
            .declare_function(
                "fsl_jit_divide_quotient",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let divide_remainder = module
            .declare_function(
                "fsl_jit_divide_remainder",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let modulo = module
            .declare_function("fsl_jit_modulo", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let exact_divide = module
            .declare_function("fsl_jit_exact_divide", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let order_less = module
            .declare_function("fsl_jit_order_less", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let order_less_equal = module
            .declare_function(
                "fsl_jit_order_less_equal",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let order_greater = module
            .declare_function("fsl_jit_order_greater", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let order_greater_equal = module
            .declare_function(
                "fsl_jit_order_greater_equal",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let equality = module
            .declare_function("fsl_jit_equality", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let not = module
            .declare_function("fsl_jit_not", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let and = module
            .declare_function("fsl_jit_and", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let or = module
            .declare_function("fsl_jit_or", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let implies = module
            .declare_function("fsl_jit_implies", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let observe_decision = module
            .declare_function(
                "fsl_jit_observe_decision",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let materialize = module
            .declare_function("fsl_jit_materialize", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let unbox = module
            .declare_function("fsl_jit_unbox", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let size = module
            .declare_function("fsl_jit_size", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let population_objects = module
            .declare_function(
                "fsl_jit_population_objects",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let named_all_instances = module
            .declare_function(
                "fsl_jit_named_all_instances",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let sequence_bound = module
            .declare_function(
                "fsl_jit_sequence_bound",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let sequence_start = module
            .declare_function(
                "fsl_jit_sequence_start",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let sequence_has_next = module
            .declare_function(
                "fsl_jit_sequence_has_next",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let sequence_advance = module
            .declare_function(
                "fsl_jit_sequence_advance",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let sequence_push = module
            .declare_function("fsl_jit_sequence_push", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let sequence_finish = module
            .declare_function(
                "fsl_jit_sequence_finish",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let build_start = module
            .declare_function("fsl_jit_build_start", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let build_value = module
            .declare_function("fsl_jit_build_value", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let union_is_member = module
            .declare_function(
                "fsl_jit_union_is_member",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let union_payload = module
            .declare_function("fsl_jit_union_payload", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let field = module
            .declare_function("fsl_jit_field", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let present = module
            .declare_function("fsl_jit_present", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let option_value = module
            .declare_function("fsl_jit_option_value", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let option_some = module
            .declare_function("fsl_jit_option_some", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let attribute = module
            .declare_function("fsl_jit_attribute", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let navigate = module
            .declare_function("fsl_jit_navigate", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let contains = module
            .declare_function("fsl_jit_contains", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let tuple_project = module
            .declare_function("fsl_jit_tuple_project", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let build_record = module
            .declare_function("fsl_jit_build_record", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let build_tuple = module
            .declare_function("fsl_jit_build_tuple", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let build_union = module
            .declare_function("fsl_jit_build_union", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let build_collection = module
            .declare_function(
                "fsl_jit_build_collection",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let index = module
            .declare_function("fsl_jit_index", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let drop_first = module
            .declare_function("fsl_jit_drop_first", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let remove_one = module
            .declare_function("fsl_jit_remove_one", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let flatten = module
            .declare_function("fsl_jit_flatten", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let convert_collection = module
            .declare_function(
                "fsl_jit_convert_collection",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let convert_decimal = module
            .declare_function(
                "fsl_jit_convert_decimal",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let convert_text = module
            .declare_function("fsl_jit_convert_text", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let convert_scalar = module
            .declare_function(
                "fsl_jit_convert_scalar",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let reaches = module
            .declare_function("fsl_jit_reaches", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let coerce = module
            .declare_function("fsl_jit_coerce", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let iteration_start = module
            .declare_function(
                "fsl_jit_iteration_start",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let iteration_next = module
            .declare_function(
                "fsl_jit_iteration_next",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let iteration_accumulator = module
            .declare_function(
                "fsl_jit_iteration_accumulator",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let iteration_absorb = module
            .declare_function(
                "fsl_jit_iteration_absorb",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let iteration_finish = module
            .declare_function(
                "fsl_jit_iteration_finish",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let frame_start = module
            .declare_function("fsl_jit_frame_start", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let frame_argument = module
            .declare_function(
                "fsl_jit_frame_argument",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let frame_enter = module
            .declare_function("fsl_jit_frame_enter", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let frame_address = module
            .declare_function("fsl_jit_frame_address", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        let continuation_start = module
            .declare_function(
                "fsl_jit_continuation_start",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let continuation_store = module
            .declare_function(
                "fsl_jit_continuation_store",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let continuation_load = module
            .declare_function(
                "fsl_jit_continuation_load",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let continuation_release = module
            .declare_function(
                "fsl_jit_continuation_release",
                Linkage::Import,
                &literal_signature,
            )
            .map_err(|_| MachineError::Unavailable)?;
        let frame_leave = module
            .declare_function("fsl_jit_frame_leave", Linkage::Import, &literal_signature)
            .map_err(|_| MachineError::Unavailable)?;
        Ok((
            Self {
                module: Some(module),
                executable_allocation_request_bytes,
            },
            Shim {
                literal,
                check_native,
                integer_add,
                integer_subtract,
                integer_multiply,
                rational_add,
                rational_subtract,
                rational_multiply,
                rational_divide,
                rational_negate,
                decimal_add,
                decimal_subtract,
                decimal_multiply,
                decimal_divide,
                decimal_negate,
                negate,
                divide_quotient,
                divide_remainder,
                modulo,
                exact_divide,
                order_less,
                order_less_equal,
                order_greater,
                order_greater_equal,
                equality,
                not,
                and,
                or,
                implies,
                observe_decision,
                materialize,
                unbox,
                size,
                population_objects,
                named_all_instances,
                sequence_bound,
                sequence_start,
                sequence_has_next,
                sequence_advance,
                sequence_push,
                sequence_finish,
                build_start,
                build_value,
                union_is_member,
                union_payload,
                field,
                present,
                option_value,
                option_some,
                attribute,
                navigate,
                contains,
                tuple_project,
                build_record,
                build_tuple,
                build_union,
                build_collection,
                index,
                drop_first,
                remove_one,
                flatten,
                convert_collection,
                convert_decimal,
                convert_text,
                convert_scalar,
                reaches,
                coerce,
                iteration_start,
                iteration_next,
                iteration_accumulator,
                iteration_absorb,
                iteration_finish,
                frame_start,
                frame_argument,
                frame_enter,
                frame_address,
                continuation_start,
                continuation_store,
                continuation_load,
                continuation_release,
                frame_leave,
            },
        ))
    }

    /// The module generated functions are defined in.
    pub(crate) fn module(&mut self) -> &mut JITModule {
        self.module
            .as_mut()
            .unwrap_or_else(|| unreachable!("a module is present until drop"))
    }

    /// Bytes requested from the system provider for executable segments.
    pub(crate) fn executable_allocation_request_bytes(&self) -> u64 {
        self.executable_allocation_request_bytes
            .load(AtomicOrdering::Relaxed)
    }

    /// Make every defined function callable.
    pub(crate) fn finalize(&mut self) -> Result<(), MachineError> {
        self.module()
            .finalize_definitions()
            .map_err(|error| match error {
                cranelift_module::ModuleError::Allocation { .. } => {
                    MachineError::ExecutableMemoryRefused
                }
                _ => MachineError::Unavailable,
            })
    }

    /// The callable entry of the finalized function `id`, taking `arity`
    /// arguments of 64 bits, with the signature the translator recorded for it.
    #[implements("FR-1054-AC-2", "FR-568-AC-3")]
    pub(crate) fn entry(&mut self, id: FuncId, arity: usize, signature: Signature) -> Entry {
        let function = if signature == ENTRY_SIGNATURE {
            let address = self.module().get_finalized_function(id);
            // SAFETY: this is a finalized entry address from this module.
            // The recorded Cranelift signature matches EntryFunction. The
            // prepared value retains the module for every call through it.
            Some(unsafe { std::mem::transmute::<*const u8, EntryFunction>(address) })
        } else {
            None
        };
        Entry {
            function,
            arity,
            signature,
        }
    }
}

impl Drop for Machine {
    fn drop(&mut self) {
        if let Some(module) = self.module.take() {
            // SAFETY: no entry of this module is called after the machine is
            // dropped: `Entry` is stored beside the machine in one prepared
            // value, and the machine is its last field.
            unsafe { module.free_memory() };
        }
    }
}

/// The signature of an entry as recorded at generation, read from the
/// Cranelift signature the translator declared: the parameter count, whether
/// the first parameter is a pointer, and whether the result is a `u32`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Signature {
    parameters: u8,
    first_is_pointer: bool,
    returns_u32: bool,
}

/// The one entry signature, `extern "C" fn(*const EntryFrame) -> u32`.
pub(crate) const ENTRY_SIGNATURE: Signature = Signature {
    parameters: 1,
    first_is_pointer: true,
    returns_u32: true,
};

impl Signature {
    /// What `signature` declares, `pointer` being the host pointer type.
    pub(crate) fn of(signature: &cranelift_codegen::ir::Signature, pointer: types::Type) -> Self {
        Self {
            parameters: u8::try_from(signature.params.len()).unwrap_or(u8::MAX),
            first_is_pointer: signature
                .params
                .first()
                .is_some_and(|parameter| parameter.value_type == pointer),
            returns_u32: matches!(signature.returns.as_slice(), [r] if r.value_type == types::I32),
        }
    }

    /// A signature with `parameters` parameters returning a `u32` or not.
    #[cfg(feature = "test-support")]
    pub(crate) const fn for_test(parameters: u8, returns_u32: bool) -> Self {
        Self {
            parameters,
            first_is_pointer: true,
            returns_u32,
        }
    }

    /// The pair a test reads: parameter count and `u32` result.
    #[cfg(feature = "test-support")]
    pub(crate) const fn shape(self) -> (u8, bool) {
        (self.parameters, self.returns_u32)
    }
}

/// How an entry stopped, in the closed status type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Status {
    /// The body ran to its result.
    Completed,
    /// A kernel call recorded a stop in the frame.
    Stopped,
}

/// Why `PreparedJit` refused to enter or accept an entry.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum EntryRefusal {
    /// The recorded signature is not the entry signature; nothing was called.
    Signature,
    /// The function returned a status outside the closed status type.
    Status,
    /// Fewer arguments than the function reads.
    Arity,
}

type EntryFunction = extern "C" fn(*const c_void) -> u32;

/// A finalized generated function `(frame) -> status`.
#[derive(Clone, Copy)]
pub(crate) struct Entry {
    function: Option<EntryFunction>,
    arity: usize,
    signature: Signature,
}

#[cfg(feature = "test-support")]
extern "C" fn out_of_range_status(_frame: *const c_void) -> u32 {
    u32::MAX
}

impl Entry {
    /// The same entry with `signature` recorded in place of the real one
    /// (a test hook for FR-568-AC-3).
    #[cfg(feature = "test-support")]
    pub(crate) fn with_recorded_signature(self, signature: Signature) -> Self {
        Self { signature, ..self }
    }

    /// An entry that returns a status outside the closed status type
    /// (a test hook for FR-568-AC-3).
    #[cfg(feature = "test-support")]
    pub(crate) fn returning_out_of_range_status(self) -> Self {
        Self {
            function: Some(out_of_range_status),
            ..self
        }
    }

    /// The signature recorded at generation.
    #[cfg(feature = "test-support")]
    pub(crate) const fn recorded(self) -> Signature {
        self.signature
    }

    /// Call the function over `frame` with `arguments`, one 64-bit slot per
    /// parameter.
    #[implements("FR-1056-AC-3")]
    #[implements("FR-568-AC-3")]
    pub(crate) fn call(
        self,
        frame: &mut EntryFrame<'_, '_>,
        arguments: &[i64],
    ) -> Result<Status, EntryRefusal> {
        if self.signature != ENTRY_SIGNATURE {
            return Err(EntryRefusal::Signature);
        }
        let function = self.function.ok_or(EntryRefusal::Signature)?;
        if arguments.len() < self.arity {
            return Err(EntryRefusal::Arity);
        }
        frame.arguments = arguments.as_ptr();
        // The generated function reads at most `arity` slots. The frame
        // is borrowed exclusively for this call, and the prepared value
        // keeps its code mapped for the duration of that borrow.
        let status = function(std::ptr::from_mut(frame).cast_const().cast());
        frame.finish_entry(status)
    }
}

/// One finalized packed-kernel module. Raw function-address casts and calls
/// for the native model provider live here, preserving ADR-035's boundary.
pub(crate) struct PackedModule {
    module: Mutex<PackedCode>,
    functions: Vec<FuncId>,
    state_bytes: usize,
    local_slots: Vec<usize>,
    result_slots: Option<Vec<usize>>,
}

/// Owns executable memory separately from the published entry table. A
/// preparation that stops midway releases the earlier code it generated.
pub(crate) struct PackedCode(Option<JITModule>);

impl PackedCode {
    pub(crate) fn new(module: JITModule) -> Self {
        Self(Some(module))
    }
}

impl std::ops::Deref for PackedCode {
    type Target = JITModule;

    fn deref(&self) -> &Self::Target {
        self.0.as_ref().expect("the module is present until drop")
    }
}

impl std::ops::DerefMut for PackedCode {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.0.as_mut().expect("the module is present until drop")
    }
}

impl Drop for PackedCode {
    fn drop(&mut self) {
        if let Some(module) = self.0.take() {
            // SAFETY: preparation has no published entries. Published entries
            // are called through a borrow of PackedModule, which prevents drop.
            unsafe { module.free_memory() };
        }
    }
}

impl PackedModule {
    /// Keep finalized executable memory and its function IDs together.
    pub(crate) fn new(
        module: PackedCode,
        functions: Vec<FuncId>,
        state_bytes: usize,
        local_slots: Vec<usize>,
        result_slots: Option<Vec<usize>>,
    ) -> Self {
        Self {
            module: Mutex::new(module),
            functions,
            state_bytes,
            local_slots,
            result_slots,
        }
    }

    pub(crate) fn contains(&self, index: usize) -> bool {
        index < self.functions.len()
    }

    fn address(&self, index: usize) -> Option<*const u8> {
        let function = *self.functions.get(index)?;
        let guard = self.module.lock().ok()?;
        Some(guard.get_finalized_function(function))
    }

    /// Call a finalized packed clause entry while its code remains alive.
    pub(crate) fn call_clause(
        &self,
        index: usize,
        pre: &[u8],
        post: &[u8],
        locals: &[u128],
        receiver: u64,
        output: &mut [u128],
    ) -> Option<()> {
        if pre.len() < self.state_bytes
            || post.len() < self.state_bytes
            || locals.len() < *self.local_slots.get(index)?
            || output.len() < *self.result_slots.as_ref()?.get(index)?
        {
            return None;
        }
        let address = self.address(index)?;
        // SAFETY: the entry is declared with the packed-clause ABI. The
        // finalized module is immutable and borrowed through the entire call.
        let entry = unsafe {
            std::mem::transmute::<
                *const u8,
                unsafe extern "C" fn(*const u8, *const u8, *const u128, u64, *mut u128),
            >(address)
        };
        // SAFETY: the slices and result storage satisfy the ABI for the duration of the call.
        unsafe {
            entry(
                pre.as_ptr(),
                post.as_ptr(),
                locals.as_ptr(),
                receiver,
                output.as_mut_ptr(),
            )
        };
        Some(())
    }

    /// Call a finalized packed frame entry while its code remains alive.
    pub(crate) fn call_frame(
        &self,
        index: usize,
        pre: &[u8],
        post: &mut [u8],
        locals: &[u128],
        receiver: u64,
    ) -> Option<u64> {
        if self.result_slots.is_some() {
            return None;
        }
        if pre.len() < self.state_bytes
            || post.len() < self.state_bytes
            || locals.len() < *self.local_slots.get(index)?
        {
            return None;
        }
        let address = self.address(index)?;
        // SAFETY: the entry is declared with the packed-frame ABI. The
        // finalized module is immutable and borrowed through the entire call.
        let entry = unsafe {
            std::mem::transmute::<
                *const u8,
                unsafe extern "C" fn(*const u8, *mut u8, *const u128, u64) -> u64,
            >(address)
        };
        // SAFETY: these slices satisfy the declared ABI and live for the call.
        Some(unsafe { entry(pre.as_ptr(), post.as_mut_ptr(), locals.as_ptr(), receiver) })
    }
}

#[cfg(test)]
mod exit_tests {
    use super::*;
    use filament_eval::{CallFailure, FamilyOutcome, FamilyResult, StorageLimits};
    use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};
    use filament_semantic_value::catalog::InternalFault;
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use filament_semantic_value::location::ExpressionOwner;
    use filament_semantic_value::value_path::{
        InvocationBinding, InvocationIdentity, ObservationIdentity, RuntimeValuePath,
        ValuePathStep, ValuePathSubject,
    };
    use fsl_eval::context::StorageSettings;
    use fsl_eval::value::S6aRewardEvaluator;
    use fsl_semantics::check::PackageDeclarations;
    use ix_trace_rs::trace;

    fn package() -> fsl_package::CheckedPackage {
        let context = fsl_cst::ParserContext::new();
        let parsed = fsl_cst::parse(
            &context,
            fsl_foundation::SourceIdentity::new("fixture", "exit"),
            "exit.native",
            b"language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction f using v(): Boolean pure { true }",
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("exit fixture parses");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).expect("exit fixture forms");
        let declarations = PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "fixture".to_owned(),
            unit,
            Vec::new(),
            Vec::new(),
            &bounds(),
            &StorageBudget::new(StorageClass::Workspace, 1 << 28),
        )
        .expect("exit fixture assembles");
        fsl_package::CheckedPackage::link(
            declarations
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &S6aRewardEvaluator,
                )
                .expect("exit fixture checks"),
        )
    }

    fn bounds() -> Bounds {
        Bounds::new(
            ValueLimits {
                integer_bits: 1024,
                decimal_digits: 1024,
                scale_expansion: 1024,
                text_input_bytes: 1024,
                text_scalars: 1024,
                normalized_scalars: 1024,
                unit_edges: 1024,
                value_occurrences: 1024,
            },
            Cancel::new(),
        )
    }

    // Seeded private handoff coverage, not an end-to-end unavailable source evaluation.
    #[trace("FR-1056-AC-3")]
    #[test]
    fn pending_family_incomplete_keeps_actual_unwind_and_exit_precedence() {
        let package = package();
        let graph = package.checker_record();
        let callee = graph
            .function_identity_at(0)
            .expect("the fixture declares one function");
        for broken_unwind in [true, false] {
            let bounds = bounds();
            let mut exec = EvalContext::route_root(
                &bounds,
                StorageLimits {
                    pending_bytes: 1 << 28,
                    builder_bytes: 1 << 28,
                },
                StorageSettings {
                    builder: "storage.builder_bytes",
                    pending: "storage.session_bytes",
                },
            );
            let mut frame = EntryFrame::new(&mut exec, graph, None, 0, 16);
            let location = ExpressionLocation::at(ExpressionOwner::Expression, &[2, 1]);
            let index = match frame.state.run_frame_start(&callee) {
                Ok(index) => index,
                Err(_) => panic!("real frame start succeeds"),
            };
            assert!(frame.state.enter_frame(index).is_ok());
            assert_eq!(
                frame.stop_record(None).frames.len(),
                1,
                "the open activation is on the execution's frame stack"
            );

            let observation = ObservationIdentity {
                authority: "fixture".to_owned(),
                identity: "selected-observation".to_owned(),
            };
            let path = RuntimeValuePath {
                observation: observation.clone(),
                subject: ValuePathSubject::Invocation {
                    invocation: InvocationIdentity::Observation(observation.clone()),
                    binding: InvocationBinding::Parameter("values".to_owned()),
                },
                steps: vec![ValuePathStep::Field("items".to_owned())],
            };
            let cause = UnavailableObservation::new(3)
                .attach_value_path(path, 7, &bounds, exec_storage(&frame))
                .unwrap_or_else(|_| panic!("fixture path is funded"));
            let cause = Box::new(cause);
            let original_pointer = cause.as_ref() as *const UnavailableObservation;
            let record = frame.stop_record(None);
            frame.halt = Some(Halt::FamilyIncomplete(cause, location.clone(), record));
            frame.failed = 1;
            if broken_unwind {
                // Keep the real live frame, breaking only the count it must release.
                frame.state.forget_live_occurrences_for_test();
            }
            let status = frame.finish_entry(1);
            if broken_unwind {
                assert_eq!(status, Err(EntryRefusal::Status));
                assert!(matches!(
                    frame.halt.as_ref(),
                    Some(Halt::Fault("executor-live-occurrences-do-not-underflow"))
                ));
            } else {
                assert_eq!(status, Ok(Status::Stopped));
            }
            let losses = frame.take_losses();
            let peak = frame.peak_live_occurrences();
            let halt = frame.into_halt();
            let result = crate::prepared::finish_evaluation(
                Ok(None),
                losses,
                peak,
                (status, halt),
                &location,
            );
            match (broken_unwind, result) {
                (true, Err(CallFailure::Fault(fault))) => assert_eq!(
                    fault,
                    InternalFault::new("FR-568", "jit-entry-status-out-of-range"),
                    "actual unwind fault wins over the pending family incomplete",
                ),
                (false, Ok(evaluation)) => {
                    assert_eq!(evaluation.location, Some(location));
                    assert_eq!(evaluation.peak_live_occurrences, 1);
                    assert!(evaluation.losses.is_empty());
                    let record = evaluation
                        .stop
                        .as_ref()
                        .expect("a stopped evaluation has a record");
                    assert_eq!(
                        record.frames.len(),
                        1,
                        "the record keeps the frame open when the stop arose"
                    );
                    let FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(cause)) =
                        evaluation.outcome
                    else {
                        panic!("ordinary handoff retains the typed family incomplete");
                    };
                    assert!(
                        std::ptr::addr_eq(cause.as_ref(), original_pointer),
                        "the same box reaches the result"
                    );
                    assert_eq!(cause.occurrence_index(), Some(3));
                    let path = cause.value_path().expect("original source path retained");
                    assert_eq!(path.observation, observation);
                    assert!(matches!(&path.subject, ValuePathSubject::Invocation {
                        invocation: InvocationIdentity::Observation(found),
                        binding: InvocationBinding::Parameter(name),
                    } if found == &observation && name == "values"));
                    assert!(
                        matches!(&path.steps[..], [ValuePathStep::Field(name), ValuePathStep::Index(7)] if name == "items")
                    );
                }
                _ => {
                    panic!("exit precedence differs for seeded case ({broken_unwind})")
                }
            }
        }
    }

    fn exec_storage<'f>(frame: &'f EntryFrame<'_, '_>) -> &'f filament_exact::StorageBudget {
        frame.state.exec().builder()
    }
}
