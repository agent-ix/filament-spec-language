// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared resource admission for independent certificate and replay work.
//!
//! The scope borrows the route's execution context and request checker storage
//! owner. It owns no quota, task plan,
//! source model, trace or producer judgement. Retained bytes are reserved
//! against the storage owner before they grow and are released when the scope
//! drops. A cancel, deadline or storage stop is reported as stopped and
//! establishes nothing about the certificate being checked.

pub(crate) use fsl_replay_base::proof_result::certificate_refusals::CheckerResourceRefusal;
use ix_trace_rs::implements;

use crate::certificate::exact_ops::{LentRoute, Route as _, Settle as _};
use filament_canonical::{Encode, Error, Limits, Sink, Writer};
use filament_exact::{
    LimitKind, Needed, OrderedOperands, OrderingOperator, Outcome, PhysicalStop, Rational,
    RationalArithmetic, Stop, StorageLease,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::ModelKeyError;
use fsl_foundation::exec::StorageOwner;
use fsl_foundation::stop_record::NotAStop;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::fmt::{self, Write};

use filament_exact::Integer;

#[path = "resources/storage.rs"]
mod storage;
pub use storage::checker_storage;

/// The route's execution context borrowed for one independent checking stage.
pub struct CheckerResources<'a, 'b> {
    /// The route's value bounds and cancellation handle, lent for the stage's
    /// model evaluations.
    pub exec: &'a mut EvalContext<'b>,
    /// The caller's identity byte ceiling, unchanged during checking.
    pub identity: IdentityLimits,
    /// The request's independently bounded checker storage owner.
    pub storage: StorageOwner,
}

pub(crate) struct Scope<'e, 'b> {
    exec: LentRoute<'e, 'b>,
    identity: IdentityLimits,
    storage: StorageOwner,
    retained: RefCell<Option<StorageLease>>,
    denied: RefCell<Option<CheckerResourceRefusal>>,
}

impl<'e, 'b> Scope<'e, 'b> {
    pub(crate) fn denied(&self) -> CheckerResourceRefusal {
        self.denied
            .borrow()
            .clone()
            .unwrap_or_else(|| Self::fault("denied-reservation-has-a-cause"))
    }

    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    pub(crate) fn borrow(
        resources: &'e mut CheckerResources<'_, 'b>,
    ) -> Result<Self, CheckerResourceRefusal> {
        Self::new(
            &mut *resources.exec,
            resources.identity,
            resources.storage.clone(),
        )
    }

    /// Open a scope over a route's context.
    pub(crate) fn new(
        exec: &'e mut EvalContext<'b>,
        identity: IdentityLimits,
        storage: StorageOwner,
    ) -> Result<Self, CheckerResourceRefusal> {
        let scope = Self {
            exec: LentRoute::new(exec),
            identity,
            storage,
            retained: RefCell::new(None),
            denied: RefCell::new(None),
        };
        scope.poll()?;
        Ok(scope)
    }

    pub(crate) fn fault(name: &'static str) -> CheckerResourceRefusal {
        CheckerResourceRefusal::Fault(InternalFault::new("checker-resources", name))
    }

    pub(crate) fn stop(&self, error: CheckerResourceRefusal) -> CheckerResourceRefusal {
        let mut first = self.denied.borrow_mut();
        first.get_or_insert(error).clone()
    }

    /// The first stop of a kernel operation, recorded with the route's
    /// position. A cancel or deadline keeps its own cause.
    pub(crate) fn kernel_stop(&self, stop: Stop) -> CheckerResourceRefusal {
        let refusal = match self.exec.record(stop) {
            Ok(record) => CheckerResourceRefusal::Stopped(record),
            Err(NotAStop(Stop::Physical(PhysicalStop::Allocation { .. }))) => {
                CheckerResourceRefusal::Allocation
            }
            Err(NotAStop(Stop::Physical(PhysicalStop::Capacity { .. }))) => {
                CheckerResourceRefusal::SizeOverflow
            }
            Err(NotAStop(_)) => Self::fault("exact-checker-arithmetic-has-a-value"),
        };
        self.stop(refusal)
    }

    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    pub(crate) fn poll(&self) -> Result<(), CheckerResourceRefusal> {
        if let Err(record) = self.exec.poll_route() {
            return Err(self.stop(CheckerResourceRefusal::Stopped(record)));
        }
        if let Some(error) = self.denied.borrow().as_ref() {
            return Err(error.clone());
        }
        Ok(())
    }

    /// Reserve `bytes` of retained checker data against the storage owner
    /// before it grows. The reservation lives as long as this scope.
    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    pub(crate) fn retain(&self, bytes: usize) -> Result<(), CheckerResourceRefusal> {
        self.poll()?;
        let bytes = u64::try_from(bytes).map_err(|_| CheckerResourceRefusal::SizeOverflow)?;
        let lease = self.storage.budget().reserve(bytes).map_err(|stop| {
            let refusal = match self.exec.storage_stop(stop, self.storage.setting()) {
                Ok(record) => CheckerResourceRefusal::Stopped(record),
                Err(NotAStop(Stop::Physical(PhysicalStop::Allocation { .. }))) => {
                    CheckerResourceRefusal::Allocation
                }
                Err(NotAStop(Stop::Physical(PhysicalStop::Capacity { .. }))) => {
                    CheckerResourceRefusal::SizeOverflow
                }
                Err(NotAStop(_)) => Self::fault("checker-storage-reservation-has-a-value"),
            };
            self.stop(refusal)
        })?;
        self.keep(lease);
        #[cfg(feature = "test-support")]
        crate::measurement_support::record_retained_bytes(bytes);
        Ok(())
    }

    fn keep(&self, lease: StorageLease) {
        let mut held = self.retained.borrow_mut();
        match held.as_mut() {
            None => *held = Some(lease),
            // Every lease of this scope comes from the one checker owner, so
            // the merge cannot be refused.
            Some(held) => drop(held.merge(lease)),
        }
    }

    /// Refuse a value dimension that exceeds its limit.
    pub(crate) fn admit_size(
        &self,
        kind: LimitKind,
        needed: u64,
    ) -> Result<(), CheckerResourceRefusal> {
        let limits = self.exec.bounds().limits();
        let bound = match kind {
            LimitKind::IntegerBits => limits.integer_bits,
            LimitKind::DecimalDigits => limits.decimal_digits,
            LimitKind::ScaleExpansion => limits.scale_expansion,
            LimitKind::TextInputBytes => limits.text_input_bytes,
            LimitKind::TextScalars => limits.text_scalars,
            LimitKind::NormalizedScalars => limits.normalized_scalars,
            LimitKind::UnitEdges => limits.unit_edges,
            LimitKind::ValueOccurrences => limits.value_occurrences,
            LimitKind::LiveOccurrences => return Err(Self::fault("live-occurrences-not-a-value")),
        };
        if needed > bound {
            return Err(self.kernel_stop(Stop::ValueLimit {
                limit: kind,
                bound,
                needed: Needed::Exact(needed),
            }));
        }
        Ok(())
    }

    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    pub(crate) fn completed<T>(&self, result: Outcome<T>) -> Result<T, CheckerResourceRefusal> {
        self.poll()?;
        match result {
            Outcome::Completed(value) => Ok(value),
            Outcome::Stopped(stop) => Err(self.kernel_stop(stop)),
        }
    }

    pub(crate) fn append(
        &self,
        target: &mut String,
        text: &str,
    ) -> Result<(), CheckerResourceRefusal> {
        self.retain(text.len())?;
        target
            .try_reserve(text.len())
            .map_err(|_| CheckerResourceRefusal::Allocation)?;
        target.push_str(text);
        Ok(())
    }

    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    pub(crate) fn integer_text(&self, value: &Integer) -> Result<String, CheckerResourceRefusal> {
        self.admit_size(LimitKind::IntegerBits, value.magnitude_bits())?;
        let text = value
            .to_decimal_text(self.exec.bounds(), self.exec.storage())
            .map_err(|stop| self.kernel_stop(stop))?;
        self.poll()?;
        let identity_bound = usize::try_from(self.identity.input_bytes).unwrap_or(usize::MAX);
        if text.len() > identity_bound {
            return Err(CheckerResourceRefusal::Identity(ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Limit(
                    fsl_foundation::diagnostic::LimitExceeded::new(
                        fsl_foundation::Setting::IdentityInputBytes,
                        self.identity.input_bytes,
                        text.len() as u128,
                    ),
                ),
            )));
        }
        Ok(text.as_str().to_owned())
    }

    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    pub(crate) fn arithmetic(
        &self,
        operation: RationalArithmetic<'_>,
    ) -> Result<Rational, CheckerResourceRefusal> {
        self.poll()?;
        let result = filament_exact::evaluate_rational_arithmetic(
            operation,
            None,
            self.exec.bounds(),
            self.exec.storage(),
        );
        self.completed(result)
    }

    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    pub(crate) fn compare(
        &self,
        left: &Rational,
        right: &Rational,
    ) -> Result<Ordering, CheckerResourceRefusal> {
        for (operator, result) in [
            (OrderingOperator::Less, Ordering::Less),
            (OrderingOperator::Greater, Ordering::Greater),
        ] {
            self.poll()?;
            let outcome = filament_exact::order_numbers(
                operator,
                OrderedOperands::Rationals(left, right),
                self.exec.bounds(),
                self.exec.storage(),
            );
            if self.completed(outcome)? {
                return Ok(result);
            }
        }
        Ok(Ordering::Equal)
    }

    pub(crate) fn rational(&self, value: &Rational) -> Result<String, CheckerResourceRefusal> {
        let numerator = self.integer_text(value.numerator())?;
        let denominator = self.integer_text(value.denominator())?;
        let mut output = String::new();
        self.append(&mut output, &numerator)?;
        self.append(&mut output, "/")?;
        self.append(&mut output, &denominator)?;
        Ok(output)
    }

    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    pub(crate) fn copy_rational(
        &self,
        value: &Rational,
    ) -> Result<Rational, CheckerResourceRefusal> {
        for part in [value.numerator(), value.denominator()] {
            self.admit_size(LimitKind::IntegerBits, part.magnitude_bits())?;
        }
        value
            .checked_copy(self.exec.bounds(), self.exec.storage())
            .map_err(|stop| self.kernel_stop(stop))
    }

    /// Format an already admitted view whose Debug implementation performs no
    /// scalar conversion or other unaccounted work. Scalar-bearing callers
    /// construct their safe view with integer_text/rational first.
    pub(crate) fn format(&self, value: &impl fmt::Debug) -> Result<String, CheckerResourceRefusal> {
        let mut output = Output {
            scope: self,
            text: String::new(),
            error: None,
        };
        let result = write!(output, "{value:?}");
        if let Some(error) = output.error {
            return Err(error);
        }
        result.map_err(|_| Self::fault("admitted-debug-output"))?;
        Ok(output.text)
    }
    pub(crate) fn identity(&self) -> IdentityLimits {
        self.identity
    }

    /// The route's execution context, lent to native key and restore
    /// primitives and to nested checks.
    pub(crate) fn exec(&self) -> &LentRoute<'e, 'b> {
        &self.exec
    }

    /// Encode already computed fields under the original identity and admission.
    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    pub(crate) fn canonical_encode<T: Encode + ?Sized>(
        &self,
        value: &T,
    ) -> Result<Vec<u8>, CheckerResourceRefusal> {
        let mut output = CanonicalOutput {
            scope: self,
            bytes: Vec::new(),
            error: None,
        };
        let mut reservation = CanonicalReservation(self);
        let mut writer = Writer::with_reservation(
            &mut output,
            Limits::new(self.identity.input_bytes),
            &mut reservation,
        );
        let result = value
            .encode_into(&mut writer)
            .and_then(|()| writer.finish().map(|_| ()));
        self.poll()?;
        if let Some(error) = output.error {
            return Err(error);
        }
        result.map_err(|error| match error {
            Error::Limit(_) | Error::Allocation { .. } => {
                CheckerResourceRefusal::Identity(ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::of(&error, self.identity),
                ))
            }
            Error::ReservationDenied { .. } => self.denied(),
            _ => Self::fault("canonical-field-codec"),
        })?;
        Ok(output.bytes)
    }

    pub(crate) fn canonical_text<T: Encode + ?Sized>(
        &self,
        value: &T,
    ) -> Result<String, CheckerResourceRefusal> {
        String::from_utf8(self.canonical_encode(value)?)
            .map_err(|_| Self::fault("canonical-codec-emits-utf8"))
    }
}
struct CanonicalOutput<'s, 'e, 'b> {
    scope: &'s Scope<'e, 'b>,
    bytes: Vec<u8>,
    error: Option<CheckerResourceRefusal>,
}

impl Sink for CanonicalOutput<'_, '_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let mut write = || -> Result<(), CheckerResourceRefusal> {
            self.scope.retain(bytes.len())?;
            self.bytes
                .try_reserve_exact(bytes.len())
                .map_err(|_| CheckerResourceRefusal::Allocation)?;
            self.bytes.extend_from_slice(bytes);
            Ok(())
        };
        write().map_err(|error| {
            self.error = Some(error);
            Error::Serialize("checker output admission denied".into())
        })
    }
}

struct Output<'s, 'e, 'b> {
    scope: &'s Scope<'e, 'b>,
    text: String,
    error: Option<CheckerResourceRefusal>,
}

impl Write for Output<'_, '_, '_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        if self.error.is_some() {
            return Err(fmt::Error);
        }
        self.scope.append(&mut self.text, text).map_err(|error| {
            self.error = Some(error);
            fmt::Error
        })
    }
}

// Canonical output and writer reservations borrow the scope only for each
// reservation.
struct CanonicalReservation<'s, 'e, 'b>(&'s Scope<'e, 'b>);
impl filament_canonical::Reservation for CanonicalReservation<'_, '_, '_> {
    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        self.0
            .retain(bytes)
            .map_err(|_| filament_canonical::ReservationDenied)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exec_fixture::Root;
    use filament_exact::{Cancel, CancelCause};
    use fsl_foundation::stop_record::{StopCause, StopClass};
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    fn stopped(refusal: &CheckerResourceRefusal) -> &fsl_foundation::stop_record::StopRecord {
        match refusal {
            CheckerResourceRefusal::Stopped(record) => record,
            other => panic!("expected a stop, got {other:?}"),
        }
    }

    #[cfg(feature = "test-support")]
    #[trace("FR-163-AC-14", "FR-183-AC-14")]
    #[test]
    fn retained_measurement_tracks_only_successful_reservations() {
        let _ = crate::measurement_support::take_retained_bytes_measurement();
        let root = Root::new().with_retained_bytes(56);
        let mut exec = root.ctx();
        let storage = checker_storage(56);
        let mut resources = CheckerResources {
            exec: &mut exec,
            identity: IdentityLimits::default(),
            storage,
        };
        let scope = Scope::borrow(&mut resources).expect("checker resource scope");
        assert_eq!(scope.retain(37), Ok(()));
        assert_eq!(scope.retain(19), Ok(()));
        assert!(matches!(
            scope.retain(1),
            Err(CheckerResourceRefusal::Stopped(_))
        ));
        assert_eq!(
            crate::measurement_support::take_retained_bytes_measurement(),
            crate::measurement_support::RetainedBytesMeasurement {
                total: 56,
                peak: 56,
            }
        );
    }

    #[trace("FR-163-AC-14", "FR-183-AC-14")]
    #[test]
    fn a_storage_stop_is_stopped_and_dropping_the_scope_releases_the_bytes() {
        let root = Root::new().with_retained_bytes(40);
        let mut exec = root.ctx();
        let storage = checker_storage(40);
        let mut resources = CheckerResources {
            exec: &mut exec,
            identity: IdentityLimits::default(),
            storage: storage.clone(),
        };
        {
            let scope = Scope::borrow(&mut resources).expect("scope");
            assert_eq!(scope.retain(30), Ok(()));
            assert_eq!(storage.budget().live(), 30);
            let denied = scope.retain(11).expect_err("over the byte bound");
            let record = stopped(&denied);
            assert_eq!(record.cause, StopCause::StorageLimit);
            assert_eq!(record.setting, Some("storage.checker_bytes"));
            assert_eq!(record.bound, Some(40));
            // The first stop is sticky: nothing later establishes a verdict.
            assert_eq!(scope.retain(1), Err(denied));
        }
        assert_eq!(storage.budget().live(), 0);
    }

    #[trace("FR-163-AC-14", "FR-183-AC-14")]
    #[test]
    fn deadline_and_cancel_stop_with_their_own_cause() {
        for (cause, expected) in [
            (CancelCause::Deadline, StopCause::Deadline),
            (CancelCause::Requested, StopCause::Cancelled),
        ] {
            let cancel = Cancel::new();
            let root = Root::with_cancel(&cancel);
            let mut exec = root.ctx();
            let scope = Scope::new(&mut exec, IdentityLimits::default(), checker_storage(40))
                .expect("uncancelled");
            assert_eq!(scope.poll(), Ok(()));
            cancel.cancel(cause);
            let stop = scope.poll().expect_err("cancelled");
            let record = stopped(&stop);
            assert_eq!(record.cause, expected);
            assert_eq!(record.cause.class(), StopClass::Interrupted);
            assert!(matches!(
                scope.retain(1),
                Err(CheckerResourceRefusal::Stopped(_))
            ));
        }
    }

    #[trace("FR-163-AC-14", "FR-183-AC-14")]
    #[test]
    fn opening_a_scope_on_a_cancelled_route_is_refused() {
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Deadline);
        let root = Root::with_cancel(&cancel);
        let mut exec = root.ctx();
        let refused = Scope::new(&mut exec, IdentityLimits::default(), checker_storage(40))
            .err()
            .expect("cancelled before the first poll");
        assert_eq!(stopped(&refused).cause, StopCause::Deadline);
    }

    #[trace("FR-163-AC-14", "FR-183-AC-14")]
    #[test]
    fn an_integer_wider_than_its_value_limit_is_a_value_stop() {
        let limits = filament_exact::ValueLimits {
            integer_bits: 8,
            ..crate::exec_fixture::LIMITS
        };
        let root = Root::with_limits(limits, &Cancel::new());
        let mut exec = root.ctx();
        let scope =
            Scope::new(&mut exec, IdentityLimits::default(), checker_storage(40)).expect("scope");
        let refused = scope
            .integer_text(&fixture_integer_value(1000))
            .expect_err("ten bits against an eight-bit limit");
        let record = stopped(&refused);
        assert_eq!(record.cause, StopCause::ValueLimit);
        assert_eq!(record.bound, Some(8));
        drop(scope);
        let fresh =
            Scope::new(&mut exec, IdentityLimits::default(), checker_storage(40)).expect("scope");
        assert_eq!(
            fresh.integer_text(&fixture_integer_value(200)),
            Ok("200".to_owned())
        );
    }

    #[trace("FR-163-AC-14", "FR-183-AC-14")]
    #[test]
    fn canonical_fields_keep_the_nondefault_identity_ceiling() {
        let root = Root::new();
        let mut exec = root.ctx();
        let identity = IdentityLimits::default().with_input_bytes(4);
        let mut resources = CheckerResources {
            exec: &mut exec,
            identity,
            storage: checker_storage(64),
        };
        let scope = Scope::borrow(&mut resources).expect("original resources");
        assert_eq!(scope.identity(), identity);
        assert!(matches!(
            scope.canonical_encode(&serde_json::Value::String("abc".to_owned())),
            Err(CheckerResourceRefusal::Identity(ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Limit(_)
            )))
        ));
    }
}
