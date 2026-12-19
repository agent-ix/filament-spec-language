// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared resource admission for independent certificate and replay work.
//!
//! The scope borrows the invocation's existing meter and cancellation handle.
//! It owns no quota, task plan, source model, trace or producer judgement.

pub(crate) use fsl_replay_base::proof_result::certificate_refusals::CheckerResourceRefusal;
use ix_trace_rs::implements;

use filament_canonical::{Encode, Error, Limits, Sink, Writer};
use filament_exact::{
    Cancel, Charge, ChargePoint, Integer, IntegerDecimalBudget, IntegerDecimalBudgetError,
    IntegerDecimalError, LimitKind, Meter, OrderedOperands, OrderingOperator, Outcome, Rational,
    RationalArithmetic, Reservation, ReservationDenied,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelKeyBudget, ModelKeyError, ModelRestoreBudget};
use std::cell::{RefCell, RefMut};
use std::cmp::Ordering;
use std::fmt::{self, Write};

/// The original invocation resources borrowed for one independent checking stage.
pub struct CheckerResources<'a> {
    /// The existing cumulative meter, including all work already charged.
    pub accounting: &'a mut Meter,
    /// The caller's identity byte ceiling, unchanged during checking.
    pub identity: IdentityLimits,
    /// The original cancellation handle, also installed on `accounting`.
    pub cancel: &'a Cancel,
}

pub(crate) struct Scope<'m, 'c> {
    meter: RefCell<&'m mut Meter>,
    identity: IdentityLimits,
    cancel: &'c Cancel,
    denied: RefCell<Option<CheckerResourceRefusal>>,
}

impl<'m, 'c> Scope<'m, 'c> {
    pub(crate) fn denied(&self) -> CheckerResourceRefusal {
        self.denied
            .borrow()
            .clone()
            .unwrap_or_else(|| Self::fault("denied-charge-has-a-cause"))
    }

    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    pub(crate) fn borrow(
        resources: &'m mut CheckerResources<'c>,
    ) -> Result<Self, CheckerResourceRefusal> {
        if resources.accounting.cancel() != Some(resources.cancel) {
            return Err(CheckerResourceRefusal::CancellationHandle);
        }
        let scope = Self {
            meter: RefCell::new(&mut *resources.accounting),
            identity: resources.identity,
            cancel: resources.cancel,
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

    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    pub(crate) fn poll(&self) -> Result<(), CheckerResourceRefusal> {
        self.cancel.poll();
        if let Some(cause) = self.cancel.tripped() {
            return Err(self.stop(CheckerResourceRefusal::Cancelled(cause)));
        }
        if let Some(error) = self.denied.borrow().as_ref() {
            return Err(error.clone());
        }
        Ok(())
    }

    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    pub(crate) fn work(&self, units: u64) -> Result<(), CheckerResourceRefusal> {
        self.charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)))
    }

    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    pub(crate) fn retain(&self, bytes: usize) -> Result<(), CheckerResourceRefusal> {
        let bytes = u64::try_from(bytes).map_err(|_| CheckerResourceRefusal::SizeOverflow)?;
        self.charge(Charge::new(ChargePoint::GraphResultRetain).results(bytes))?;
        #[cfg(feature = "test-support")]
        crate::measurement_support::record_retained_bytes(bytes);
        Ok(())
    }

    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    pub(crate) fn completed<T>(&self, result: Outcome<T>) -> Result<T, CheckerResourceRefusal> {
        self.poll()?;
        match result {
            Outcome::Completed(value) => Ok(value),
            Outcome::Incomplete(error) => {
                Err(self.stop(CheckerResourceRefusal::Accounting(Box::new(error))))
            }
            Outcome::Undefined(_) | Outcome::Refused(_) => {
                Err(Self::fault("exact-checker-arithmetic-has-a-value"))
            }
        }
    }

    pub(crate) fn append(
        &self,
        target: &mut String,
        text: &str,
    ) -> Result<(), CheckerResourceRefusal> {
        self.work(u64::try_from(text.len()).map_err(|_| CheckerResourceRefusal::SizeOverflow)?)?;
        self.retain(text.len())?;
        target
            .try_reserve(text.len())
            .map_err(|_| CheckerResourceRefusal::Allocation)?;
        target.push_str(text);
        Ok(())
    }

    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    pub(crate) fn integer_text(&self, value: &Integer) -> Result<String, CheckerResourceRefusal> {
        self.charge(
            Charge::new(ChargePoint::GraphResultRetain)
                .size(LimitKind::IntegerBits, value.magnitude_bits()),
        )?;
        let digits = self.meter.borrow().limits().decimal_digits;
        let sign = usize::from(value.is_negative());
        let decimal_bound = usize::try_from(digits)
            .unwrap_or(usize::MAX)
            .saturating_add(sign);
        let identity_bound = usize::try_from(self.identity.input_bytes).unwrap_or(usize::MAX);
        let mut budget = self.budget();
        let text =
            value.try_to_decimal_string_with_budget(decimal_bound.min(identity_bound), &mut budget);
        drop(budget);
        match text {
            Ok(text) => Ok(text),
            Err(IntegerDecimalBudgetError::Denied) => Err(self.denied()),
            Err(IntegerDecimalBudgetError::Decimal(IntegerDecimalError::ByteLimit {
                required,
                ..
            })) => {
                if required.saturating_sub(sign) > usize::try_from(digits).unwrap_or(usize::MAX) {
                    self.charge(Charge::new(ChargePoint::GraphResultRetain).size(
                        LimitKind::DecimalDigits,
                        required.saturating_sub(sign) as u64,
                    ))?;
                }
                Err(CheckerResourceRefusal::Identity(ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Limit(
                        fsl_foundation::diagnostic::LimitExceeded::new(
                            fsl_foundation::Setting::IdentityInputBytes,
                            self.identity.input_bytes,
                            required as u128,
                        ),
                    ),
                )))
            }
            Err(IntegerDecimalBudgetError::Decimal(IntegerDecimalError::Allocation { .. })) => {
                Err(CheckerResourceRefusal::Allocation)
            }
            Err(IntegerDecimalBudgetError::Decimal(IntegerDecimalError::OutputSizeOverflow)) => {
                Err(CheckerResourceRefusal::SizeOverflow)
            }
        }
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
            &mut self.meter.borrow_mut(),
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
                &mut self.meter.borrow_mut(),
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
            self.charge(
                Charge::new(ChargePoint::GraphResultRetain)
                    .size(LimitKind::IntegerBits, part.magnitude_bits()),
            )?;
            let footprint = part.copy_footprint();
            self.work(
                u64::try_from(footprint.limbs).map_err(|_| CheckerResourceRefusal::SizeOverflow)?,
            )?;
            self.retain(footprint.bytes)?;
        }
        Ok(value.clone())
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

    pub(crate) fn cancel(&self) -> &'c Cancel {
        self.cancel
    }

    /// Lend the same meter to a native key or restore primitive.
    ///
    /// Drop this guard before calling any other scope method that charges.
    /// Reading `poll`, `denied`, `stop`, `identity` and `cancel` needs no meter borrow.
    pub(crate) fn budget(&self) -> Budget<'_, 'm, 'c> {
        Budget {
            scope: self,
            meter: self.meter.borrow_mut(),
        }
    }

    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    pub(crate) fn charge(&self, charge: Charge) -> Result<(), CheckerResourceRefusal> {
        self.charge_meter(&mut self.meter.borrow_mut(), charge)
    }

    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    fn charge_meter(
        &self,
        meter: &mut Meter,
        charge: Charge,
    ) -> Result<(), CheckerResourceRefusal> {
        self.poll()?;
        meter.charge(charge).map_err(|error| {
            if let Some(cause) = self.cancel.tripped() {
                self.stop(CheckerResourceRefusal::Cancelled(cause))
            } else {
                self.stop(CheckerResourceRefusal::Accounting(Box::new(error)))
            }
        })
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
struct CanonicalOutput<'s, 'm, 'c> {
    scope: &'s Scope<'m, 'c>,
    bytes: Vec<u8>,
    error: Option<CheckerResourceRefusal>,
}

impl Sink for CanonicalOutput<'_, '_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let mut write = || -> Result<(), CheckerResourceRefusal> {
            self.scope.work(
                u64::try_from(bytes.len()).map_err(|_| CheckerResourceRefusal::SizeOverflow)?,
            )?;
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

struct Output<'s, 'm, 'c> {
    scope: &'s Scope<'m, 'c>,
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

/// One exclusive lending of the scope's original meter to native primitives.
pub(crate) struct Budget<'s, 'm, 'c> {
    scope: &'s Scope<'m, 'c>,
    meter: RefMut<'s, &'m mut Meter>,
}

impl Budget<'_, '_, '_> {
    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    fn charge(&mut self, charge: Charge) -> Result<(), ReservationDenied> {
        self.scope
            .charge_meter(&mut self.meter, charge)
            .map_err(|_| ReservationDenied)
    }
}

impl Reservation for Budget<'_, '_, '_> {
    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        let bytes = u64::try_from(bytes).map_err(|_| {
            self.scope.stop(CheckerResourceRefusal::SizeOverflow);
            ReservationDenied
        })?;
        self.charge(Charge::new(ChargePoint::GraphResultRetain).results(bytes))
    }
}
impl IntegerDecimalBudget for Budget<'_, '_, '_> {
    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)))
    }
}
impl ModelKeyBudget for Budget<'_, '_, '_> {
    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.charge(
            Charge::new(ChargePoint::GraphResultRetain)
                .size(LimitKind::IntegerBits, value.magnitude_bits()),
        )
    }
}
impl ModelRestoreBudget for Budget<'_, '_, '_> {
    #[implements("FR-163-AC-14", "FR-183-AC-14", "FR-237-AC-16")]
    fn meter(&mut self) -> &mut Meter {
        &mut self.meter
    }
}

// Canonical output and writer reservations borrow the scope only for each
// charge; neither holds the exclusive native-restore meter guard.
struct CanonicalReservation<'s, 'm, 'c>(&'s Scope<'m, 'c>);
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
    use filament_exact::{CancelCause, ScalarLimits};
    use ix_trace_rs::trace;

    fn limits(work_units: u64) -> ScalarLimits {
        ScalarLimits {
            integer_bits: 4096,
            decimal_digits: 1000,
            scale_expansion: 1000,
            text_input_bytes: 1000,
            text_scalars: 1000,
            normalized_scalars: 1000,
            unit_edges: 100,
            value_occurrences: 1000,
            work_units,
            result_units: 1000,
            projection_bytes: 1000,
        }
    }

    #[cfg(feature = "test-support")]
    #[trace("FR-163-AC-14", "FR-183-AC-14")]
    #[test]
    fn retained_measurement_tracks_only_successful_owner_charges() {
        let _ = crate::measurement_support::take_retained_bytes_measurement();
        let cancel = Cancel::new();
        let mut scalar_limits = limits(5);
        scalar_limits.result_units = 56;
        let mut meter = Meter::new(scalar_limits).with_cancel(cancel.clone());
        let mut resources = CheckerResources {
            accounting: &mut meter,
            identity: IdentityLimits::default(),
            cancel: &cancel,
        };
        let scope = Scope::borrow(&mut resources).expect("checker resource scope");
        assert_eq!(scope.retain(37), Ok(()));
        assert_eq!(scope.retain(19), Ok(()));
        assert!(matches!(
            scope.retain(1),
            Err(CheckerResourceRefusal::Accounting(_))
        ));
        drop(scope);
        assert_eq!(meter.consumed(LimitKind::ResultUnits), 56);
        assert_eq!(
            crate::measurement_support::take_retained_bytes_measurement(),
            crate::measurement_support::RetainedBytesMeasurement {
                total: 56,
                peak: 56,
            }
        );
    }

    // Resource component control; full product/trace acceptance is exercised
    // at the consuming entries after activation.
    #[trace("FR-163-AC-14", "FR-183-AC-14")]
    #[test]
    fn key_and_restore_lend_the_same_preconsumed_meter() {
        let cancel = Cancel::new();
        let mut meter = Meter::new(limits(5)).with_cancel(cancel.clone());
        meter
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(2_u64)))
            .expect("caller prefix");
        let mut resources = CheckerResources {
            accounting: &mut meter,
            identity: IdentityLimits::default().with_input_bytes(37),
            cancel: &cancel,
        };
        let scope = Scope::borrow(&mut resources).expect("original resources");
        {
            let mut budget = scope.budget();
            IntegerDecimalBudget::work(&mut budget, 2).expect("key work");
            let meter = ModelRestoreBudget::meter(&mut budget);
            assert_eq!(meter.consumed(LimitKind::WorkUnits), 4);
            meter
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(1_u64)))
                .expect("restore work");
            assert!(IntegerDecimalBudget::work(&mut budget, 1).is_err());
        }
        let first = scope.denied();
        assert!(matches!(first, CheckerResourceRefusal::Accounting(_)));
        assert_eq!(scope.work(1), Err(first));
        drop(scope);
        assert_eq!(meter.consumed(LimitKind::WorkUnits), 5);
    }

    #[trace("FR-163-AC-14", "FR-183-AC-14")]
    #[test]
    fn original_cancellation_preserves_its_cause_and_consumed_prefix() {
        let cancel = Cancel::new();
        let mut meter = Meter::new(limits(5)).with_cancel(cancel.clone());
        meter
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(2_u64)))
            .expect("caller prefix");
        cancel.cancel(CancelCause::Deadline);
        let mut resources = CheckerResources {
            accounting: &mut meter,
            identity: IdentityLimits::default().with_input_bytes(37),
            cancel: &cancel,
        };
        assert!(matches!(
            Scope::borrow(&mut resources),
            Err(CheckerResourceRefusal::Cancelled(CancelCause::Deadline))
        ));
        assert_eq!(meter.consumed(LimitKind::WorkUnits), 2);
    }

    #[trace("FR-163-AC-14", "FR-183-AC-14")]
    #[test]
    fn canonical_fields_keep_the_nondefault_identity_ceiling() {
        let cancel = Cancel::new();
        let mut meter = Meter::new(limits(1000)).with_cancel(cancel.clone());
        let identity = IdentityLimits::default().with_input_bytes(4);
        let mut resources = CheckerResources {
            accounting: &mut meter,
            identity,
            cancel: &cancel,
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
