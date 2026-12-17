// SPDX-License-Identifier: AGPL-3.0-or-later
//! Preserve original native data before the Boolean/value adapters.

mod points;
pub(crate) use points::Owner as PreparedDiagnosticPointOwner;
pub use points::PreparedDiagnosticPoints;
pub(crate) use points::PreparedDiagnosticSelection;

use super::evaluate::{DiagnosticRun, ReferenceOrigins, UnavailableRead};
use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::{Cancel, Meter, Outcome};
use fsl_foundation::budget::{BudgetStop, DiagnosticStop};
use fsl_foundation::diagnostic::DiagnosticEvaluation;
use ix_trace_rs::implements;
use std::boxed::Box;

/// Work, initialized storage and physical permission under the actual
/// diagnostic owner. Physical requests never debit retained storage again.
pub(super) struct Allocation<'owner, 'stop> {
    pub(super) owner: &'owner fsl_foundation::budget::DiagnosticBudget,
    pub(super) stopped: &'stop std::cell::RefCell<Option<DiagnosticStop>>,
}

impl Allocation<'_, '_> {
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn request(
        &self,
        request: filament_exact::ValueFundingRequest,
    ) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.borrow().is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        let result = fsl_foundation::budget::admit_value_funding_request_using(
            request,
            &mut |units| work(self.owner, units),
            &mut |bytes| storage(self.owner, bytes),
            &mut |_bytes| work(self.owner, 0),
            &mut || DiagnosticStop::SizeOverflow,
        );
        result.map_err(|original| {
            self.stopped.borrow_mut().get_or_insert(original);
            filament_exact::ReservationDenied
        })
    }
}

impl filament_exact::Reservation for Allocation<'_, '_> {
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.request(filament_exact::ValueFundingRequest::Reserve { bytes })
    }
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn mechanical_work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.request(filament_exact::ValueFundingRequest::Work { units })
    }
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn initialize_integer(
        &mut self,
        previous_limbs32: usize,
        initialized_limbs32: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        self.request(filament_exact::ValueFundingRequest::InitializeInteger {
            previous_limbs32,
            initialized_limbs32,
        })
    }
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn initialize_payload(
        &mut self,
        retention: filament_exact::ValueRetention,
        initialized_bytes: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        self.request(filament_exact::ValueFundingRequest::InitializePayload {
            retention,
            initialized_bytes,
        })
    }
}

/// Forward a native request to the already selected original Reservation.
/// Its four actual hooks retain their existing owner and first-stop policy.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn reservation_request(
    allocation: &mut dyn filament_exact::Reservation,
    denied: &dyn Fn() -> DiagnosticStop,
    request: filament_exact::ValueFundingRequest,
) -> Result<(), DiagnosticStop> {
    use filament_exact::ValueFundingRequest;
    let admitted = match request {
        ValueFundingRequest::Work { units } => allocation.mechanical_work(units),
        ValueFundingRequest::InitializeInteger {
            previous_limbs32,
            initialized_limbs32,
        } => allocation.initialize_integer(previous_limbs32, initialized_limbs32),
        ValueFundingRequest::InitializePayload {
            retention,
            initialized_bytes,
        } => allocation.initialize_payload(retention, initialized_bytes),
        ValueFundingRequest::Reserve { bytes } => allocation.reserve(bytes),
    };
    admitted.map_err(|_| denied())
}

/// Move the original native funding failure without erasing its class.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn funding_stop(
    original: filament_exact::ValueFundingError<DiagnosticStop>,
) -> DiagnosticStop {
    use filament_exact::IdentityCopyError;
    match original {
        IdentityCopyError::Policy(original) => original,
        IdentityCopyError::Allocation { requested } => {
            DiagnosticStop::IdentityCopy(IdentityCopyError::Allocation { requested })
        }
        IdentityCopyError::Capacity { requested } => {
            DiagnosticStop::IdentityCopy(IdentityCopyError::Capacity { requested })
        }
    }
}

/// Consume the original first denial, never infer it from current usage or
/// from a cancellation that could have occurred after the native operation.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn allocation_stop(
    stopped: &std::cell::RefCell<Option<DiagnosticStop>>,
) -> DiagnosticStop {
    match stopped.borrow_mut().take() {
        Some(original) => original,
        None => DiagnosticStop::Fault(filament_semantic_value::catalog::InternalFault::new(
            "S6a",
            "native-funding-denial-has-its-original-owner-stop",
        )),
    }
}

/// Admit the native allocation-free ExpressionLocation equality. The original
/// owner compares its authored text and, at most, both retained parent chains;
/// no path Vec or private ordering collision path is materialized.
pub(super) fn location_comparison_work(
    left: &filament_semantic_value::location::ExpressionLocation,
    right: &filament_semantic_value::location::ExpressionLocation,
) -> Result<u64, DiagnosticStop> {
    use filament_semantic_value::location::ExpressionOwner;
    let text_len = |owner: &ExpressionOwner| match owner {
        ExpressionOwner::Body { function, .. } | ExpressionOwner::Measure { function, .. } => {
            function.len()
        }
        ExpressionOwner::TypeDeclaration { name } => name.len(),
        ExpressionOwner::StateClause { clause, .. } => clause.len(),
        ExpressionOwner::ModelOperationClause { operation, .. } => operation.len(),
        ExpressionOwner::Expression | ExpressionOwner::ProtocolAttempt { .. } => 0,
    };
    left.depth()
        .checked_add(right.depth())
        .and_then(|n| n.checked_add(text_len(&left.origin)))
        .and_then(|n| n.checked_add(text_len(&right.origin)))
        .and_then(|n| n.checked_add(1))
        .and_then(|n| u64::try_from(n).ok())
        .ok_or(DiagnosticStop::SizeOverflow)
}

pub(super) fn work(
    owner: &fsl_foundation::budget::DiagnosticBudget,
    units: u64,
) -> Result<(), DiagnosticStop> {
    owner
        .charge(
            filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                .work(filament_exact::Integer::from(units)),
        )
        .map_err(DiagnosticStop::Budget)
}

pub(super) fn storage(
    owner: &fsl_foundation::budget::DiagnosticBudget,
    initialized_bytes: usize,
) -> Result<(), DiagnosticStop> {
    let bytes = u64::try_from(initialized_bytes).map_err(|_| DiagnosticStop::SizeOverflow)?;
    owner.retain(bytes).map_err(DiagnosticStop::Budget)
}

#[deny(clippy::wildcard_enum_match_arm)]
#[implements("FR-226-AC-16", "FSpec-FR-331-AC-80", "FR-063-AC-7")]
pub(super) fn evaluation(
    result: Result<DiagnosticRun, UnavailableRead>,
    meter: &Meter,
) -> DiagnosticEvaluation<ReferenceOrigins> {
    let (evaluation, origins, locus) = match result {
        Ok(evaluation) => evaluation,
        Err((binder, cause, location, slot)) => {
            return DiagnosticEvaluation::Unavailable {
                slot,
                binder,
                cause,
                location,
            };
        }
    };
    let cause = match evaluation.outcome {
        FamilyOutcome::Evaluated(outcome) => match outcome {
            Outcome::Completed(value) => {
                return DiagnosticEvaluation::Completed { value, origins };
            }
            Outcome::Undefined(undefined) => DiagnosticStop::KernelUndefined(undefined),
            Outcome::Refused(refusal) => DiagnosticStop::KernelRefused(refusal),
            Outcome::Incomplete(record) => match meter.cancel().and_then(Cancel::tripped) {
                Some(source) => DiagnosticStop::Budget(BudgetStop::Cancelled(source)),
                None => DiagnosticStop::KernelAccounting {
                    configured_limit: configured_limit(meter, &record),
                    record: Box::new(record),
                },
            },
        },
        FamilyOutcome::FamilyEvaluated(family) => match family {
            FamilyResult::Refused(cause) => {
                return DiagnosticEvaluation::FamilyRefused {
                    cause,
                    location: evaluation.location,
                    locus,
                }
            }
            FamilyResult::Undefined(cause) => {
                return DiagnosticEvaluation::FamilyUndefined {
                    cause,
                    location: evaluation.location,
                    locus,
                }
            }
            FamilyResult::Incomplete(cause) => {
                return DiagnosticEvaluation::FamilyIncomplete {
                    cause,
                    location: evaluation.location,
                    locus,
                }
            }
        },
        #[cfg(seam_probe_eval_downstream)]
        FamilyOutcome::__SeamProbe => unreachable!("never constructed outside the probe build"),
    };
    DiagnosticEvaluation::Stopped {
        cause,
        location: evaluation.location,
        locus,
    }
}

pub(crate) use fsl_foundation::budget::diagnostic_configured_limit as configured_limit;

/// Borrow the actual construction owner's existing copy-input capability.
/// This adapter owns no counters and returns only a private unwind marker;
/// ConstructionAdmission retains the original failure before it returns.
pub(super) struct CopyAdmission<'a> {
    budget: std::cell::RefCell<&'a mut dyn fsl_foundation::budget::DiagnosticPreparationBudget>,
}

/// Machine-local copy operations, independent of the owner's borrow lifetime.
pub(super) trait NativeCopies {
    fn funding_request(
        &self,
        request: filament_exact::ValueFundingRequest,
    ) -> Result<(), DiagnosticStop>;
    fn value(
        &self,
        original: &filament_exact::Value,
    ) -> Result<filament_exact::Value, DiagnosticStop>;
    fn origins(&self, original: &ReferenceOrigins) -> Result<ReferenceOrigins, DiagnosticStop>;
    fn node(
        &self,
        original: &filament_exact::NodeKey,
    ) -> Result<filament_exact::NodeKey, DiagnosticStop>;
}

impl<'a> CopyAdmission<'a> {
    pub(super) fn new(
        budget: &'a mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
    ) -> Self {
        Self {
            budget: std::cell::RefCell::new(budget),
        }
    }

    /// Forward the native producer's four events to this SAME actual owner.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn funding_request(
        &self,
        request: filament_exact::ValueFundingRequest,
    ) -> Result<(), DiagnosticStop> {
        fsl_foundation::budget::admit_value_funding_request(
            request,
            &mut **self.budget.borrow_mut(),
            &mut || copy_unwind(filament_exact::ReservationDenied),
            &mut || DiagnosticStop::SizeOverflow,
        )
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn copy_unwind(_: filament_exact::ReservationDenied) -> DiagnosticStop {
    DiagnosticStop::Fault(filament_semantic_value::catalog::InternalFault::new(
        "diagnostic-native-copy",
        "the-original-construction-owner-retains-the-first-copy-refusal",
    ))
}

impl NativeCopies for CopyAdmission<'_> {
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn funding_request(
        &self,
        request: filament_exact::ValueFundingRequest,
    ) -> Result<(), DiagnosticStop> {
        CopyAdmission::funding_request(self, request)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn value(
        &self,
        original: &filament_exact::Value,
    ) -> Result<filament_exact::Value, DiagnosticStop> {
        let mut budget = self.budget.borrow_mut();
        budget.retain_value_input(original).map_err(copy_unwind)?;
        Ok(original.clone())
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn origins(&self, original: &ReferenceOrigins) -> Result<ReferenceOrigins, DiagnosticStop> {
        // Runtime frame inputs already retained the actual backing/locus in
        // the SAME request origin ledger. This original native owner method
        // admits only its genuinely new outgoing handles before the clone.
        original
            .try_clone_with_budget(&mut **self.budget.borrow_mut())
            .map_err(copy_unwind)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn node(
        &self,
        original: &filament_exact::NodeKey,
    ) -> Result<filament_exact::NodeKey, DiagnosticStop> {
        let mut budget = self.budget.borrow_mut();
        budget.retain_node_input(original).map_err(copy_unwind)?;
        budget.work(1).map_err(copy_unwind)?;
        budget.reserve(8).map_err(copy_unwind)?;
        Ok(original.clone())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_eval::Evaluation;
    use filament_exact::{
        CancelCause, Charge, ChargePoint, Incomplete, InjectedDenial, Integer, LimitKind,
        ScalarLimits,
    };
    use fsl_foundation::budget::DiagnosticBudget;
    use ix_trace_rs::trace;
    use std::num::NonZeroU64;

    fn limits() -> ScalarLimits {
        ScalarLimits {
            integer_bits: 11,
            decimal_digits: 13,
            scale_expansion: 17,
            text_input_bytes: 19,
            text_scalars: 23,
            normalized_scalars: 29,
            unit_edges: 31,
            value_occurrences: 37,
            work_units: 41,
            result_units: 43,
            projection_bytes: 0,
        }
    }

    fn stopped(record: Incomplete) -> DiagnosticRun {
        (
            Evaluation {
                outcome: FamilyOutcome::Evaluated(Outcome::Incomplete(record)),
                location: None,
                losses: Vec::new(),
                frame_depth: 0,
                peak_live_occurrences: 0,
            },
            ReferenceOrigins::default(),
            None,
        )
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn actual_native_reservation_hooks_keep_work_initialization_and_permission_distinct() {
        use filament_exact::Reservation;
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(
            19,
            ScalarLimits {
                work_units: 7,
                ..limits()
            },
            &request,
        );
        let stopped = std::cell::RefCell::new(None);
        let mut allocation = Allocation {
            owner: &owner,
            stopped: &stopped,
        };
        allocation
            .mechanical_work(7)
            .expect("actual native work grant");
        allocation
            .initialize_integer(0, 1)
            .expect("one logical 64-bit digit");
        allocation
            .initialize_integer(1, 1)
            .expect("replacement within the admitted logical digit");
        allocation
            .initialize_integer(2, 1)
            .expect("next logical digit");
        allocation
            .initialize_payload(filament_exact::ValueRetention::Kept, 3)
            .expect("ready native payload");
        let prefix = owner.usage();
        assert_eq!(prefix.work_units, 7);
        assert_eq!(prefix.retained_bytes, 19);
        allocation
            .reserve(4096)
            .expect("physical permission has no retained-byte debit");
        assert_eq!(owner.usage(), prefix);
        assert!(stopped.borrow().is_none());
        assert_eq!(request.tripped(), None);

        let denied_owner = DiagnosticBudget::new(
            18,
            ScalarLimits {
                work_units: 7,
                ..limits()
            },
            &Cancel::new(),
        );
        let stopped = std::cell::RefCell::new(None);
        let mut allocation = Allocation {
            owner: &denied_owner,
            stopped: &stopped,
        };
        allocation.mechanical_work(7).unwrap();
        allocation.initialize_integer(0, 3).unwrap();
        assert!(allocation
            .initialize_payload(filament_exact::ValueRetention::Kept, 3)
            .is_err());
        let prefix = denied_owner.usage();
        denied_owner.cancel(CancelCause::Deadline);
        assert!(allocation.reserve(4096).is_err());
        assert_eq!(denied_owner.usage(), prefix);
        assert!(
            matches!(allocation_stop(&stopped), DiagnosticStop::Budget(BudgetStop::Limit(original))
            if original.setting() == fsl_foundation::Setting::AnalysisRetainedBytes
                && original.configured_bound() == 18 && original.actual() == 19)
        );
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn original_integer_kernel_uses_the_real_native_reservation_owner_and_denied_prefix() {
        use filament_exact::{IntegerArithmetic, ValueFundingRequest};
        let left = Integer::from(1u64).pow(&Integer::from(128u64));
        let right = Integer::from(7u64);
        let mut kernel_limits = limits();
        kernel_limits.integer_bits = 100_000;
        kernel_limits.work_units = 100_000_000;
        let expected = filament_exact::evaluate_integer_arithmetic(
            IntegerArithmetic::Add(&left, &right),
            None,
            &mut Meter::new(kernel_limits),
        );
        let Outcome::Completed(expected) = expected else {
            panic!("original arithmetic oracle");
        };
        let attempt = |retained, work_limit| {
            let mut caps = kernel_limits;
            caps.work_units = work_limit;
            let owner = DiagnosticBudget::new(retained, caps, &Cancel::new());
            let stopped = std::cell::RefCell::new(None);
            let mut allocation = Allocation {
                owner: &owner,
                stopped: &stopped,
            };
            let result = owner.with_invocation_meter(|meter| {
                filament_exact::evaluate_integer_arithmetic_with_funding(
                    IntegerArithmetic::Add(&left, &right),
                    None,
                    meter,
                    &mut |request| {
                        use filament_exact::Reservation;
                        let admitted = match request {
                            ValueFundingRequest::Work { units } => {
                                allocation.mechanical_work(units)
                            }
                            ValueFundingRequest::InitializeInteger {
                                previous_limbs32,
                                initialized_limbs32,
                            } => {
                                allocation.initialize_integer(previous_limbs32, initialized_limbs32)
                            }
                            ValueFundingRequest::InitializePayload {
                                retention,
                                initialized_bytes,
                            } => allocation.initialize_payload(retention, initialized_bytes),
                            ValueFundingRequest::Reserve { bytes } => allocation.reserve(bytes),
                        };
                        admitted.map_err(|_| allocation_stop(&stopped))
                    },
                )
                .map_err(funding_stop)
            });
            let prefix = owner.usage();
            owner.cancel(CancelCause::Deadline);
            assert_eq!(owner.usage(), prefix);
            (result, prefix)
        };
        let (result, usage) = attempt(100_000_000, 100_000_000);
        assert!(matches!(result, Ok(Outcome::Completed(ref actual)) if actual == &expected));
        assert!(usage.work_units > 0);
        assert!(usage.retained_bytes > 0);
        for cap in [
            0,
            usage.retained_bytes - 1,
            usage.retained_bytes,
            usage.retained_bytes + 1,
        ] {
            let (result, prefix) = attempt(cap, 100_000_000);
            assert_eq!(
                matches!(result, Ok(Outcome::Completed(ref actual)) if actual == &expected),
                cap >= usage.retained_bytes
            );
            assert!(prefix.retained_bytes <= cap);
            if cap < usage.retained_bytes {
                assert!(matches!(result, Err(DiagnosticStop::Budget(_))));
            }
        }
        for cap in [
            0,
            usage.work_units - 1,
            usage.work_units,
            usage.work_units + 1,
        ] {
            let (result, prefix) = attempt(100_000_000, cap);
            assert_eq!(
                matches!(result, Ok(Outcome::Completed(ref actual)) if actual == &expected),
                cap >= usage.work_units
            );
            assert!(prefix.work_units <= cap);
            if cap < usage.work_units {
                assert!(matches!(result, Err(DiagnosticStop::Budget(_))));
            }
        }
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn original_boolean_and_numeric_order_use_the_selected_owner_and_native_outcomes() {
        use filament_exact::{
            BooleanConnective, Decimal, OrderedOperands, OrderingOperator, Rational,
        };
        let left = Integer::from(1u64).pow(&Integer::from(128u64));
        let right = Integer::from(7u64);
        let rational_left = Rational::from_integer(left.clone());
        let rational_right = Rational::from_integer(right.clone());
        let decimal_left = Decimal::new(left.clone(), 1);
        let decimal_right = Decimal::new(right.clone(), 2);
        let mut caps = limits();
        caps.integer_bits = 100_000;
        caps.decimal_digits = 100_000;
        caps.scale_expansion = 100_000;
        caps.result_units = 100_000;
        caps.work_units = 100_000_000;
        for case in 0..5 {
            let operands = || match case {
                2 => OrderedOperands::Integers(&left, &right),
                3 => OrderedOperands::Rationals(&rational_left, &rational_right),
                4 => OrderedOperands::Decimals(&decimal_left, &decimal_right),
                _ => unreachable!("the native ordering cases are explicit"),
            };
            let expected = match case {
                0 => filament_exact::evaluate_boolean(
                    BooleanConnective::Not(false),
                    &mut Meter::new(caps),
                ),
                1 => match filament_exact::retain_boolean(true, &mut Meter::new(caps)) {
                    Ok(value) => Outcome::Completed(value),
                    Err(record) => Outcome::Incomplete(record),
                },
                2..=4 => filament_exact::order_numbers(
                    OrderingOperator::Greater,
                    operands(),
                    &mut Meter::new(caps),
                ),
                _ => unreachable!("the native cases are explicit"),
            };
            let Outcome::Completed(expected) = expected else {
                panic!("ordinary original native Boolean oracle")
            };
            let attempt = |bytes, work, cancelled| {
                let mut caps = caps;
                caps.work_units = work;
                let owner = DiagnosticBudget::new(bytes, caps, &Cancel::new());
                if cancelled {
                    owner.cancel(CancelCause::Requested);
                }
                let stopped = std::cell::RefCell::new(None);
                let mut allocation = Allocation {
                    owner: &owner,
                    stopped: &stopped,
                };
                let result = owner.with_invocation_meter(|meter| {
                    let mut before = |request| {
                        reservation_request(&mut allocation, &|| allocation_stop(&stopped), request)
                    };
                    match case {
                        0 => filament_exact::evaluate_boolean_with_funding(
                            BooleanConnective::Not(false),
                            meter,
                            &mut before,
                        ),
                        1 => filament_exact::retain_boolean_with_funding(true, meter, &mut before)
                            .map(|result| match result {
                                Ok(value) => Outcome::Completed(value),
                                Err(record) => Outcome::Incomplete(record),
                            }),
                        2..=4 => filament_exact::order_numbers_with_funding(
                            OrderingOperator::Greater,
                            operands(),
                            meter,
                            &mut before,
                        ),
                        _ => unreachable!("the native cases are explicit"),
                    }
                    .map_err(funding_stop)
                });
                let prefix = owner.usage();
                owner.cancel(CancelCause::Deadline);
                assert_eq!(owner.usage(), prefix);
                (result, prefix)
            };
            let (result, exact) = attempt(100_000_000, 100_000_000, false);
            assert!(matches!(result, Ok(Outcome::Completed(actual)) if actual == expected));
            assert!(exact.work_units > 0);
            for cap in [
                0,
                exact.retained_bytes.saturating_sub(1),
                exact.retained_bytes,
                exact.retained_bytes + 1,
            ] {
                let (actual, prefix) = attempt(cap, 100_000_000, false);
                assert_eq!(
                    matches!(actual, Ok(Outcome::Completed(value)) if value == expected),
                    cap >= exact.retained_bytes
                );
                assert!(prefix.retained_bytes <= cap);
            }
            for cap in [
                0,
                exact.work_units - 1,
                exact.work_units,
                exact.work_units + 1,
            ] {
                let (actual, prefix) = attempt(100_000_000, cap, false);
                assert_eq!(
                    matches!(actual, Ok(Outcome::Completed(value)) if value == expected),
                    cap >= exact.work_units
                );
                assert!(prefix.work_units <= cap);
            }
            let (actual, prefix) = attempt(100_000_000, 100_000_000, true);
            assert!(matches!(
                actual,
                Err(DiagnosticStop::Budget(BudgetStop::Cancelled(
                    CancelCause::Requested
                )))
            ));
            assert_eq!(prefix.retained_bytes, 0);
            assert_eq!(prefix.work_units, 0);
        }
    }

    #[trace("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    #[test]
    fn native_diagnostic_accounting_preserves_each_original_scalar_denial() {
        let caps = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 0];
        assert_eq!(LimitKind::ALL.len(), caps.len());
        for (kind, cap) in LimitKind::ALL.into_iter().zip(caps) {
            let request = Cancel::new();
            let owner = DiagnosticBudget::new(0, limits(), &request);
            let mut meter = Meter::clone(&owner.meter());
            let charge = Charge::new(ChargePoint::CollectionVisit);
            let charge = match kind {
                LimitKind::WorkUnits => charge.work(Integer::from(cap + 1)),
                LimitKind::ResultUnits => charge.results(cap + 1),
                LimitKind::ProjectionBytes => charge.projection_bytes(cap + 1),
                LimitKind::IntegerBits
                | LimitKind::DecimalDigits
                | LimitKind::ScaleExpansion
                | LimitKind::TextInputBytes
                | LimitKind::TextScalars
                | LimitKind::NormalizedScalars
                | LimitKind::UnitEdges
                | LimitKind::ValueOccurrences => charge.size(kind, cap + 1),
                LimitKind::LiveOccurrences => unreachable!("not a scalar grant member"),
            };
            let original = meter
                .charge(charge)
                .expect_err("the actual cap is exceeded");
            assert_eq!(original.limit_kind, kind);
            assert_eq!(original.limit, cap);
            let result = evaluation(Ok(stopped(original.clone())), &meter);
            let DiagnosticEvaluation::Stopped {
                cause:
                    DiagnosticStop::KernelAccounting {
                        record,
                        configured_limit,
                    },
                ..
            } = result
            else {
                panic!("native accounting remains a distinct original record");
            };
            assert_eq!(record.as_ref(), &original);
            assert_eq!(configured_limit, cap);
            assert_eq!(owner.usage().work_units, 0);
            assert_eq!(owner.usage().retained_bytes, 0);
            assert_eq!(request.tripped(), None);
        }
    }

    #[trace("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    #[test]
    fn native_diagnostic_injection_keeps_actual_cap_and_original_precharge_record() {
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(0, limits(), &request);
        let mut meter = Meter::clone(&owner.meter()).with_injected_denial(InjectedDenial {
            point: ChargePoint::CollectionVisit,
            occurrence: NonZeroU64::new(1).expect("first charge"),
        });
        let original = meter
            .charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::one()))
            .expect_err("the actual native injection denies its first charge");
        assert_eq!(original.limit, 0);
        assert_eq!(original.consumed, 0);
        let result = evaluation(Ok(stopped(original.clone())), &meter);
        let DiagnosticEvaluation::Stopped {
            cause:
                DiagnosticStop::KernelAccounting {
                    record,
                    configured_limit,
                },
            ..
        } = result
        else {
            panic!("native injection remains accounting");
        };
        assert_eq!(
            record.as_ref(),
            &original,
            "do not rewrite the native record's limit"
        );
        assert_eq!(configured_limit, limits().work_units);
        assert_eq!(owner.usage().work_units, 0);
        assert_eq!(request.tripped(), None);
    }

    #[trace("FR-226-AC-13", "FR-276-AC-4", "FSpec-FR-331-AC-80")]
    #[test]
    fn native_diagnostic_cancellation_keeps_its_source_without_polling_the_caller() {
        for source in [CancelCause::Requested, CancelCause::Deadline] {
            let request = Cancel::new();
            let _counting = request.count_charges();
            let owner = DiagnosticBudget::new(0, limits(), &request);
            owner.cancel(source);
            let mut meter = Meter::clone(&owner.meter());
            let original = meter
                .charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::one()))
                .expect_err("the diagnostic's actual token denies the charge");
            let result = evaluation(Ok(stopped(original)), &meter);
            assert!(matches!(
                result,
                DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::Budget(BudgetStop::Cancelled(actual)), ..
                } if actual == source
            ));
            assert_eq!(owner.usage().work_units, 0);
            assert_eq!(request.tripped(), None);
            assert_eq!(request.charges(), 0);
        }
    }
    #[trace("FR-226-AC-13", "FR-276-AC-4", "FSpec-FR-331-AC-80")]
    #[test]
    fn native_diagnostic_denial_survives_another_invocations_cancelled_charge() {
        for injected in [false, true] {
            let request = Cancel::new();
            let _counting = request.count_charges();
            let mut policy = limits();
            if !injected {
                policy.work_units = 0;
            }
            let owner = DiagnosticBudget::new(0, policy, &request);
            let result = owner.with_invocation_meter(|meter| {
                if injected {
                    *meter = Meter::clone(meter).with_injected_denial(InjectedDenial {
                        point: ChargePoint::CollectionVisit,
                        occurrence: NonZeroU64::new(1).expect("first charge"),
                    });
                }
                let original = meter
                    .charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::one()))
                    .expect_err("the actual scalar or injected denial precedes cancellation");
                owner.cancel(CancelCause::Deadline);
                assert_eq!(
                    owner.charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::one())),
                    Err(BudgetStop::Cancelled(CancelCause::Deadline)),
                    "another invocation actually polls the diagnostic owner"
                );
                assert_eq!(owner.cancellation_cause(), Some(CancelCause::Deadline));
                let result = evaluation(Ok(stopped(original.clone())), meter);
                assert!(
                    matches!(
                        &result,
                        DiagnosticEvaluation::Stopped {
                            cause: DiagnosticStop::KernelAccounting { record, configured_limit }, ..
                        } if record.as_ref() == &original && *configured_limit == policy.work_units
                    ),
                    "another invocation cannot relabel the original denial: {result:?}"
                );
                result
            });
            assert!(matches!(result, DiagnosticEvaluation::Stopped { .. }));
            assert_eq!(owner.usage().work_units, 0);
            assert_eq!(request.tripped(), None);
            assert_eq!(request.charges(), 0);
        }
    }
}
