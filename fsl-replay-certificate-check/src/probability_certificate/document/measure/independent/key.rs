// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent encoding of the native, borrowed eight-member product source.

use filament_canonical::{Encode, Error, Sink, Writer};
use filament_exact::{Integer, Rational};
use fsl_eval::probabilistic::key::MeasureProductKey;
use fsl_eval::probabilistic::{
    Accumulator, Amount, MeasurePhase, MonitorState, ProbabilisticKeyBudget,
};
use fsl_eval::simulation::model::ModelKeyError;
use ix_trace_rs::implements;

pub(super) fn encoding_error(error: Error) -> fsl_eval::simulation::model::ModelRestoreError {
    use fsl_eval::simulation::model::{ModelKeyError, ModelRestoreError as Stop};
    use fsl_foundation::diagnostic::EncodingRefusal;
    match error {
        Error::ReservationDenied { .. } => super::restore::denied(),
        Error::Allocation { requested } => {
            Stop::Key(ModelKeyError::Encoding(EncodingRefusal::Allocation {
                requested,
            }))
        }
        Error::Limit(limit) => Stop::Key(ModelKeyError::Encoding(EncodingRefusal::Limit(
            fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::IdentityInputBytes,
                limit.bound,
                u128::from(limit.required),
            ),
        ))),
        _ => Stop::Malformed("accumulator"),
    }
}

/// Compare supplied reward/unit fields with the already selected native fields.
#[implements("FR-196-AC-9")]
pub(super) fn validate_descriptor(
    reward: &crate::probability_certificate::document::ProbabilityRewardObjective,
    descriptor: filament_canonical::NodeRef<'_>,
    unit: filament_canonical::NodeRef<'_>,
    max_bytes: u64,
    budget: &mut crate::ProbabilityKeyAdmission<'_, '_>,
) -> Result<(), fsl_eval::simulation::model::ModelRestoreError> {
    use fsl_eval::simulation::model::{ModelKeyError, ModelRestoreError as Stop};
    use std::cell::RefCell;
    struct Reservation<'a, 'b, 'c, 'e>(&'a RefCell<&'b mut crate::ProbabilityKeyAdmission<'c, 'e>>);
    impl filament_canonical::Reservation for Reservation<'_, '_, '_, '_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
            self.0.borrow_mut().reserve(bytes)
        }
    }
    struct Descriptor<'a, 'b, 'c, 'd, 'e> {
        reward: &'a crate::probability_certificate::document::ProbabilityRewardObjective,
        unit: bool,
        budget: &'b RefCell<&'c mut crate::ProbabilityKeyAdmission<'d, 'e>>,
        max_bytes: u64,
        stopped: &'b RefCell<Option<filament_exact::Stop>>,
    }
    impl Encode for Descriptor<'_, '_, '_, '_, '_> {
        #[implements("FR-196-AC-9")]
        fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
            if self.unit {
                fsl_foundation::scalar_wire::unit(
                    self.reward.unit.as_ref(),
                    writer,
                    |value, writer| {
                        let text = {
                            let mut budget = self.budget.borrow_mut();
                            budget
                                .integer(value)
                                .map_err(|_| Error::ReservationDenied { requested: 0 })?;
                            let (bounds, storage) = budget.bounds();
                            fsl_foundation::scalar_wire::integer_text(
                                value,
                                self.max_bytes,
                                bounds,
                                storage,
                            )
                            .map_err(|stop| {
                                self.stopped.borrow_mut().get_or_insert(stop);
                                Error::ReservationDenied { requested: 0 }
                            })?
                        };
                        writer.string(&text)
                    },
                )
            } else {
                writer.begin_array()?;
                fsl_foundation::node_wire::encode_node_key(&self.reward.model, writer)?;
                writer.string(self.reward.name.as_str())?;
                writer.end_array()
            }
        }
    }
    let budget = RefCell::new(budget);
    let stopped = RefCell::new(None);
    let refused = |error: Error| match stopped.borrow_mut().take() {
        Some(stop) => super::restore::kernel_stop(stop),
        None => encoding_error(error),
    };
    for (actual, is_unit) in [(descriptor, false), (unit, true)] {
        let expected = Descriptor {
            reward,
            unit: is_unit,
            budget: &budget,
            max_bytes,
            stopped: &stopped,
        };
        let actual = super::super::super::writer::encode_admitted(
            &actual,
            max_bytes,
            &mut Reservation(&budget),
        )
        .map_err(refused)?;
        let expected = super::super::super::writer::encode_admitted(
            &expected,
            max_bytes,
            &mut Reservation(&budget),
        )
        .map_err(refused)?;
        budget
            .borrow_mut()
            .work(
                u64::try_from(actual.len().min(expected.len()).saturating_add(1))
                    .map_err(|_| Stop::Key(ModelKeyError::SizeOverflow))?,
            )
            .map_err(|_| super::restore::denied())?;
        if actual != expected {
            return Err(Stop::Malformed("accumulator"));
        }
    }
    Ok(())
}

/// A measure product key whose members do not fit each other.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{}", self.message())]
pub(in crate::probability_certificate) enum CheckedKeyDefect {
    /// Measure control and accumulator differ.
    ControlAccumulator,
    /// Measure reward descriptor differs.
    RewardDescriptor,
}

impl CheckedKeyDefect {
    /// The defect as a fixed text.
    #[must_use]
    pub(in crate::probability_certificate) const fn message(self) -> &'static str {
        match self {
            Self::ControlAccumulator => "measure control and accumulator differ",
            Self::RewardDescriptor => "measure reward descriptor differs",
        }
    }
}

#[implements("FR-196-AC-6", "FR-196-AC-7")]
pub(in crate::probability_certificate) fn validate<B: ProbabilisticKeyBudget>(
    key: &MeasureProductKey<'_, '_, B>,
) -> Result<(), CheckedKeyDefect> {
    match (key.control, key.accumulator) {
        (MonitorState::Measure { .. }, Accumulator::Steps { .. } | Accumulator::Reward { .. })
        | (
            MonitorState::Fraction { .. },
            Accumulator::CountFraction { .. } | Accumulator::WeightedFraction { .. },
        ) => {}
        _ => return Err(CheckedKeyDefect::ControlAccumulator),
    }
    let weighted = matches!(
        key.accumulator,
        Accumulator::Reward { .. } | Accumulator::WeightedFraction { .. }
    );
    if weighted != key.reward.is_some() {
        return Err(CheckedKeyDefect::RewardDescriptor);
    }
    Ok(())
}

impl From<CheckedKeyDefect> for ModelKeyError {
    fn from(defect: CheckedKeyDefect) -> Self {
        Self::Unsupported(defect.message())
    }
}

/// A borrowed view supplies the checker's Encode implementation without a
/// second product type or a second copy of any native field.
pub(in crate::probability_certificate) struct Encoding<
    'a,
    'source,
    'budget,
    B: ProbabilisticKeyBudget,
> {
    pub(in crate::probability_certificate) source: &'a MeasureProductKey<'source, 'budget, B>,
}

impl<B: ProbabilisticKeyBudget> Encode for Encoding<'_, '_, '_, B> {
    #[implements("FR-196-AC-6", "FR-196-AC-7")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        let key = self.source;
        validate(key).map_err(|cause| Error::Serialize(cause.to_string()))?;
        writer.begin_array()?;
        writer.string("filament.probability-product-key/v1")?;
        match key.binding {
            Some(binding) => fsl_eval::simulation::model::encode_reference(binding, writer)?,
            None => writer.null()?,
        }
        writer.null()?;
        writer.null()?;
        writer.begin_array()?;
        writer.string("filament.simulation.state-key/v1")?;
        key.model.encode_into(writer)?;
        writer.end_array()?;
        writer.begin_array()?;
        match key.control {
            MonitorState::Measure { remaining, phase } => {
                writer.string("measure")?;
                integer(key, &Integer::from(remaining), writer)?;
                writer.string(match phase {
                    MeasurePhase::Inactive => "inactive",
                    MeasurePhase::Active => "active",
                    MeasurePhase::Complete => "complete",
                    MeasurePhase::Censored => "censored",
                    MeasurePhase::Unactivated => "unactivated",
                })?;
            }
            MonitorState::Fraction { remaining } => {
                writer.string("fraction")?;
                integer(key, &Integer::from(remaining), writer)?;
                writer.string(if remaining == 0 {
                    "complete"
                } else {
                    "collecting"
                })?;
            }
            MonitorState::Formula(_) | MonitorState::Deadline { .. } => {
                return Err(Error::Serialize("control is not a bounded measure".into()))
            }
        }
        writer.end_array()?;
        writer.begin_array()?;
        match key.accumulator {
            Accumulator::Steps {
                activated,
                amount: sum,
            } => {
                writer.string("steps")?;
                writer.bool(*activated)?;
                amount(key, sum, true, writer)?;
            }
            Accumulator::Reward {
                activated,
                amount: sum,
            } => {
                writer.string("reward")?;
                writer.bool(*activated)?;
                reward(key, writer)?;
                amount(key, sum, false, writer)?;
            }
            Accumulator::CountFraction {
                true_count,
                position_count,
            } => {
                writer.string("count-fraction")?;
                integer(key, &Integer::from(*true_count), writer)?;
                integer(key, &Integer::from(*position_count), writer)?;
            }
            Accumulator::WeightedFraction {
                true_sum,
                total_sum,
            } => {
                writer.string("weighted-fraction")?;
                reward(key, writer)?;
                rational(key, true_sum, writer)?;
                rational(key, total_sum, writer)?;
            }
        }
        writer.end_array()?;
        match key.pending {
            Some(pending) => pending.encode_into(writer)?,
            None => writer.null()?,
        }
        writer.end_array()
    }
}

#[implements("FR-196-AC-6", "FR-196-AC-7", "FR-196-AC-9")]
fn integer<B: ProbabilisticKeyBudget, S: Sink + ?Sized>(
    key: &MeasureProductKey<'_, '_, B>,
    value: &Integer,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    let text = key.budget.borrow_mut().integer_text(value, key.max_bytes)?;
    writer.string(&text)
}

fn rational<B: ProbabilisticKeyBudget, S: Sink + ?Sized>(
    key: &MeasureProductKey<'_, '_, B>,
    value: &Rational,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    writer.begin_array()?;
    integer(key, value.numerator(), writer)?;
    integer(key, value.denominator(), writer)?;
    writer.end_array()
}

fn amount<B: ProbabilisticKeyBudget, S: Sink + ?Sized>(
    key: &MeasureProductKey<'_, '_, B>,
    value: &Amount,
    steps: bool,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    match value {
        Amount::Exact(value) if steps => integer(key, value.numerator(), writer),
        Amount::Exact(value) => rational(key, value, writer),
        Amount::AboveBound | Amount::Censored => {
            writer.begin_array()?;
            writer.string(if matches!(value, Amount::AboveBound) {
                "above-bound"
            } else {
                "censored"
            })?;
            writer.end_array()
        }
    }
}

fn reward<B: ProbabilisticKeyBudget, S: Sink + ?Sized>(
    key: &MeasureProductKey<'_, '_, B>,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    let reward = key
        .reward
        .ok_or_else(|| Error::Serialize("reward descriptor required".into()))?;
    writer.begin_array()?;
    fsl_foundation::node_wire::encode_node_key(reward.model, writer)?;
    writer.string(reward.name.as_str())?;
    writer.end_array()?;
    fsl_foundation::scalar_wire::unit(reward.unit, writer, |value, writer| {
        integer(key, value, writer)
    })
}
