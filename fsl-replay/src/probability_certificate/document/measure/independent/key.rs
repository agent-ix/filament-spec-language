// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent encoding of the native, borrowed eight-member product source.

use filament_exact::{Integer, Rational};
use fsl_eval::probabilistic::key::MeasureProductKey;
use fsl_eval::probabilistic::{Accumulator, Amount, MeasurePhase, MonitorState};
use quire_canonical::{Encode, Error, Sink, Writer};
use ix_trace_rs::implements;

#[implements("FR-196-AC-6", "FR-196-AC-7")]
pub(in crate::probability_certificate) fn validate(
    key: &MeasureProductKey<'_, '_>,
) -> Result<(), &'static str> {
    match (key.control, key.accumulator) {
        (MonitorState::Measure { .. }, Accumulator::Steps { .. } | Accumulator::Reward { .. })
        | (
            MonitorState::Fraction { .. },
            Accumulator::CountFraction { .. } | Accumulator::WeightedFraction { .. },
        ) => {}
        _ => return Err("measure control and accumulator differ"),
    }
    let weighted = matches!(
        key.accumulator,
        Accumulator::Reward { .. } | Accumulator::WeightedFraction { .. }
    );
    if weighted != key.reward.is_some() {
        return Err("measure reward descriptor differs");
    }
    Ok(())
}

/// A borrowed view supplies the checker's Encode implementation without a
/// second product type or a second copy of any native field.
pub(in crate::probability_certificate) struct Encoding<'a, 'source, 'budget> {
    pub(in crate::probability_certificate) source: &'a MeasureProductKey<'source, 'budget>,
}

impl Encode for Encoding<'_, '_, '_> {
    #[implements("FR-196-AC-6", "FR-196-AC-7")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        let key = self.source;
        validate(key).map_err(|cause| Error::Serialize(cause.into()))?;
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

fn integer<S: Sink + ?Sized>(
    key: &MeasureProductKey<'_, '_>,
    value: &Integer,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    let mut budget = key.budget.borrow_mut();
    budget
        .integer(value)
        .map_err(|_| Error::ReservationDenied { requested: 0 })?;
    fsl_foundation::scalar_wire::integer(value, key.max_bytes, Some(&mut **budget), writer)
}

fn rational<S: Sink + ?Sized>(
    key: &MeasureProductKey<'_, '_>,
    value: &Rational,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    writer.begin_array()?;
    integer(key, value.numerator(), writer)?;
    integer(key, value.denominator(), writer)?;
    writer.end_array()
}

fn amount<S: Sink + ?Sized>(
    key: &MeasureProductKey<'_, '_>,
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

fn reward<S: Sink + ?Sized>(
    key: &MeasureProductKey<'_, '_>,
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
