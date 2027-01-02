// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical input for EN-1's opt-in FR-126 fingerprint search.

use filament_canonical::{CanonicalValue, Encode, Error, Sink, Writer};
use fsl_eval::simulation::StateKey;
use fsl_replay_base::model_check::fingerprint::{FingerprintOptions, FingerprintWriter};
use ix_trace_rs::implements;
use tl_mltl::discrete::{
    HistoryTransform, LiveOccurrence, LivePastMemory, LivePhase, PreviousRegion,
};

use super::ProductKey;
use super::Property;

/// Hash the model key and complete reached remainder through the canonical
/// writer. The prepared program and binding scope are fixed by the C2 run.
#[implements("FR-126-AC-33")]
pub(super) fn digest(
    options: FingerprintOptions,
    model_key: &StateKey,
    property: &Property,
    max_bytes: u64,
) -> Result<[u8; 16], Error> {
    let model = ProductKey::<CanonicalValue, Remainder<'_>>::read_model_value(
        model_key.as_bytes(),
        max_bytes,
    )?;
    let mut sink = FingerprintWriter::new(options);
    ProductKey::write_canonical_with_model_value(
        &mut sink,
        &model,
        Remainder(property),
        max_bytes,
    )?;
    Ok(sink.finish())
}

struct Remainder<'a>(&'a Property);

impl Encode for Remainder<'_> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.begin_array()?;
        let Property::After(state) = self.0 else {
            writer.string("undefined")?;
            return writer.end_array();
        };
        let view = state.proof_view();
        if !view.correlations.is_empty() {
            return Err(Error::Internal {
                invariant: "a C4 liveness remainder has known cells",
            });
        }
        writer.string("after")?;
        writer.string(match view.phase {
            LivePhase::Origin => "origin",
            LivePhase::Waiting => "waiting",
            LivePhase::Active => "active",
        })?;
        writer.begin_array()?;
        for assertion in view.assertions {
            writer.begin_array()?;
            write_occurrence(writer, assertion.occurrence)?;
            writer.string(&assertion.interval.start.to_string())?;
            write_optional_u64(writer, assertion.interval.end)?;
            if let Some(owner) = assertion.history {
                writer.begin_array()?;
                write_occurrence(writer, owner.past)?;
                writer.integer(i128::from(owner.operand))?;
                writer.end_array()?;
            } else {
                writer.null()?;
            }
            writer.end_array()?;
        }
        writer.end_array()?;
        writer.begin_array()?;
        for (occurrence, memory) in view.history {
            writer.begin_array()?;
            write_occurrence(writer, *occurrence)?;
            write_memory(writer, memory)?;
            writer.end_array()?;
        }
        writer.end_array()?;
        writer.begin_array()?;
        for &accepting in view.accepting {
            writer.bool(accepting)?;
        }
        writer.end_array()?;
        writer.end_array()
    }
}

fn write_occurrence<S: Sink + ?Sized>(
    writer: &mut Writer<'_, S>,
    occurrence: LiveOccurrence,
) -> Result<(), Error> {
    writer.begin_array()?;
    writer.string(&occurrence.source.to_string())?;
    writer.bool(occurrence.positive)?;
    writer.end_array()
}

fn write_optional_u64<S: Sink + ?Sized>(
    writer: &mut Writer<'_, S>,
    value: Option<u64>,
) -> Result<(), Error> {
    match value {
        Some(value) => writer.string(&value.to_string()),
        None => writer.null(),
    }
}

fn write_optional_bool<S: Sink + ?Sized>(
    writer: &mut Writer<'_, S>,
    value: Option<bool>,
) -> Result<(), Error> {
    match value {
        Some(value) => writer.bool(value),
        None => writer.null(),
    }
}

fn write_previous<S: Sink + ?Sized>(
    writer: &mut Writer<'_, S>,
    region: PreviousRegion,
) -> Result<(), Error> {
    writer.begin_array()?;
    writer.bool(region.present)?;
    writer.bool(region.any)?;
    writer.bool(region.all)?;
    writer.end_array()
}

fn write_memory<S: Sink + ?Sized>(
    writer: &mut Writer<'_, S>,
    memory: &LivePastMemory,
) -> Result<(), Error> {
    writer.begin_array()?;
    match memory {
        LivePastMemory::Previous {
            current,
            previous,
            origin,
        } => {
            writer.string("previous")?;
            write_previous(writer, *current)?;
            write_previous(writer, *previous)?;
            write_optional_bool(writer, *origin)?;
        }
        LivePastMemory::Latest { age } => {
            writer.string("latest")?;
            write_optional_u64(writer, *age)?;
        }
        LivePastMemory::Window { bands, tail } => {
            writer.string("window")?;
            writer.begin_array()?;
            for band in bands {
                writer.begin_array()?;
                writer.string(&band.youngest.to_string())?;
                writer.string(&band.oldest.to_string())?;
                writer.string(match band.transform {
                    HistoryTransform::Carry => "carry",
                    HistoryTransform::Reject => "reject",
                    HistoryTransform::Witness => "witness",
                })?;
                if let Some([left, right]) = band.operands {
                    writer.begin_array()?;
                    writer.bool(left)?;
                    writer.bool(right)?;
                    writer.end_array()?;
                } else {
                    writer.null()?;
                }
                writer.end_array()?;
            }
            writer.end_array()?;
            write_optional_bool(writer, *tail)?;
        }
    }
    writer.end_array()
}
