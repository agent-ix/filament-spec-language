// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned discovery for the integer-clock graph.
use super::{accounting, graph_limit_refusal, model_refusal, Run};
use crate::analyze::{EngineReport, Refusal};
use crate::model_check::refusal::ModelCheckRefusal;
use filament_exact::Cancel;
use fsl_engine_kernel::model_check::{
    fingerprint::fingerprint,
    graph::admit_spill,
    spill::{Scratch, SeenSet, SpillStorageError},
};
use fsl_eval::simulation::model::TimedSystem;
use fsl_replay::outcome::accounting::{AccountingError, FingerprintAccounting, ItemAccounting};
use fsl_replay::{
    DigitalGraphLimit, DigitalStateGraph, IncompleteCause, InconclusiveCause, ModelCheckLimit,
    TerminalValue,
};
use ix_trace_rs::implements;

enum Stop {
    Graph(DigitalGraphLimit),
    Storage(SpillStorageError),
}

impl From<DigitalGraphLimit> for Stop {
    fn from(value: DigitalGraphLimit) -> Self {
        Self::Graph(value)
    }
}

#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35", "FR-621-AC-37")]
pub(super) fn explore(
    read: &Run<'_, '_>,
    timed: &TimedSystem<'_, '_>,
    (max_states, max_transitions): (u64, u64),
    cancel: &Cancel,
    accounting: &mut Result<ItemAccounting, AccountingError>,
) -> Result<DigitalStateGraph, Box<EngineReport>> {
    let search = read.limits.effective_model_check_search();
    let ceiling = search.spill_memory_ceiling_bytes;
    if ceiling.is_none() && search.fingerprint.is_none() {
        return fsl_replay::explore_digital_state_graph(timed, max_states, max_transitions, cancel)
            .map_err(|limit| Box::new(graph_limit_refusal(limit, cancel)));
    }
    if let Err(value) = admit_spill(ceiling, search.fingerprint, Some(accounting)) {
        return Err(Box::new(EngineReport::Refused(Refusal::Incomplete(
            IncompleteCause::LimitReached {
                limit: ModelCheckLimit::SpillMemoryBytes,
                value,
                required: None,
            },
        ))));
    }
    accounting::update(accounting, |record| {
        if let Some(bytes) = ceiling {
            record.set_spill_memory_ceiling(bytes)?;
        }
        if let Some(options) = search.fingerprint {
            record.add_fingerprint_key_inputs(options.bits.get(), &options.seed.bytes(), 0)?;
        }
        Ok(())
    });
    let mut seen = SeenSet::new();
    let mut scratch = None;
    let result = fsl_replay::explore_digital_state_graph_with(
        timed,
        max_states,
        max_transitions,
        cancel,
        |key, index, fits| {
            let digest = search.fingerprint.map(|options| {
                accounting::update(accounting, |record| {
                    record.add_fingerprint_key_inputs(options.bits.get(), &options.seed.bytes(), 1)
                });
                fingerprint(options, key.as_bytes())
            });
            let identity = digest.as_deref().unwrap_or_else(|| key.as_bytes());
            let existing = seen.get(identity).map_err(Stop::Storage)?;
            if existing.is_none() && fits {
                seen.insert(identity, index, ceiling, &mut scratch)
                    .map_err(Stop::Storage)?;
            }
            Ok::<_, Stop>(existing)
        },
    );
    let close = seen
        .close()
        .and(scratch.as_mut().map_or(Ok(()), Scratch::remove));
    match (result, close) {
        (Err(Stop::Storage(error)), _) | (_, Err(error)) => Err(Box::new(EngineReport::Refused(
            model_refusal(ModelCheckRefusal::SpillStorage(error)),
        ))),
        (Err(Stop::Graph(limit)), _) => Err(Box::new(graph_limit_refusal(limit, cancel))),
        (Ok(graph), Ok(())) => Ok(graph),
    }
}

/// A reproduced refutation remains decisive. A clean inexact graph cannot
/// establish an exhaustive proof, even if it contains example paths.
#[implements("FR-126-AC-33")]
pub(super) fn settle_clean(
    report: &mut EngineReport,
    read: &Run<'_, '_>,
    accounting: &Result<ItemAccounting, AccountingError>,
) {
    let (EngineReport::StateGraph(graph), Some(options), Ok(record)) = (
        report,
        read.limits.effective_model_check_search().fingerprint,
        accounting,
    ) else {
        return;
    };
    let Some(counts) = record.fingerprint() else {
        return;
    };
    if matches!(graph.record.value, TerminalValue::Proved { .. }) {
        graph.record.value =
            TerminalValue::Inconclusive(InconclusiveCause::FingerprintCollisionBound {
                fingerprint_bits: options.bits.get(),
                fingerprint_seed: options.seed.bytes(),
                fingerprint_key_inputs: FingerprintAccounting::key_inputs(counts),
            });
        graph.record.label = fsl_replay::ResultLabel::Inconclusive;
        graph.record.basis = fsl_replay::SettlementBasis::Unsettled;
        graph.record.truth = fsl_replay::Truth::Pending;
        graph.evidence = None;
    }
}
