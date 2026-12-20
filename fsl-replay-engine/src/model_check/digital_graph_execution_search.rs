// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned discovery for the integer-clock graph.
use super::digital_graph_execution::{update_accounting, DigitalGraphExecutionRefusal};
use super::digital_state_graph::{DigitalGraphLimit, DigitalStateGraph};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::TimedSystem;
use fsl_replay_base::model_check::fingerprint::{
    fingerprint as compute_fingerprint, FingerprintOptions,
};
use fsl_replay_base::model_check::spill::{Resident, Scratch, SeenSet, SpillStorageError};
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};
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
    fingerprint: Option<FingerprintOptions>,
    ceiling: Option<u64>,
    timed: &TimedSystem<'_, '_>,
    (max_states, max_transitions): (u64, u64),
    ctx: &mut EvalContext<'_>,
    accounting: &mut Result<ItemAccounting, AccountingError>,
) -> Result<DigitalStateGraph, DigitalGraphExecutionRefusal> {
    if ceiling.is_none() && fingerprint.is_none() {
        return super::digital_state_graph::explore_digital_state_graph(
            timed,
            max_states,
            max_transitions,
            ctx,
        )
        .map_err(DigitalGraphExecutionRefusal::Graph);
    }
    update_accounting(accounting, |record| {
        if let Some(bytes) = ceiling {
            record.set_spill_memory_ceiling(bytes)?;
        }
        if let Some(options) = fingerprint {
            record.add_fingerprint_key_inputs(options.bits.get(), &options.seed.bytes(), 0)?;
        }
        Ok(())
    });
    if let Some(value) = ceiling {
        if !Resident::new(ceiling).fits(0) {
            return Err(DigitalGraphExecutionRefusal::SpillMemory(value));
        }
    }
    let mut seen = SeenSet::new();
    let mut scratch = None;
    let result = super::digital_state_graph::explore_digital_state_graph_with(
        timed,
        max_states,
        max_transitions,
        ctx,
        |key, index, fits| {
            let digest = fingerprint.map(|options| {
                update_accounting(accounting, |record| {
                    record.add_fingerprint_key_inputs(options.bits.get(), &options.seed.bytes(), 1)
                });
                compute_fingerprint(options, key.as_bytes())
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
        (Err(Stop::Storage(error)), _) | (_, Err(error)) => {
            Err(DigitalGraphExecutionRefusal::SpillStorage(error))
        }
        (Err(Stop::Graph(limit)), _) => Err(DigitalGraphExecutionRefusal::Graph(limit)),
        (Ok(graph), Ok(())) => Ok(graph),
    }
}
