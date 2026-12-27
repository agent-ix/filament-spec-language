// SPDX-License-Identifier: AGPL-3.0-or-later

use core::mem::size_of;

use filament_exact::StorageLease;
use fsl_engine_mutation::{Cell, WORKER_STACK_BYTES};
use fsl_eval::execution::PrepareLimits;
use ix_trace_rs::implements;

use super::{
    BoundedCampaign, CampaignRefusal, CampaignResources, CampaignStop, CampaignWork, MutantReport,
};

/// One additional bounded stack for the serialized parent-cancellation relay.
pub(super) const CANCEL_RELAY_STACK_BYTES: usize = WORKER_STACK_BYTES;

pub(super) struct Admission {
    pub(super) rows: usize,
    pub(super) window: usize,
    pub(super) possible: usize,
    pub(super) report: StorageLease,
    pub(super) scratch: StorageLease,
    pub(super) provider_scratch: Option<StorageLease>,
}

#[implements("FR-1075-AC-1", "FR-1075-AC-2")]
pub(super) fn admit(
    request: &BoundedCampaign<'_>,
    resources: &CampaignResources<'_>,
    accelerated: bool,
) -> Result<Admission, CampaignRefusal> {
    let limits = &resources.limits;
    let rows = request
        .domain
        .rows()
        .filter(|rows| *rows <= limits.rows)
        .ok_or(CampaignRefusal::Domain)?;
    if resources.workers == 0
        || resources.workers > limits.worker_limit
        || limits.window_rows == 0
        || request.mutants.len() > limits.mutants
        || request.fixed.len() > limits.fixed_rows
    {
        return Err(CampaignRefusal::Shape);
    }
    if !request
        .mutants
        .windows(2)
        .all(|pair| pair[0].id < pair[1].id)
    {
        return Err(CampaignRefusal::MutantOrder);
    }
    if request.fixed.last().is_some_and(|row| row.ordinal >= rows)
        || !request
            .fixed
            .windows(2)
            .all(|pair| pair[0].ordinal < pair[1].ordinal)
    {
        return Err(CampaignRefusal::FixedScope);
    }
    let window = limits.window_rows.min(rows);
    let possible = request
        .mutants
        .len()
        .checked_add(1)
        .and_then(|subjects| subjects.checked_mul(rows))
        .ok_or(CampaignRefusal::Allocation)?;

    let call = limits.call.bytes().ok_or(CampaignRefusal::Allocation)?;
    // Two observations per witness, up to six retained witnesses and one
    // stop record for a mutant; one more stop may be retained for the original.
    let per_report = checked_sum([
        native_bytes::<MutantReport<'_>>(1)?,
        checked_scale(call, 13)?,
    ])?;
    let report = checked_sum([checked_scale(per_report, request.mutants.len())?, call])?;
    // Retained outcome allocations remain covered after their call exits.
    // This reservation is the same at every execution width.
    let scratch = scratch_bytes(rows, window, call, limits.worker_limit)?;
    let report = resources
        .storage
        .reserve(report)
        .map_err(CampaignRefusal::Storage)?;
    let scratch = resources
        .storage
        .reserve(scratch)
        .map_err(CampaignRefusal::Storage)?;
    let provider_scratch = if accelerated {
        native_bytes::<u32>(window)
            .ok()
            .and_then(|bytes| bytes.checked_mul(2))
            .and_then(|bytes| resources.storage.reserve(bytes).ok())
    } else {
        None
    };
    Ok(Admission {
        rows,
        window,
        possible,
        report,
        scratch,
        provider_scratch,
    })
}

fn scratch_bytes(
    rows: usize,
    window: usize,
    call: u64,
    worker_limit: usize,
) -> Result<u64, CampaignRefusal> {
    checked_sum([
        native_bytes::<super::assess::Observation>(rows)?,
        native_bytes::<Option<Cell>>(window)?,
        checked_scale(call, window)?,
        call,
        native_bytes::<u8>(
            WORKER_STACK_BYTES
                .checked_mul(worker_limit)
                .ok_or(CampaignRefusal::Allocation)?,
        )?,
        native_bytes::<u8>(CANCEL_RELAY_STACK_BYTES)?,
    ])
}

fn native_bytes<T>(count: usize) -> Result<u64, CampaignRefusal> {
    checked_scale(
        u64::try_from(size_of::<T>()).map_err(|_| CampaignRefusal::Allocation)?,
        count,
    )
}

fn checked_scale(bytes: u64, count: usize) -> Result<u64, CampaignRefusal> {
    bytes
        .checked_mul(u64::try_from(count).map_err(|_| CampaignRefusal::Allocation)?)
        .ok_or(CampaignRefusal::Allocation)
}

fn checked_sum<const N: usize>(parts: [u64; N]) -> Result<u64, CampaignRefusal> {
    parts.into_iter().try_fold(0_u64, |sum, bytes| {
        sum.checked_add(bytes).ok_or(CampaignRefusal::Allocation)
    })
}

#[cfg(test)]
mod tests {
    use filament_exact::{StorageBudget, StorageClass};
    use fsl_engine_mutation::{Cell, WORKER_STACK_BYTES};
    use ix_trace_rs::trace;

    use super::{scratch_bytes, CANCEL_RELAY_STACK_BYTES};

    #[test]
    #[trace("FR-1075-AC-1")]
    fn scratch_admission_reserves_one_bounded_cancellation_relay_stack() {
        let rows = 17;
        let window = 4;
        let call = 128;
        let workers = 4;
        let admitted = scratch_bytes(rows, window, call, workers).unwrap();
        assert_eq!(CANCEL_RELAY_STACK_BYTES, WORKER_STACK_BYTES);

        let old_stack_bytes = u64::try_from(WORKER_STACK_BYTES * workers).unwrap();
        let relay_bytes = u64::try_from(CANCEL_RELAY_STACK_BYTES).unwrap();
        let base = u64::try_from(std::mem::size_of::<super::super::assess::Observation>() * rows)
            .unwrap()
            + u64::try_from(std::mem::size_of::<Option<Cell>>() * window).unwrap()
            + call * u64::try_from(window).unwrap()
            + call
            + old_stack_bytes;
        assert_eq!(admitted, base + relay_bytes);
        let relay_included = StorageBudget::new(StorageClass::Retained, admitted);
        assert!(relay_included.reserve(admitted).is_ok());
        let relay_excluded = StorageBudget::new(StorageClass::Retained, base);
        assert!(relay_excluded.reserve(base).is_ok());
        let required_with_relay = StorageBudget::new(StorageClass::Retained, base);
        assert!(required_with_relay.reserve(admitted).is_err());
    }
}

pub(super) fn buffer<T>(capacity: usize) -> Result<Vec<T>, CampaignRefusal> {
    let mut buffer = Vec::new();
    buffer
        .try_reserve_exact(capacity)
        .map_err(|_| CampaignRefusal::Allocation)?;
    Ok(buffer)
}

pub(super) struct WorkBudget {
    limits: super::CampaignLimits,
    compile_left: u64,
    provider_compile_left: u64,
    pub(super) work: CampaignWork,
}

impl WorkBudget {
    pub(super) fn new(limits: super::CampaignLimits, possible: usize) -> Self {
        Self {
            limits,
            compile_left: limits.compile_steps,
            provider_compile_left: limits.compile_steps,
            work: CampaignWork {
                possible,
                ..CampaignWork::default()
            },
        }
    }

    #[implements("FR-1075-AC-1", "FR-1075-AC-2")]
    pub(super) fn prepare(
        &mut self,
        original_resident: bool,
    ) -> Result<PrepareLimits, CampaignStop> {
        let ceiling = self.limits.prepare;
        let resident = if original_resident {
            ceiling.code_bytes
        } else {
            0
        };
        if ceiling.code_bytes > self.limits.code_bytes.saturating_sub(resident) {
            return Err(CampaignStop::CodeBytes);
        }
        self.compile_left = self
            .compile_left
            .checked_sub(ceiling.compile_steps)
            .ok_or(CampaignStop::CompileSteps)?;
        self.work.preparations += 1;
        Ok(ceiling)
    }

    #[implements("FR-1075-AC-1", "FR-1075-AC-2")]
    pub(super) fn provider_prepare(&mut self, original_resident: bool) -> Option<PrepareLimits> {
        let ceiling = self.limits.prepare;
        let resident = if original_resident {
            ceiling.code_bytes
        } else {
            0
        };
        if ceiling.code_bytes > self.limits.code_bytes.saturating_sub(resident) {
            return None;
        }
        self.provider_compile_left = self
            .provider_compile_left
            .checked_sub(ceiling.compile_steps)?;
        self.work.provider_preparations += 1;
        Some(ceiling)
    }

    pub(super) fn window(&mut self, requested: usize) -> Result<usize, CampaignStop> {
        let proposals = self.limits.proposals.saturating_sub(self.work.admitted);
        let native = self
            .limits
            .native_calls
            .saturating_sub(self.work.native_calls);
        if proposals == 0 {
            return Err(CampaignStop::ProposalCalls);
        }
        if native == 0 {
            return Err(CampaignStop::NativeCalls);
        }
        let count = requested.min(proposals).min(native);
        self.work.admitted += count;
        Ok(count)
    }

    pub(super) fn replay_pair(&mut self) -> Result<(), CampaignStop> {
        if self
            .limits
            .native_calls
            .saturating_sub(self.work.native_calls)
            < 2
        {
            return Err(CampaignStop::NativeCalls);
        }
        self.work.native_calls += 2;
        Ok(())
    }

    pub(super) fn native_call(&mut self) -> Result<(), CampaignStop> {
        if self
            .limits
            .native_calls
            .saturating_sub(self.work.native_calls)
            == 0
        {
            return Err(CampaignStop::NativeCalls);
        }
        self.work.native_calls += 1;
        Ok(())
    }
}
