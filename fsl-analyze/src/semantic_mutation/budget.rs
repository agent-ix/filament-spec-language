// SPDX-License-Identifier: AGPL-3.0-or-later

use fsl_engine_mutation::WORKER_STACK_BYTES;
use fsl_eval::execution::PrepareLimits;
use ix_trace_rs::implements;

use super::{
    BoundedCampaign, CampaignRefusal, CampaignResources, CampaignStop, CampaignWork,
};

/// One additional bounded stack for the serialized parent-cancellation relay.
pub(super) const CANCEL_RELAY_STACK_BYTES: usize = WORKER_STACK_BYTES;

pub(super) struct Admission {
    pub(super) rows: usize,
    pub(super) window: usize,
    pub(super) possible: usize,
}

#[implements("FR-1075-AC-1", "FR-1075-AC-2")]
pub(super) fn admit(
    request: &BoundedCampaign<'_>,
    resources: &CampaignResources<'_>,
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

    Ok(Admission {
        rows,
        window,
        possible,
    })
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
