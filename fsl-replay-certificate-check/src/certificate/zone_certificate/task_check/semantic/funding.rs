// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed access to the caller's one checker work count.

use ix_trace_rs::implements;

use crate::certificate::exact_ops::Route;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{TaskAutomatonRefusal, TaskProductPlanRefusal};

use super::super::super::super::task_product::TaskProductKeyRefusal;

/// The owning stage supplies work and reservation policy. Implementations
/// do not create a counter or replace its original cancellation or source ledger.
pub(in super::super) trait Funding {
    fn visit(&self) -> bool;
    fn retain(&self, bytes: usize) -> bool;
    fn poll(&self) -> bool;
    /// The caller's route bounds and storage, for exact arithmetic.
    fn route(&self) -> &dyn Route;
    /// Run one model evaluation `body` over the caller's context.
    fn with_context(&self, body: &mut dyn FnMut(&mut EvalContext<'_>));
}

/// Run one model evaluation over the caller's context and return its result.
pub(in super::super) fn eval<R>(
    funding: &dyn Funding,
    body: impl FnOnce(&mut EvalContext<'_>) -> R,
) -> R {
    let mut body = Some(body);
    let mut result = None;
    funding.with_context(&mut |ctx| {
        if let Some(body) = body.take() {
            result = Some(body(ctx));
        }
    });
    result.expect("the caller's context runs the evaluation once")
}

/// Semantic preparation stopped before producing an authoritative result.
#[derive(Debug)]
pub(in super::super) enum Stop {
    Work,
    Allocation,
    /// The route stopped an exact operation or a model evaluation.
    Kernel(filament_exact::Stop),
    /// State-key construction stopped with a portable canonical record.
    Stopped(fsl_foundation::stop_record::StopRecord),
    /// A source key primitive refused.
    SourceKey(fsl_eval::simulation::model::ModelKeyError),
    Automaton(TaskAutomatonRefusal),
    Plan(TaskProductPlanRefusal),
    Key(TaskProductKeyRefusal),
}

impl From<filament_exact::Stop> for Stop {
    fn from(value: filament_exact::Stop) -> Self {
        Self::Kernel(value)
    }
}

impl From<fsl_eval::simulation::model::ModelKeyError> for Stop {
    fn from(value: fsl_eval::simulation::model::ModelKeyError) -> Self {
        match value {
            fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => Self::Stopped(stop),
            other => Self::SourceKey(other),
        }
    }
}

impl From<fsl_eval::simulation::StateKeyError> for Stop {
    fn from(value: fsl_eval::simulation::StateKeyError) -> Self {
        match value {
            fsl_eval::simulation::StateKeyError::Encoding(error) => error.into(),
            fsl_eval::simulation::StateKeyError::Stopped(stop) => Self::Stopped(stop),
            fsl_eval::simulation::StateKeyError::NotAStop(stop) => Self::Kernel(stop.0),
        }
    }
}

impl From<TaskAutomatonRefusal> for Stop {
    fn from(value: TaskAutomatonRefusal) -> Self {
        Self::Automaton(value)
    }
}

impl From<TaskProductPlanRefusal> for Stop {
    fn from(value: TaskProductPlanRefusal) -> Self {
        Self::Plan(value)
    }
}

impl From<TaskProductKeyRefusal> for Stop {
    fn from(value: TaskProductKeyRefusal) -> Self {
        Self::Key(value)
    }
}

impl From<fsl_foundation::diagnostic::EncodingRefusal> for Stop {
    fn from(value: fsl_foundation::diagnostic::EncodingRefusal) -> Self {
        Self::Automaton(TaskAutomatonRefusal::Key(value))
    }
}

impl From<fsl_eval::simulation::model::CertificationRefusal> for Stop {
    fn from(value: fsl_eval::simulation::model::CertificationRefusal) -> Self {
        Self::Automaton(TaskAutomatonRefusal::Uncertified(value))
    }
}

pub(in super::super) type Checked<T> = Result<T, Stop>;

#[implements("FR-249-AC-8")]
pub(in super::super) fn spend(funding: &dyn Funding, units: usize) -> Checked<()> {
    for _ in 0..units {
        if !funding.visit() {
            return Err(Stop::Work);
        }
    }
    Ok(())
}

#[implements("FR-237-AC-16", "FR-249-AC-8")]
pub(in super::super) fn reserve<T>(
    funding: &dyn Funding,
    values: &mut Vec<T>,
    additional: usize,
) -> Checked<()> {
    spend(funding, additional)?;
    let needed = values
        .len()
        .checked_add(additional)
        .ok_or(Stop::Allocation)?;
    if needed > values.capacity() {
        let bytes = needed.checked_mul(size_of::<T>()).ok_or(Stop::Allocation)?;
        if !funding.retain(bytes) {
            return Err(Stop::Work);
        }
        values
            .try_reserve_exact(additional)
            .map_err(|_| Stop::Allocation)?;
    }
    Ok(())
}

pub(in super::super) fn push<T>(
    funding: &dyn Funding,
    values: &mut Vec<T>,
    value: T,
) -> Checked<()> {
    reserve(funding, values, 1)?;
    values.push(value);
    Ok(())
}

pub(in super::super) fn filled_with<T>(
    funding: &dyn Funding,
    count: usize,
    mut value: impl FnMut() -> T,
) -> Checked<Vec<T>> {
    let mut result = Vec::new();
    reserve(funding, &mut result, count)?;
    for _ in 0..count {
        spend(funding, 1)?;
        result.push(value());
    }
    Ok(result)
}

pub(in super::super) fn filled<T: Clone>(
    funding: &dyn Funding,
    count: usize,
    value: T,
) -> Checked<Vec<T>> {
    let mut result = Vec::new();
    reserve(funding, &mut result, count)?;
    for _ in 0..count {
        spend(funding, 1)?;
        result.push(value.clone());
    }
    Ok(result)
}

pub(in super::super) fn refs<'a, T>(funding: &dyn Funding, values: &'a [T]) -> Checked<Vec<&'a T>> {
    let mut result = Vec::new();
    reserve(funding, &mut result, values.len())?;
    for value in values {
        spend(funding, 1)?;
        result.push(value);
    }
    Ok(result)
}

pub(in super::super) fn map<T, U>(
    funding: &dyn Funding,
    values: &[T],
    map: impl Fn(&T) -> U,
) -> Checked<Vec<U>> {
    let mut result = Vec::new();
    reserve(funding, &mut result, values.len())?;
    for value in values {
        spend(funding, 1)?;
        result.push(map(value));
    }
    Ok(result)
}

#[implements("FR-237-AC-16", "FR-249-AC-8")]
pub(in super::super) fn text(
    funding: &dyn Funding,
    target: &mut String,
    value: &str,
) -> Checked<()> {
    spend(funding, value.len().saturating_add(1))?;
    let needed = target
        .len()
        .checked_add(value.len())
        .ok_or(Stop::Allocation)?;
    if needed > target.capacity() {
        if !funding.retain(needed) {
            return Err(Stop::Work);
        }
        target
            .try_reserve_exact(value.len())
            .map_err(|_| Stop::Allocation)?;
    }
    target.push_str(value);
    Ok(())
}

pub(in super::super) fn identity_work(
    funding: &dyn Funding,
    value: &filament_semantic_value::model_transition::ModelTransition,
) -> Checked<()> {
    spend(funding, 64)?;
    for _ in 0..6 {
        spend(funding, value.operation().len())?;
    }
    spend(funding, value.receiver().map_or(4, str::len))?;
    for argument in value.arguments() {
        spend(funding, argument.len().saturating_add(1))?;
    }
    Ok(())
}

/// Native transition cloning copies its stored strings once. Encoding work
/// belongs to the encoder, rather than to a scheduler's data copy.
#[implements("FR-277-AC-1")]
pub(in super::super) fn transition_clone_work(
    funding: &dyn Funding,
    value: &filament_semantic_value::model_transition::ModelTransition,
) -> Checked<()> {
    spend(funding, std::mem::size_of_val(value))?;
    spend(funding, value.operation().len())?;
    if let Some(receiver) = value.receiver() {
        spend(funding, receiver.len())?;
    }
    spend(funding, std::mem::size_of_val(value.arguments()))?;
    for argument in value.arguments() {
        spend(funding, argument.len())?;
    }
    Ok(())
}

pub(in super::super) fn control(
    funding: &dyn Funding,
    value: &fsl_eval::simulation::model::TaskControl,
) -> Checked<fsl_eval::simulation::model::TaskControl> {
    spend(
        funding,
        value.arrival_started.len().saturating_add(value.jobs.len()),
    )?;
    for job in &value.jobs {
        transition_clone_work(funding, &job.release)?;
    }
    Ok(fsl_eval::simulation::model::TaskControl {
        arrival_started: map(funding, &value.arrival_started, |started| *started)?,
        jobs: map(funding, &value.jobs, Clone::clone)?,
        mode: value.mode,
        missed: value.missed,
    })
}

/// Compare borrowed bytes while charging only the prefix actually examined.
#[implements("FR-237-AC-16")]
pub(super) fn compare_bytes(
    funding: &dyn Funding,
    left: &[u8],
    right: &[u8],
) -> Checked<std::cmp::Ordering> {
    for (left, right) in left.iter().zip(right) {
        spend(funding, 1)?;
        let order = left.cmp(right);
        if !order.is_eq() {
            return Ok(order);
        }
    }
    spend(funding, 1)?;
    Ok(left.len().cmp(&right.len()))
}

#[implements("FR-237-AC-16")]
pub(super) fn same_transition(
    funding: &dyn Funding,
    left: &filament_semantic_value::model_transition::ModelTransition,
    right: &filament_semantic_value::model_transition::ModelTransition,
) -> Checked<bool> {
    if !compare_bytes(
        funding,
        left.operation().as_bytes(),
        right.operation().as_bytes(),
    )?
    .is_eq()
    {
        return Ok(false);
    }
    spend(funding, 1)?;
    match (left.receiver(), right.receiver()) {
        (None, None) => {}
        (Some(left), Some(right)) => {
            if !compare_bytes(funding, left.as_bytes(), right.as_bytes())?.is_eq() {
                return Ok(false);
            }
        }
        (None, Some(_)) | (Some(_), None) => return Ok(false),
    }
    spend(funding, 1)?;
    if left.arguments().len() != right.arguments().len() {
        return Ok(false);
    }
    for (left, right) in left.arguments().iter().zip(right.arguments()) {
        spend(funding, 1)?;
        if !compare_bytes(funding, left.as_bytes(), right.as_bytes())?.is_eq() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Native control equality for a checker-owned memo. No certificate or
/// producer key participates in the lookup or establishes its authority.
pub(super) fn same_control(
    funding: &dyn Funding,
    left: &fsl_eval::simulation::model::TaskControl,
    right: &fsl_eval::simulation::model::TaskControl,
) -> Checked<bool> {
    spend(funding, 4)?;
    if left.mode != right.mode
        || left.missed != right.missed
        || left.arrival_started.len() != right.arrival_started.len()
        || left.jobs.len() != right.jobs.len()
    {
        return Ok(false);
    }
    for (left, right) in left.arrival_started.iter().zip(&right.arrival_started) {
        spend(funding, 1)?;
        if left != right {
            return Ok(false);
        }
    }
    for (left, right) in left.jobs.iter().zip(&right.jobs) {
        spend(funding, 4)?;
        if left.task_index != right.task_index
            || left.slot != right.slot
            || left.phase != right.phase
            || left.started != right.started
        {
            return Ok(false);
        }
    }
    for (left, right) in left.jobs.iter().zip(&right.jobs) {
        spend(funding, 1)?;
        if !same_transition(funding, &left.release, &right.release)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Private lookup fingerprint, never a state identity or a wire digest.
/// Collisions must still pass `same_control` before a memo result is reused.
pub(super) fn control_fingerprint(
    funding: &dyn Funding,
    control: &fsl_eval::simulation::model::TaskControl,
) -> Checked<u64> {
    use fsl_eval::simulation::model::{CriticalityMode, JobPhase};

    let mut hash = Fingerprint {
        funding,
        value: 0xcbf2_9ce4_8422_2325,
    };
    hash.count(control.arrival_started.len())?;
    for started in &control.arrival_started {
        hash.byte(u8::from(*started))?;
    }
    hash.byte(match control.mode {
        CriticalityMode::Lo => 0,
        CriticalityMode::Hi => 1,
    })?;
    hash.byte(u8::from(control.missed))?;
    hash.count(control.jobs.len())?;
    for job in &control.jobs {
        spend(funding, 1)?;
        hash.count(job.task_index)?;
        hash.number(job.slot)?;
        hash.byte(match job.phase {
            JobPhase::Pending => 0,
            JobPhase::Ready => 1,
            JobPhase::Running => 2,
        })?;
        hash.byte(u8::from(job.started))?;
        hash.field(job.release.operation().as_bytes())?;
        match job.release.receiver() {
            None => hash.byte(0)?,
            Some(receiver) => {
                hash.byte(1)?;
                hash.field(receiver.as_bytes())?;
            }
        }
        hash.count(job.release.arguments().len())?;
        for argument in job.release.arguments() {
            spend(funding, 1)?;
            hash.field(argument.as_bytes())?;
        }
    }
    Ok(hash.value)
}

/// Streaming FNV-1a with explicit length framing. No serialized key or
/// temporary byte vector is allocated to form this private lookup index.
struct Fingerprint<'f> {
    funding: &'f dyn Funding,
    value: u64,
}

impl Fingerprint<'_> {
    fn byte(&mut self, byte: u8) -> Checked<()> {
        // Admit both arithmetic operations before updating the fingerprint.
        spend(self.funding, 2)?;
        self.value ^= u64::from(byte);
        self.value = self.value.wrapping_mul(0x0000_0100_0000_01b3);
        Ok(())
    }

    fn number(&mut self, value: u64) -> Checked<()> {
        for byte in value.to_le_bytes() {
            self.byte(byte)?;
        }
        Ok(())
    }

    fn count(&mut self, value: usize) -> Checked<()> {
        spend(self.funding, 1)?;
        let value = u64::try_from(value).map_err(|_| TaskAutomatonRefusal::Layout)?;
        self.number(value)
    }

    fn field(&mut self, value: &[u8]) -> Checked<()> {
        self.count(value.len())?;
        for byte in value {
            self.byte(*byte)?;
        }
        Ok(())
    }
}

pub(in super::super) fn sort_owned<T>(
    funding: &dyn Funding,
    values: &mut [T],
    compare: impl Fn(&T, &T) -> Checked<std::cmp::Ordering>,
) -> Checked<()> {
    for start in 1..values.len() {
        spend(funding, 1)?;
        let mut at = start;
        while at > 0 {
            spend(funding, 1)?;
            if compare(&values[at - 1], &values[at])?.is_le() {
                break;
            }
            spend(funding, 1)?;
            values.swap(at - 1, at);
            at -= 1;
        }
    }
    Ok(())
}

/// Stable merge sort with a cancellation point before every comparison and
/// copied element; an exhausted caller stops the sort immediately.
pub(in super::super) fn sort<T: Copy>(
    funding: &dyn Funding,
    values: &mut Vec<T>,
    compare: impl Fn(&T, &T) -> std::cmp::Ordering,
) -> Checked<()> {
    let mut scratch = Vec::new();
    reserve(funding, &mut scratch, values.len())?;
    let mut width = 1_usize;
    while width < values.len() {
        spend(funding, 1)?;
        scratch.clear();
        let mut start = 0;
        while start < values.len() {
            spend(funding, 1)?;
            let middle = start.saturating_add(width).min(values.len());
            let end = middle.saturating_add(width).min(values.len());
            let (mut left, mut right) = (start, middle);
            while left < middle || right < end {
                spend(funding, 1)?;
                let take_left = if right == end {
                    true
                } else if left == middle {
                    false
                } else {
                    spend(funding, 1)?;
                    compare(&values[left], &values[right]).is_le()
                };
                if take_left {
                    scratch.push(values[left]);
                    left += 1;
                } else {
                    scratch.push(values[right]);
                    right += 1;
                }
            }
            start = end;
        }
        std::mem::swap(values, &mut scratch);
        width = width.checked_mul(2).unwrap_or(values.len());
    }
    Ok(())
}

/// Compare the original keys under the kernel's native equality.
#[implements("FR-226-AC-13", "FR-940-AC-67", "FR-940-AC-76")]
pub(in super::super) fn same_key(
    funding: &dyn Funding,
    left: &filament_exact::NodeKey,
    right: &filament_exact::NodeKey,
) -> Checked<bool> {
    if !funding.poll() {
        return Err(Stop::Work);
    }
    Ok(left == right)
}

#[cfg(test)]
mod key_tests;
