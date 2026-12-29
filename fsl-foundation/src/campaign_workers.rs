// SPDX-License-Identifier: AGPL-3.0-or-later
//! Worker reuse and ordinal placement for caller-admitted campaign windows.

use rayon::prelude::*;

/// Configured stack per campaign worker, accounted for by the caller.
pub const WORKER_STACK_BYTES: usize = 1024 * 1024;

/// A campaign-owned pool for independent proposals. The caller admits each
/// window, accounts for worker stacks and settles outcomes in request order.
pub struct WorkerTeam(Option<rayon::ThreadPool>);

impl WorkerTeam {
    /// Start the workers once. A width of one or less runs inline.
    ///
    /// # Errors
    /// Returns the pool builder's error if the requested workers cannot start.
    pub fn new(workers: usize) -> Result<Self, rayon::ThreadPoolBuildError> {
        if workers <= 1 {
            return Ok(Self(None));
        }
        rayon::ThreadPoolBuilder::new()
            .num_threads(workers)
            .stack_size(WORKER_STACK_BYTES)
            .build()
            .map(|pool| Self(Some(pool)))
    }

    /// Fill an already reserved window with one outcome per slot. Worker
    /// completion order may vary. Each outcome stays at its input ordinal.
    pub fn fill<T: Send>(&self, window: &mut [T], evaluate: impl Fn(usize) -> T + Send + Sync) {
        if let Some(pool) = &self.0 {
            pool.install(|| {
                window.par_iter_mut().enumerate().for_each(|(index, slot)| {
                    *slot = evaluate(index);
                });
            });
        } else {
            for (index, slot) in window.iter_mut().enumerate() {
                *slot = evaluate(index);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::WorkerTeam;

    #[test]
    fn fills_each_ordinal_and_runs_width_one_inline() {
        let caller = std::thread::current().id();
        for width in [1, 2] {
            let team = WorkerTeam::new(width).unwrap();
            let mut slots = [None; 17];
            team.fill(&mut slots, |ordinal| {
                Some((ordinal, std::thread::current().id() == caller))
            });
            assert_eq!(
                slots,
                core::array::from_fn(|ordinal| Some((ordinal, width == 1)))
            );
        }
    }
}
