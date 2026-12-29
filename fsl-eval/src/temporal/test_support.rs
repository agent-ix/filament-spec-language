// SPDX-License-Identifier: AGPL-3.0-or-later
//! Opt-in capacity counters for isolated temporal journal tests.

use std::cell::Cell;

/// Tape journal capacities observed by one test-support thread.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct TapeCapacityProfile {
    /// High-water sum of tape undo capacities, including nested inverse-swap
    /// buffers, using each vector's `capacity * size_of::<element>()`.
    pub residual_mark_capacity_bytes: u64,
    /// Current live tape undo capacity, with the same byte formula.
    pub current_residual_mark_capacity_bytes: u64,
    /// High-water capacity of simultaneously live tape permutation scratch.
    pub scratch_capacity_bytes: u64,
}

#[derive(Clone, Copy, Debug, Default)]
struct ProfileState {
    profile: TapeCapacityProfile,
    enabled: bool,
}

thread_local! {
    static PROFILE: Cell<ProfileState> = const { Cell::new(ProfileState {
        profile: TapeCapacityProfile {
            residual_mark_capacity_bytes: 0,
            current_residual_mark_capacity_bytes: 0,
            scratch_capacity_bytes: 0,
        },
        enabled: false,
    }) };
}

/// Reset and enable tape capacity profiling on the current test thread.
#[doc(hidden)]
pub fn reset_capacity_profile() {
    PROFILE.with(|state| {
        state.set(ProfileState {
            enabled: true,
            ..ProfileState::default()
        })
    });
}

/// Disable capacity profiling without changing temporal behavior.
#[doc(hidden)]
pub fn disable_capacity_profile() {
    PROFILE.with(|state| {
        let mut current = state.get();
        current.enabled = false;
        state.set(current);
    });
}

/// Return the high-water profile for the current test thread.
#[doc(hidden)]
pub fn capacity_profile() -> TapeCapacityProfile {
    PROFILE.with(|state| state.get().profile)
}

/// Adjust live journal capacity after a reservation, rollback or drop.
#[doc(hidden)]
pub fn adjust_live_residual_mark_capacity(old_bytes: usize, new_bytes: usize) {
    PROFILE.with(|state| {
        let mut current = state.get();
        if !current.enabled {
            return;
        }
        let live = if new_bytes >= old_bytes {
            current
                .profile
                .current_residual_mark_capacity_bytes
                .checked_add(u64::try_from(new_bytes - old_bytes).unwrap_or(u64::MAX))
                .expect("profiled tape capacity does not overflow")
        } else {
            current
                .profile
                .current_residual_mark_capacity_bytes
                .checked_sub(u64::try_from(old_bytes - new_bytes).unwrap_or(u64::MAX))
                .expect("profiled tape capacity is released exactly once")
        };
        current.profile.current_residual_mark_capacity_bytes = live;
        current.profile.residual_mark_capacity_bytes = current
            .profile
            .residual_mark_capacity_bytes
            .max(current.profile.current_residual_mark_capacity_bytes);
        state.set(current);
    });
}

/// Record an overlapping-scratch capacity at its allocation site.
#[doc(hidden)]
pub fn record_scratch_capacity(bytes: usize) {
    PROFILE.with(|state| {
        let mut current = state.get();
        if !current.enabled {
            return;
        }
        current.profile.scratch_capacity_bytes = current
            .profile
            .scratch_capacity_bytes
            .max(u64::try_from(bytes).unwrap_or(u64::MAX));
        state.set(current);
    });
}
