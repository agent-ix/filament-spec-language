// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-174, FR-176, FR-177, FR-178 (ADR-023 HC-1, HC-2, HC-4, PA-4; ADR-011
//! §6.1 layer 5): the self-composition product of a hyper clause's subjects,
//! the witness-set product of a forall-exists safety clause and the projected
//! product of a projection-aligned one, which `fsl-engine-explicit`'s EN-1
//! explores and the layer-6 checkers (FR-163, FR-183) expand with the same
//! code (ADR-018 LA-2).
//!
//! [`HyperProduct`] is a FR-101 [`TransitionSystem`](crate::simulation::TransitionSystem)
//! whose state is a tuple of component model states with the state of the
//! generalized Büchi automaton of the negated body. The clause's `holds`
//! atoms and `μ_U` are read through the seams [`HyperLetters`] and
//! [`StepMatch`], the callers' seam to the one clause evaluator (FR-107).
//! [`WitnessProduct`] is the same for HP-3: its state is a tuple of universal
//! component states with the set of existential tuples still matched.
//! [`ProjectedProduct`] is the same for HP-6: its state is a tuple of component
//! states with the state of the body's safety monitor, and a skipped step moves
//! one component alone (FR-178).
//!
//! A [`HyperProduct`] over a clause whose copies of one model can be swapped
//! also offers the symmetry reduction of that swap (FR-174, ADR-023 CS-2): the
//! canonical form of a state is the least member of its orbit.

mod checked;
mod closed;
mod copy_swap;
mod finite;
mod joint;
mod product;
mod projected;
mod seam;
mod step_value;
mod witness;

use std::cmp::Ordering;

/// Stable in-place merge sort that checks the route while partitioning,
/// comparing, and moving values.
pub(crate) fn pollable_sort_by<T, E>(
    values: &mut [T],
    mut compare: impl FnMut(&T, &T) -> Result<Ordering, E>,
    mut poll: impl FnMut() -> Result<(), E>,
) -> Result<(), E> {
    fn reverse<T, E>(
        values: &mut [T],
        mut first: usize,
        mut last: usize,
        poll: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<(), E> {
        while first < last {
            last -= 1;
            if first >= last {
                break;
            }
            poll()?;
            values.swap(first, last);
            first += 1;
        }
        Ok(())
    }

    fn merge<T, E>(
        values: &mut [T],
        first: usize,
        middle: usize,
        last: usize,
        compare: &mut impl FnMut(&T, &T) -> Result<Ordering, E>,
        poll: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<(), E> {
        if first == middle || middle == last {
            return Ok(());
        }
        if last - first == 2 {
            poll()?;
            if compare(&values[middle], &values[first])?.is_lt() {
                values.swap(first, middle);
            }
            return Ok(());
        }

        let (first_cut, second_cut) = if middle - first > last - middle {
            let first_cut = first + (middle - first) / 2;
            let mut low = middle;
            let mut high = last;
            while low < high {
                poll()?;
                let candidate = low + (high - low) / 2;
                if compare(&values[candidate], &values[first_cut])?.is_lt() {
                    low = candidate + 1;
                } else {
                    high = candidate;
                }
            }
            (first_cut, low)
        } else {
            let second_cut = middle + (last - middle) / 2;
            let mut low = first;
            let mut high = middle;
            while low < high {
                poll()?;
                let candidate = low + (high - low) / 2;
                if !compare(&values[second_cut], &values[candidate])?.is_lt() {
                    low = candidate + 1;
                } else {
                    high = candidate;
                }
            }
            (low, second_cut)
        };

        let new_middle = first_cut + (second_cut - middle);
        reverse(values, first_cut, middle, poll)?;
        reverse(values, middle, second_cut, poll)?;
        reverse(values, first_cut, second_cut, poll)?;
        merge(values, first, first_cut, new_middle, compare, poll)?;
        merge(values, new_middle, second_cut, last, compare, poll)
    }

    fn sort<T, E>(
        values: &mut [T],
        first: usize,
        last: usize,
        compare: &mut impl FnMut(&T, &T) -> Result<Ordering, E>,
        poll: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<(), E> {
        if last - first < 2 {
            return Ok(());
        }
        poll()?;
        let middle = first + (last - first) / 2;
        sort(values, first, middle, compare, poll)?;
        sort(values, middle, last, compare, poll)?;
        merge(values, first, middle, last, compare, poll)
    }

    let len = values.len();
    sort(values, 0, len, &mut compare, &mut poll)
}

pub use crate::simulation::model::CheckedHyperLetters;
pub use checked::{has_existential_match, has_universal_match, CheckedStepMatch};
#[cfg(feature = "test-support")]
pub use closed::shortest_undefined;
pub use closed::{
    closed_executions, closed_state_key, horizon, judge_closed_tuple, match_closed_step,
    search_partner, ClosedExecution, ClosedInputs, ClosedLocus, ClosedStep, ClosedStop,
    ClosedUndefined, ClosedVerdict, PartnerSearch, Tuples,
};
pub use copy_swap::{copy_population, copy_symmetry, CopySwapInputs};
pub use finite::{
    evaluate_finite_hyper, replays_finite_refutation, FiniteFalseTuple, FiniteHyperOutcome,
    FinitePopulationError, FiniteQuantifier, FiniteTrace, FiniteTraceClosure,
    FiniteTracePopulation, FiniteTupleOutcome,
};
pub use joint::cartesian;
pub use product::{
    BodySense, ComponentStep, HyperFinding, HyperInputs, HyperKey, HyperProduct, HyperProductHalt,
    HyperReconstruction, HyperReconstructionError, HyperState, HyperTransition, Property,
};
pub use projected::{ProjectedInputs, ProjectedProduct};
pub use seam::{
    HyperLetters, HyperSlot, MatchIncomplete, MatchPart, MatchReading, ParameterBinding, StepLabel,
    StepMatch,
};
pub(crate) use step_value::{decode, slot_value, SlotFailure};
pub use witness::{Partner, PartnerStep, WitnessInputs, WitnessMember, WitnessProduct, WitnessSet};
