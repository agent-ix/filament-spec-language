// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent evaluation of checked finite-hyper bodies.

mod admission;
mod bare_cursor;
mod hyper;
pub(crate) use hyper::{evaluate_hyper_atom, evaluate_hyper_match_condition};
mod carried_sum;
mod collections;
mod composite;
mod driver;
mod entry;
mod frames;
mod maps;
mod model;
mod ordering;
mod scalar;
mod slot_admission;
mod stop;
pub(super) use stop::membership_stop;
mod text;
mod union;
mod values;

pub(super) use entry::evaluate;

#[cfg(test)]
mod tests;
