// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent producer reads from original hybrid declarations.

mod captures;
mod class;
mod definedness;
mod expression;
mod flow;
mod interval;
mod polynomial;
mod probe;
mod reader;
mod resources;
mod source;
mod structure;
mod temporal;

#[cfg(test)]
mod test_support;

pub(crate) use class::polynomial_class_gap;
pub(crate) use reader::Reader;
pub(crate) use resources::{Deadlines, Resources, Stop};
