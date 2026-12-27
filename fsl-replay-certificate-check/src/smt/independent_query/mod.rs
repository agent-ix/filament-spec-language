// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned SMT query reconstruction (FR-1051, FR-315).

mod admission;
mod authored_induction;
mod expression;
mod layout;
mod monitor;
mod normal;
mod query;
mod refinement;
mod relation;
mod script;

#[cfg(feature = "test-support")]
pub(crate) use authored_induction::encode_exact_authored_queries;
pub(crate) use authored_induction::{
    encode_authored_queries, AuthoredQueries, AuthoredQueryFailure,
};
pub(crate) use query::encode_smt_query;
pub(crate) use refinement::encode_refinement_query;

#[cfg(test)]
mod tests;
