// SPDX-License-Identifier: AGPL-3.0-or-later
//! Joint native histories and request-owned original evidence at fixed O.

#[cfg(test)]
mod preparation_tests;

mod activation;
mod admission;
mod bindings;
mod closure;
mod compensation;
mod control;
mod diagnostics;

pub use diagnostics::{LoadBufferingDiagnostics, OwnedDiagnosticStream};
#[cfg(feature = "test-support")]
mod dispatch_test;
mod driver;
mod encoding;
mod entry;
mod fold;
mod frame;
mod key;
mod lifecycle;
mod native;
mod operation;
mod origins;
mod package;
mod point_preparation;
mod producer;
mod provenance;
mod queue;
mod range;
mod receive;
mod recommendation;
mod record;
mod retained;
mod roles;
mod send;
mod send_history;
mod shared_cell;
mod source;
mod start;
mod summary;
mod topology;
mod transfer;
mod values;
#[cfg(feature = "test-support")]
pub(crate) use dispatch_test::funded_clause;
mod witness;

#[cfg(test)]
mod source_tests;

#[cfg(test)]
mod native_points_tests;

#[cfg(test)]
mod over_domain_tests;

#[cfg(test)]
mod keyed_successor_tests;

#[cfg(test)]
mod footprint_tests;

#[cfg(test)]
mod observation_closure_tests;

#[cfg(test)]
mod effective_copy_work_tests;

#[cfg(test)]
mod first_initial_tests;

#[cfg(test)]
mod domain_fold_tests;

#[cfg(test)]
mod environment_queries_tests;

#[cfg(test)]
mod formed_seed_tests;

#[cfg(test)]
mod constructor_preparation_tests;

#[cfg(test)]
mod role_reference_tests;
