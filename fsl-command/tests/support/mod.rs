// SPDX-License-Identifier: AGPL-3.0-or-later
//! The root integration support the `it_run` and `it_export` binaries share.
//! Each file is the one the root binaries load, so the helpers have one
//! source; none holds a `#[test]`.
#![allow(
    dead_code,
    unused_imports,
    reason = "each binary uses the part of the shared support its modules need"
)]

#[path = "../../../tests/support/canonical_reference.rs"]
pub mod canonical_reference;
#[path = "../../../examples/config-version/spine_corpus.rs"]
pub mod config_version_spine;
#[path = "../../../tests/support/front_end.rs"]
pub mod front_end;
#[path = "../../../fsl-semantics/tests/support/abstraction.rs"]
pub(crate) mod probabilistic_model;
#[path = "../../../tests/support/refinement_cas.rs"]
pub mod refinement_cas;
#[path = "../../../tests/support/replay_model.rs"]
mod replay_model;
#[path = "../../../tests/support/replay_source_documents.rs"]
pub(crate) mod replay_source_documents;
#[path = "../../../tests/support/route_result.rs"]
pub mod route_result;
#[path = "../../../tests/support/spine_model.rs"]
pub mod spine_model;

pub(crate) use replay_model::{
    replay_model_graph, replay_model_graph_from_package, replay_model_packages, replay_model_trace,
    replay_model_trace_with_temporal_selections, replay_with_model_input,
};
