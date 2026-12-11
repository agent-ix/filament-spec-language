// SPDX-License-Identifier: AGPL-3.0-or-later
//! Facade for EN-6 zone checking, implemented by `fsl-engine-zone`.

pub(crate) use fsl_engine_zone::zone_check::dbm;
pub use fsl_engine_zone::zone_check::manifest;
pub(crate) use fsl_engine_zone::zone_check::state_graph_certificate;
pub use fsl_engine_zone::zone_check::{
    canonical_symbolic_state, check_free_delay_refinement, check_task_product,
    check_task_product_with_cancel, check_timed_model, check_timed_refinement,
    concretise_timed_state_graph_path, decide_timed_state_graph,
    decide_timed_state_graph_with_constraint, explore_task_symbolic, explore_timed_state_graph,
    no_release_task_product_certificate, read_back_unchanged, read_back_unchanged_with_source,
    scale_constants, task_product_certificate, Bound, Dbm, DbmError, ScaledConstants, SymbolicEdge,
    SymbolicGraph, SymbolicIdentity, SymbolicStop, SymbolicVertex, TaskCertificateRefusal,
    TaskProductSearchFrontier, TaskProductSearchLimits, TaskProductSearchOutcome,
    TaskProductSearchRefusal, TaskProductSearchRefutation, TaskProductSearchStop,
    TimedLivenessHalf, TimedLivenessOutcome, TimedRefinementOutcome, TimedRefinementRefusal,
    TimedRefinementRequest, TimedRefinementStop, TimedRefinementUndecided, TimedSafetyOutcome,
    TimedStateGraph, TimedStateGraphDecision, TimedStateGraphEdge, TimedStateGraphNode,
    TimedStateGraphUndefined, ZoneCheckItem, ZoneCheckLimit, ZoneCheckLimits, ZoneCheckOutcome,
    ZoneCheckRefusal, ZoneCheckRequest, ZoneReduction, ZoneStats, ZoneStop, ZoneUndecided,
};
pub(crate) use fsl_engine_zone::zone_check::{
    check_timed_refinement_retaining_systems, TimedRefinementRun,
};
