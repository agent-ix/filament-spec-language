// SPDX-License-Identifier: AGPL-3.0-or-later
//! The workload counters (feature `counters`, off by default): what an
//! axis's input makes the engines do, counted at the public seams so that a
//! change to a generator cannot silently change the workload a benchmark
//! times.
//!
//! The qualified core forbids a mutable global (FR-284), so the counters are
//! not incremented inside `fsl-eval`. They are read where a public seam
//! shows them:
//!
//! - [`fingerprint`] drives a breadth-first search over a
//!   [`ModelSystem`] through its [`TransitionSystem`] seam:
//!   `expansions` is the calls of `successors`, `edges` and
//!   `generated_candidates` are the successor tuples it returned, `states`
//!   the distinct canonical keys and `canonical_encodes` the calls of
//!   `ModelSystem::state_key`.
//! - `atom_evaluations` is the `holds` atoms the bench's own
//!   [`FieldLetters`](crate::mc::FieldLetters) evaluated in a `check_model`
//!   run.
//!
//! A candidate an expansion generates and a contract rejects is not visible
//! at the seam, so `generated_candidates` equals `edges` until the engine
//! reports it. A counter an axis cannot observe is zero.
//!
//! These counters fingerprint the generator, not the engine run a bench
//! times. `expansions`, `edges`, `generated_candidates`, `canonical_encodes`
//! and `states` come from the bench's own search over the plain model, so
//! they do not move when an engine change makes the engine expand, encode or
//! generate less, and they cannot show that improvement. For `mc/liveness`
//! at 2x2 the search counts 4 states and 8 edges while `check_model` explores
//! 12 product states and 28 edges. A before and after of engine work needs
//! the engine to report it.

use std::collections::{BTreeSet, VecDeque};

use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::TransitionSystem;

use crate::mc::{AxisError, Work};
use crate::world::World;

/// Run one replay request while counting calls to the source parser at the
/// replay spine boundary.
///
/// The counter is owned by this call and passed into the feature-gated replay
/// entry point. It counts parser invocations, not the benchmark fixture's
/// setup parses.
pub fn replay_with_parse_calls(
    request: fsl_replay::ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: fsl_replay::ReplayLimits,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> (
    Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal>,
    u64,
) {
    let (result, source_parse_calls, _) =
        replay_with_all_parse_calls(request, packages, limits, output_owner);
    (result, source_parse_calls)
}

/// Run replay while counting both source parses and package document parses.
pub fn replay_with_all_parse_calls(
    request: fsl_replay::ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: fsl_replay::ReplayLimits,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> (
    Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal>,
    u64,
    u64,
) {
    replay_with_decoded_parse_calls(
        fsl_replay::decode_replay_request(request, limits),
        packages,
        limits,
        output_owner,
    )
}

/// Count parses in replay execution after the request decode phase.
pub fn replay_with_decoded_parse_calls(
    request: Result<fsl_replay::ReplayRequest, fsl_replay::ReplayRequestRefusal>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: fsl_replay::ReplayLimits,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> (
    Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal>,
    u64,
    u64,
) {
    let mut counts = fsl_replay::ParseCounts::default();
    let value_limits = request
        .as_ref()
        .map(|request| request.value_limits())
        .unwrap_or(crate::world::AMPLE);
    let bounds = crate::route::bounds(value_limits);
    let mut context = crate::route::root(&bounds);
    let storage = crate::route::builder();
    let result = fsl_replay::replay(fsl_replay::ReplayJob {
        parse_counts: Some(&mut counts),
        ..fsl_replay::ReplayJob::new(
            request,
            packages,
            limits,
            &mut context,
            output_owner,
            &storage,
        )
    });
    (result, counts.source, counts.packages)
}

/// The counted workload of one axis input.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Counters {
    /// Distinct states.
    pub states: u64,
    /// Edges: successor tuples returned over all expansions.
    pub edges: u64,
    /// Candidate successors the system generated and handed back.
    pub generated_candidates: u64,
    /// Canonical state-key encodings.
    pub canonical_encodes: u64,
    /// `holds` atoms evaluated.
    pub atom_evaluations: u64,
    /// States expanded.
    pub expansions: u64,
}

impl Counters {
    /// The counters of an engine's own [`Work`]: states and edges only.
    pub fn of_work(work: Work) -> Self {
        Self {
            states: work.states,
            edges: work.edges,
            ..Self::default()
        }
    }
}

fn fail(detail: impl std::fmt::Debug) -> AxisError {
    AxisError(format!("fingerprint: {detail:?}"))
}

/// The counters of the full reachable graph of `world`'s model system, with
/// `atom_evaluations` carried from the run that read the letters.
///
/// # Errors
///
/// [`AxisError`] when the system does not admit, an expansion stops or a key
/// has no encoding.
pub fn fingerprint(world: &World, atom_evaluations: u64) -> Result<Counters, AxisError> {
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let mut context = crate::route::root(&bounds);
    let system = ModelSystem::new(world.simulation(), &mut context).map_err(fail)?;
    let mut counters = Counters {
        atom_evaluations,
        ..Counters::default()
    };
    let mut seen = BTreeSet::new();
    let mut pending = VecDeque::new();
    for state in system.try_initial(&mut context).map_err(fail)? {
        visit(
            &system,
            state,
            &mut context,
            &mut seen,
            &mut pending,
            &mut counters,
        )?;
    }
    while let Some(state) = pending.pop_front() {
        let expansion = system.successors(&state, &mut context).map_err(fail)?;
        counters.expansions += 1;
        let returned = u64::try_from(expansion.successors.len()).unwrap_or(u64::MAX);
        counters.edges += returned;
        counters.generated_candidates += returned;
        for (_, next) in expansion.successors {
            visit(
                &system,
                next,
                &mut context,
                &mut seen,
                &mut pending,
                &mut counters,
            )?;
        }
    }
    Ok(counters)
}

/// Encode `state`; queue it when its key is new.
fn visit(
    system: &ModelSystem<'_>,
    state: ModelSimState,
    context: &fsl_eval::context::EvalContext<'_>,
    seen: &mut BTreeSet<Vec<u8>>,
    pending: &mut VecDeque<ModelSimState>,
    counters: &mut Counters,
) -> Result<(), AxisError> {
    let (bytes, _) = system
        .state_key(
            &state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            context,
        )
        .map_err(fail)?;
    counters.canonical_encodes += 1;
    if seen.insert(bytes) {
        counters.states += 1;
        pending.push_back(state);
    }
    Ok(())
}
