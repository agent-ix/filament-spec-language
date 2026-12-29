// SPDX-License-Identifier: AGPL-3.0-or-later
//! The model-check, sampling and key-encoding axes: the input generators
//! and the one function that runs each axis once.
//!
//! | Axis | Generator | Run | Size knob |
//! | --- | --- | --- | --- |
//! | `mc/state_graph` | [`ring_state_graph`] | [`run_state_graph`] | objects `n`, values `k` (`k^n` states) |
//! | `mc/safety` | [`ring_safety`] | [`run_safety`] | objects `n`, values `k` |
//! | `mc/liveness` | [`ring_liveness`] | [`run_liveness`] | objects `n`, values `k` |
//! | `mc/frame_candidates` | [`wide`] | [`run_frame_candidates`] | fields `m`, range `r` (`(r+1)^m` candidates) |
//! | `mc/observation` | [`observation`] | [`run_observation`] | unrelated records `R` |
//! | `reach/workers` | [`protocol`] | [`run_reach`] | parallel branches `b`, workers |
//! | `key/encode` | [`keys`] | [`run_encode`] | objects `n`, fields `f` |
//! | `en4/sample` | [`service`] | [`run_sample`] | indifference in ten-thousandths and workers |
//!
//! Every generator builds its [`World`] through the layers' public API. A
//! refusal of a generated unit is a defect of the generator and is returned
//! as an [`AxisError`], so each axis's smallest-size test fails before
//! benchmark time. The runs never read the clock: the criterion benches and
//! the probe time them.

use std::cell::Cell;

use std::collections::BTreeSet;
use std::num::NonZeroUsize;

use fsl_cst::ParserContext;
use ix_trace_rs::implements;

use filament_checked::model::temporal::FormulaNodeId;
use filament_semantic_value::selection::DefinitionRef;
use fsl_analyze::model_check::{
    check_model, check_state_graph, FingerprintBits, FingerprintOptions, FingerprintSeed,
    ModelCheckRequest, StateGraphItem, StateGraphRequest,
};
use fsl_analyze::statistical::{check_statistical, StatisticalRequest};
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{
    AtomStop, ModelInstance, ModelLetters, ProtocolSubject, RoleBinding,
};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::protocol::{ProtocolSystem, ResolvedMemory, Sc};
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::temporal::AtomReading;
use fsl_replay::statistical::{StatisticalLimits, StatisticalMethod, StatisticalOutcome};
use fsl_replay::{ModelCheckItem, ModelCheckLimits, ModelCheckOutcome};

type Reads = Result<
    BTreeSet<fsl_semantics::model::footprint::SymbolicLocation>,
    fsl_semantics::model::footprint::FootprintDerivationError,
>;

use crate::world::{Model, Operation, World, WorldError, BOOLEAN};

/// Solved assignments and their enumerated reference forms, measured per expansion.
pub mod frame_candidates;

/// Why an axis did not run: the generator and a layer disagree.
#[derive(Debug)]
pub struct AxisError(pub String);

impl std::fmt::Display for AxisError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.0)
    }
}

impl std::error::Error for AxisError {}

impl From<WorldError> for AxisError {
    fn from(error: WorldError) -> Self {
        Self(error.0)
    }
}

fn fail(stage: &str, detail: impl std::fmt::Debug) -> AxisError {
    AxisError(format!("{stage}: {detail:?}"))
}

/// What one run of an axis did, in the engine's own counts. A count an axis
/// has no meaning for is zero.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Work {
    /// Distinct states the engine created.
    pub states: u64,
    /// Edges the engine explored.
    pub edges: u64,
    /// Samples the statistical engine counted.
    pub samples: u64,
    /// Bytes of one encoded state key, for `key/encode`.
    pub key_bytes: u64,
    /// Canonical-key occurrences fingerprinted, including repeats.
    pub fingerprint_key_inputs: u64,
    /// EN-1 bytes charged for retained state keys and monitor metadata.
    pub stored_state_bytes: u64,
}

/// `value` as the count type the engines report.
fn count(value: usize) -> u64 {
    u64::try_from(value).unwrap_or(u64::MAX)
}

fn ints(name: &str, high: usize) -> Vec<(String, i64, i64)> {
    vec![(name.to_owned(), 0, i64::try_from(high).unwrap_or(i64::MAX))]
}

fn operation(name: &str, modifies: &[&str]) -> Operation {
    Operation {
        name: name.to_owned(),
        parameters: Vec::new(),
        modifies: modifies.iter().map(|field| (*field).to_owned()).collect(),
    }
}

fn keyed(
    prefix: &str,
    count: usize,
    fields: &[(String, i64)],
) -> Vec<(String, Vec<(String, i64)>)> {
    (0..count)
        .map(|index| (format!("{prefix}{index}"), fields.to_vec()))
        .collect()
}

/// A declaration for a unit that declares nothing else.
const NOOP: &str = "function Noop using v(): Boolean pure { true }\n";

const T0: &str = "profile t0 = \"filament.temporal.infinite-trace/v1\";\n";

/// `objects` objects `c0 ..` of one `Cell` type, each holding `v: Int[0,
/// values-1]` that its one operation `step` advances modulo `values`: the
/// reachable graph is the `values^objects` product of independent rings.
/// `declarations` follow the contract; `symmetric` declares the population
/// symmetric.
pub fn ring(objects: usize, values: usize, symmetric: bool, declarations: &str) -> Model {
    let top = values.saturating_sub(1);
    Model {
        package: "bench/ring".to_owned(),
        object: "Cell".to_owned(),
        population: "cells".to_owned(),
        symmetric,
        integers: ints("Level", top),
        fields: vec![("v".to_owned(), "ix://bench/ring/Level".to_owned())],
        operations: vec![operation("step", &["v"])],
        profiles: T0.to_owned(),
        body: format!(
            "post Step using v on M::Cell::step {{ \
             (pre(self.v) < {top} and self.v = pre(self.v) + 1) or \
             (pre(self.v) = {top} and self.v = 0) }}\n{declarations}"
        ),
        objects: keyed("c", objects, &[("v".to_owned(), 0)]),
        unrelated: 0,
    }
}

/// A reader of one integer field of the object under an instance's key: the
/// letters of the model-check axes. It counts every atom it evaluates.
pub struct FieldLetters {
    population: filament_checked::key::DeclarationKey,
    field: filament_checked::key::DeclarationKey,
    holds: fn(i64) -> bool,
    evaluations: Cell<u64>,
}

impl FieldLetters {
    /// Letters reading `field` of `object` in `world` through `holds`.
    pub fn new(world: &World, object: &str, field: &str, holds: fn(i64) -> bool) -> Self {
        Self {
            population: world.population.clone(),
            field: world.key(&format!("{object}/{field}")),
            holds,
            evaluations: Cell::new(0),
        }
    }

    /// The atoms evaluated so far.
    pub fn evaluations(&self) -> u64 {
        self.evaluations.get()
    }
}

fn unobserved() -> AtomStop {
    AtomStop::Fault(filament_semantic_value::catalog::InternalFault::new(
        "fsl-bench",
        "the-letters-read-an-integer-field",
    ))
}

impl ModelLetters for FieldLetters {
    fn atom(
        &self,
        _atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        self.evaluations.set(self.evaluations.get() + 1);
        let value = state
            .state()
            .populations
            .get(&self.population)
            .and_then(|objects| objects.get(instance.key.as_str()))
            .and_then(|object| object.fields.get(&self.field));
        match value {
            Some(value) if let filament_exact::Value::Integer(integer) = value.as_ref() => {
                let text = fsl_foundation::scalar_wire::integer_text(
                    integer,
                    u64::MAX,
                    ctx.bounds(),
                    ctx.builder(),
                )?;
                let integer: i64 = text.parse().map_err(|_| unobserved())?;
                Ok(if (self.holds)(integer) {
                    AtomReading::True
                } else {
                    AtomReading::False
                })
            }
            _ => Err(unobserved()),
        }
    }

    fn activation(
        &self,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        Err(unobserved())
    }

    fn activation_reads(&self, _ctx: &EvalContext<'_>) -> Reads {
        Ok(BTreeSet::new())
    }

    fn reads(&self, _atom: FormulaNodeId, _ctx: &EvalContext<'_>) -> Reads {
        Ok(BTreeSet::new())
    }
}

/// The ring with the state-graph claim `Wraps`: the last value is reachable.
///
/// # Errors
///
/// [`AxisError`] when a layer refuses the generated unit.
#[implements("NFR-141-AC-10")]
pub fn ring_state_graph(
    objects: usize,
    values: usize,
    symmetric: bool,
    parser: &ParserContext,
) -> Result<World, AxisError> {
    let top = values.saturating_sub(1);
    let claim = format!("possible Wraps using v over (c: M::Cell) {{ c.v = {top} }}\n");
    Ok(World::build_with_context(
        &ring(objects, values, symmetric, &claim),
        parser,
    )?)
}

/// `mc/state_graph`: FR-167 `check_state_graph` over the ring, with a
/// symmetry group over every object when `symmetric`. The phase 0 walks are
/// off, so the run is the exploration.
///
/// # Errors
///
/// [`AxisError`] when the run does not complete the graph.
pub fn run_state_graph(world: &World, symmetric: bool) -> Result<Work, AxisError> {
    run_state_graph_subject(world, symmetric, world.subject())
}

fn run_state_graph_subject(
    world: &World,
    symmetric: bool,
    subject: fsl_eval::model_subject::ModelSubject<'_>,
) -> Result<Work, AxisError> {
    let claim = world
        .package
        .checked()
        .state_graph_claims()
        // `ring_state_graph` builds exactly one `Wraps` claim, so use the
        // model's first checked claim instead of selecting it by wire text.
        .first()
        .ok_or_else(|| fail("claim", "Wraps is not checked"))?;
    let mut reductions = fsl_route::reductions::Reductions::default();
    if symmetric {
        let keys: Vec<String> = world
            .universes
            .iter()
            .flat_map(|universe| universe.keys.clone())
            .collect();
        reductions
            .symmetry
            .push(fsl_route::reductions::SymmetryDeclaration {
                population: world.population.clone(),
                classes: vec![keys],
            });
    }
    let limits = ModelCheckLimits {
        witness_samples: 0,
        ..ModelCheckLimits::default()
    };
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let mut context = crate::route::root(&bounds);
    let run = check_state_graph(
        StateGraphRequest {
            subject,
            temporal_clock_selections: Vec::new(),
            items: vec![StateGraphItem::new(claim)],
            reductions,
            deadlock_freedom: false,
            max_depth: None,
            limits,
            workers: 1,
            seed: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            retained: None,
        },
        &mut context,
    )
    .map_err(|refusal| fail("check_state_graph", refusal))?;
    if !run.graph.open.is_empty() {
        return Err(fail(
            "check_state_graph",
            "the graph was not fully expanded",
        ));
    }
    Ok(Work {
        states: run.graph.stats.nodes,
        edges: run.graph.stats.edges,
        ..Work::default()
    })
}

/// The ring with the safety clause `Bounded` over `c`.
///
/// # Errors
///
/// [`AxisError`] when a layer refuses the generated unit.
#[implements("NFR-141-AC-10")]
pub fn ring_safety(
    objects: usize,
    values: usize,
    parser: &ParserContext,
) -> Result<World, AxisError> {
    let top = values.saturating_sub(1);
    let clause = format!(
        "temporal Bounded using t0 over (c: M::Cell) clock \"model-steps\" on origin \
         {{ always holds(c.v <= {top}) }}\n"
    );
    Ok(World::build_with_context(
        &ring(objects, values, false, &clause),
        parser,
    )?)
}

/// What a `check_model` run returns, as counts and the atoms evaluated.
fn model_work(outcome: &ModelCheckOutcome, atoms: u64) -> Result<(Work, u64), AxisError> {
    match outcome {
        ModelCheckOutcome::Holds { stats, .. } => Ok((
            Work {
                states: stats.product_states,
                edges: stats.product_edges,
                ..Work::default()
            },
            atoms,
        )),
        ModelCheckOutcome::FingerprintComplete {
            fingerprint_key_inputs,
            stats,
            ..
        } => Ok((
            Work {
                states: stats.product_states,
                edges: stats.product_edges,
                fingerprint_key_inputs: *fingerprint_key_inputs,
                ..Work::default()
            },
            atoms,
        )),
        other => Err(fail("check_model", other)),
    }
}

fn check_item(world: &World, item: ModelCheckItem<'_>) -> Result<ModelCheckOutcome, AxisError> {
    check_item_with_fingerprint(world, item, None)
}

fn check_item_with_fingerprint(
    world: &World,
    item: ModelCheckItem<'_>,
    fingerprint: Option<FingerprintOptions>,
) -> Result<ModelCheckOutcome, AxisError> {
    check_item_with_options(world, item, fingerprint, None)
}

fn check_item_with_options(
    world: &World,
    item: ModelCheckItem<'_>,
    fingerprint: Option<FingerprintOptions>,
    spill_memory_ceiling_bytes: Option<u64>,
) -> Result<ModelCheckOutcome, AxisError> {
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let mut context = crate::route::root(&bounds);
    check_model(
        ModelCheckRequest {
            workers: 1,
            temporal_clock_selections: &[],
            subject: world.subject(),
            item,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            fingerprint,
            spill_memory_ceiling_bytes,
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut context,
    )
    .map_err(|refusal| fail("check_model", refusal))
}

fn first_clause(
    world: &World,
) -> Result<&filament_checked::model::temporal::CheckedTemporalClause, AxisError> {
    world
        .package
        .checked()
        .temporal_clauses()
        .first()
        .map(|node| node.clause())
        .ok_or_else(|| fail("clause", "the unit declares no temporal clause"))
}

/// `mc/safety`: `check_model` of the invariant clause `Bounded`, or, with
/// `deadlock`, of the deadlock-freedom item, over the ring. Returns the work
/// and the atoms evaluated.
///
/// # Errors
///
/// [`AxisError`] when the item is not decided `Holds`.
pub fn run_safety(world: &World, deadlock: bool) -> Result<(Work, u64), AxisError> {
    if deadlock {
        let outcome = check_item(world, ModelCheckItem::DeadlockFreedom)?;
        return model_work(&outcome, 0);
    }
    let clause = first_clause(world)?;
    let letters = FieldLetters::new(world, "Cell", "v", |value| value >= 0);
    let outcome = check_item(
        world,
        ModelCheckItem::Clause {
            clause,
            letters: &letters,
        },
    )?;
    model_work(&outcome, letters.evaluations())
}

/// `mc/safety_fingerprint64`: the same safety work with 64-bit seeded state
/// identities, recording the key-input count for the collision bound.
pub fn run_safety_fingerprint64(world: &World) -> Result<(Work, u64), AxisError> {
    let clause = first_clause(world)?;
    let letters = FieldLetters::new(world, "Cell", "v", |value| value >= 0);
    let seed = FingerprintSeed::from_hex(&"11".repeat(32)).expect("fixed seed is valid");
    let outcome = check_item_with_fingerprint(
        world,
        ModelCheckItem::Clause {
            clause,
            letters: &letters,
        },
        Some(FingerprintOptions {
            bits: FingerprintBits::Bits64,
            seed,
        }),
    )?;
    model_work(&outcome, letters.evaluations())
}

/// `mc/safety_spill`: the same safety request with the shared spill backend
/// forced by a small resident frontier and seen-set ceiling.
pub fn run_safety_spill(world: &World, fingerprinted: bool) -> Result<(Work, u64), AxisError> {
    let clause = first_clause(world)?;
    let letters = FieldLetters::new(world, "Cell", "v", |value| value >= 0);
    let fingerprint = fingerprinted.then(|| FingerprintOptions {
        bits: FingerprintBits::Bits64,
        seed: FingerprintSeed::from_hex(&"11".repeat(32)).expect("fixed seed is valid"),
    });
    let outcome = check_item_with_options(
        world,
        ModelCheckItem::Clause {
            clause,
            letters: &letters,
        },
        fingerprint,
        Some(1024),
    )?;
    model_work(&outcome, letters.evaluations())
}

/// The ring with the weak-fair liveness clause `Returns`.
///
/// # Errors
///
/// [`AxisError`] when a layer refuses the generated unit.
#[implements("NFR-141-AC-10")]
pub fn ring_liveness(
    objects: usize,
    values: usize,
    parser: &ParserContext,
) -> Result<World, AxisError> {
    let clause = "temporal Returns using t0 over (c: M::Cell) clock \"model-steps\" on origin \
         { fair weak each M::Cell::step; always eventually holds(c.v = 0) }\n";
    Ok(World::build_with_context(
        &ring(objects, values, false, clause),
        parser,
    )?)
}

/// `mc/liveness`: `check_model` of `always eventually` under weak fairness
/// over the ring. Returns the work and the atoms evaluated.
///
/// # Errors
///
/// [`AxisError`] when the clause is not decided `Holds`.
pub fn run_liveness(world: &World) -> Result<(Work, u64), AxisError> {
    let clause = first_clause(world)?;
    let letters = FieldLetters::new(world, "Cell", "v", |value| value == 0);
    let outcome = check_item(
        world,
        ModelCheckItem::Clause {
            clause,
            letters: &letters,
        },
    )?;
    model_work(&outcome, letters.evaluations())
}

/// Run the exact named safety or liveness ring axis with the engine probe
/// attached, returning the ordinary axis work and probe snapshot.
#[cfg(feature = "handoff-allocation")]
#[ix_trace_rs::string_edge]
pub fn run_named_probe(
    axis: &str,
    objects: usize,
    values: usize,
    parser: &ParserContext,
) -> Result<
    (
        Work,
        u64,
        fsl_engine_explicit::model_check::ModelCheckProbeSnapshot,
    ),
    AxisError,
> {
    let result = run_named_probe_with_certificate_bytes(axis, objects, values, parser)?;
    Ok((result.work, result.atom_evaluations, result.snapshot))
}

/// Run the named safety or liveness workload through the original engine path
/// and retain its exact existing certificate bytes alongside handoff metrics.
#[cfg(feature = "handoff-allocation")]
#[ix_trace_rs::string_edge]
pub fn run_named_probe_with_certificate_bytes(
    axis: &str,
    objects: usize,
    values: usize,
    parser: &ParserContext,
) -> Result<NamedProbeResult, AxisError> {
    let world = match axis {
        "safety" => ring_safety(objects, values, parser)?,
        "liveness" => ring_liveness(objects, values, parser)?,
        _ => return Err(fail("named probe axis", axis)),
    };
    let (outcome, atoms, snapshot) = run_named_probe_world(&world, axis)?;
    let (work, _) = model_work(&outcome, atoms)?;
    let fsl_replay::ModelCheckOutcome::Holds { certificate, .. } = &outcome else {
        return Err(fail("named proof artifact outcome", &outcome));
    };
    let certificate_bytes = match certificate {
        fsl_replay::ProofCertificate::Closure(certificate) => {
            serde_json::to_vec(certificate).map_err(|error| fail("closure proof bytes", error))?
        }
        fsl_replay::ProofCertificate::Component(certificate) => certificate.canonical_bytes(),
    };
    let certificate_sha256 = {
        use sha2::{Digest, Sha256};
        Sha256::digest(&certificate_bytes)
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect()
    };
    Ok(NamedProbeResult {
        work,
        atom_evaluations: atoms,
        snapshot,
        certificate_bytes,
        certificate_sha256,
    })
}

/// One requested QSL-5067 named handoff measurement.
#[cfg(feature = "handoff-allocation")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NamedProbeCase {
    pub axis: &'static str,
    pub objects: usize,
    pub values: usize,
}

/// One named model-check result with the exact proof bytes retained for an
/// A/B handoff campaign. Closure certificates use their existing JSON
/// representation; component certificates use their canonical encoding.
#[cfg(feature = "handoff-allocation")]
#[derive(Debug)]
pub struct NamedProbeResult {
    /// Ordinary work counts for the selected workload.
    pub work: Work,
    /// Atom evaluations observed by the existing execution path.
    pub atom_evaluations: u64,
    /// Existing engine-owned per-run probe snapshot.
    pub snapshot: fsl_engine_explicit::model_check::ModelCheckProbeSnapshot,
    /// Exact bytes of the proof certificate returned by the engine.
    pub certificate_bytes: Vec<u8>,
    /// SHA-256 of those exact certificate bytes.
    pub certificate_sha256: String,
}

/// The named ring cases required for the current QSL-5067 handoff sample.
#[cfg(feature = "handoff-allocation")]
pub const QSL_5067_NAMED_PROBE_SUITE: [NamedProbeCase; 5] = [
    NamedProbeCase {
        axis: "safety",
        objects: 4,
        values: 4,
    },
    NamedProbeCase {
        axis: "safety",
        objects: 5,
        values: 4,
    },
    NamedProbeCase {
        axis: "liveness",
        objects: 4,
        values: 4,
    },
    NamedProbeCase {
        axis: "liveness",
        objects: 5,
        values: 4,
    },
    NamedProbeCase {
        axis: "liveness",
        objects: 2,
        values: 2,
    },
];

#[cfg(feature = "handoff-allocation")]
fn run_named_probe_world(
    world: &World,
    axis: &str,
) -> Result<
    (
        ModelCheckOutcome,
        u64,
        fsl_engine_explicit::model_check::ModelCheckProbeSnapshot,
    ),
    AxisError,
> {
    let holds: fn(i64) -> bool = match axis {
        "safety" => |value| value >= 0,
        "liveness" => |value| value == 0,
        _ => return Err(fail("named probe axis", axis)),
    };
    let clause = first_clause(world)?;
    let letters = FieldLetters::new(world, "Cell", "v", holds);
    let item = ModelCheckItem::Clause {
        clause,
        letters: &letters,
    };
    let (outcome, snapshot) = run_item_with_probe(world, item)?;
    Ok((outcome, letters.evaluations(), snapshot))
}

#[cfg(feature = "handoff-allocation")]
fn run_item_with_probe(
    world: &World,
    item: ModelCheckItem<'_>,
) -> Result<
    (
        ModelCheckOutcome,
        fsl_engine_explicit::model_check::ModelCheckProbeSnapshot,
    ),
    AxisError,
> {
    use fsl_analyze::model_check::ModelCheckRequest;
    use fsl_engine_explicit::model_check::{check_model_with_probe_counters, ModelCheckProbe};

    let probe = std::sync::Arc::new(ModelCheckProbe::default());
    let mut subject = world.subject();
    subject.simulation.input = subject.simulation.input.with_work_observer(probe.clone());
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let mut context = crate::route::root(&bounds);
    let outcome = check_model_with_probe_counters(
        ModelCheckRequest {
            workers: 1,
            temporal_clock_selections: &[],
            subject,
            item,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &probe,
        &mut context,
    )
    .map_err(|refusal| fail("named model-check probe", refusal))?;
    Ok((outcome, probe.snapshot()))
}

/// Run a two-atom safety or liveness clause while collecting engine-owned
/// counters for one focused measurement.
#[cfg(feature = "engine-probe")]
#[ix_trace_rs::string_edge]
pub fn run_engine_probe(
    axis: &str,
    objects: usize,
    values: usize,
    parser: &ParserContext,
) -> Result<fsl_engine_explicit::model_check::ModelCheckProbeSnapshot, AxisError> {
    use fsl_analyze::model_check::ModelCheckRequest;
    use fsl_engine_explicit::model_check::{check_model_with_probe_counters, ModelCheckProbe};

    let top = values.saturating_sub(1);
    let declarations = match axis {
        "safety" | "safety_spill" | "safety_fingerprint64_spill" => format!(
            "temporal Probe using t0 over (c: M::Cell) clock \"model-steps\" on origin \
             {{ always (holds(c.v >= 0) and holds(c.v <= {top})) }}\n"
        ),
        "safety_fingerprint64" => format!(
            "temporal Probe using t0 over (c: M::Cell) clock \"model-steps\" on origin \
             {{ always (holds(c.v >= 0) and holds(c.v <= {top})) }}\n"
        ),
        "liveness" => format!(
            "temporal Probe using t0 over (c: M::Cell) clock \"model-steps\" on origin \
             {{ fair weak each M::Cell::step; always eventually (holds(c.v >= 0) and holds(c.v <= {top})) }}\n"
        ),
        _ => return Err(fail("engine probe axis", axis)),
    };
    let world = World::build_with_context(&ring(objects, values, false, &declarations), parser)?;
    let clause = first_clause(&world)?;
    let letters = FieldLetters::new(&world, "Cell", "v", |_| true);
    let item = ModelCheckItem::Clause {
        clause,
        letters: &letters,
    };
    let probe = std::sync::Arc::new(ModelCheckProbe::default());
    let mut subject = world.subject();
    subject.simulation.input = subject.simulation.input.with_work_observer(probe.clone());
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let mut context = crate::route::root(&bounds);
    let outcome = check_model_with_probe_counters(
        ModelCheckRequest {
            workers: 1,
            temporal_clock_selections: &[],
            subject,
            item,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            fingerprint: if matches!(axis, "safety_fingerprint64" | "safety_fingerprint64_spill") {
                Some(FingerprintOptions {
                    bits: FingerprintBits::Bits64,
                    seed: FingerprintSeed::from_hex(&"11".repeat(32)).expect("fixed seed is valid"),
                })
            } else {
                None
            },
            spill_memory_ceiling_bytes: axis.ends_with("_spill").then_some(1024),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &probe,
        &mut context,
    )
    .map_err(|refusal| fail("check_model engine probe", refusal))?;
    if !matches!(
        (&outcome, axis),
        (
            ModelCheckOutcome::Holds { .. },
            "safety" | "safety_spill" | "liveness",
        ) | (
            ModelCheckOutcome::FingerprintComplete { .. },
            "safety_fingerprint64" | "safety_fingerprint64_spill"
        )
    ) {
        return Err(fail("check_model engine probe outcome", outcome));
    }
    Ok(probe.snapshot())
}

/// One object whose operation `scramble` writes `fields` fields `f0 ..` each
/// over `Int[0, range]`, with no contract: every expansion generates
/// `(range+1)^fields` candidates and all of them are successors.
///
/// # Errors
///
/// [`AxisError`] when a layer refuses the generated unit.
#[implements("NFR-141-AC-10")]
pub fn wide(fields: usize, range: usize, parser: &ParserContext) -> Result<World, AxisError> {
    let names: Vec<String> = (0..fields).map(|index| format!("f{index}")).collect();
    let zeros: Vec<(String, i64)> = names.iter().map(|name| (name.clone(), 0)).collect();
    let model = Model {
        package: "bench/wide".to_owned(),
        object: "Cell".to_owned(),
        population: "cells".to_owned(),
        symmetric: false,
        integers: ints("Digit", range),
        fields: names
            .iter()
            .map(|name| (name.clone(), "ix://bench/wide/Digit".to_owned()))
            .collect(),
        operations: vec![Operation {
            name: "scramble".to_owned(),
            parameters: Vec::new(),
            modifies: names,
        }],
        profiles: String::new(),
        body: NOOP.to_owned(),
        objects: keyed("c", 1, &zeros),
        unrelated: 0,
    };
    Ok(World::build_with_context(&model, parser)?)
}

/// `mc/frame_candidates`: deadlock-freedom over [`wide`].
///
/// # Errors
///
/// [`AxisError`] when the item is not decided `Holds`.
pub fn run_frame_candidates(world: &World) -> Result<Work, AxisError> {
    let outcome = check_item(world, ModelCheckItem::DeadlockFreedom)?;
    model_work(&outcome, 0).map(|(work, _)| work)
}

/// A two-state ring (two values, one object) in a domain package that also
/// declares `unrelated` object types with a population each, none read by
/// the model: the state count is fixed and only the package grows.
///
/// # Errors
///
/// [`AxisError`] when a layer refuses the generated unit.
#[implements("NFR-141-AC-10")]
pub fn observation(unrelated: usize, parser: &ParserContext) -> Result<World, AxisError> {
    let mut model = ring(1, 2, false, "");
    model.package = "bench/observation".to_owned();
    model.fields = vec![("v".to_owned(), "ix://bench/observation/Level".to_owned())];
    model.unrelated = unrelated;
    Ok(World::build_with_context(&model, parser)?)
}

/// `mc/observation`: deadlock-freedom over [`observation`], which builds the
/// system and observes the snapshot inside the run.
///
/// # Errors
///
/// [`AxisError`] when the item is not decided `Holds`.
pub fn run_observation(world: &World) -> Result<Work, AxisError> {
    run_frame_candidates(world)
}

/// The model system and one state for repeated observation measurements.
/// System construction and its first catalog-backed observation happen
/// before Criterion starts timing the repeated state observations.
#[implements("NFR-141-AC-10")]
pub fn observation_case(
    world: &World,
) -> Result<(ModelSystem<'_>, fsl_semantics::model::state::ModelState), AxisError> {
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let mut context = crate::route::root(&bounds);
    let system = ModelSystem::new(world.simulation(), &mut context)
        .map_err(|failure| fail("ModelSystem::new", failure))?;
    let initial = system
        .initial_states(&context)
        .map_err(|stop| fail("ModelSystem::initial_states", stop))?
        .first()
        .ok_or_else(|| fail("initial state", "none"))?
        .clone();
    let anchor = initial
        .anchor()
        .cloned()
        .ok_or_else(|| fail("initial anchor", "none"))?;
    let mut state = initial.state().clone();
    // The package grows with R, but the measured state remains the one Cell.
    // Omit the unrelated empty populations from the snapshot-derived state.
    state
        .populations
        .retain(|population, _| population == &world.population);
    let system = system
        .with_initial_states([(state.clone(), anchor)], &context)
        .map_err(|failure| fail("ModelSystem::with_initial_states", failure))?;
    system
        .observe(&state, &context)
        .map_err(|failure| fail("observation", failure))?;
    Ok((system, state))
}

/// `branches` parallel attempts of `inc` on one `Cell` whose `v` counts to
/// `branches`, joined `all`: the protocol's reachable states are the
/// interleavings of the branches.
///
/// # Errors
///
/// [`AxisError`] when a layer refuses the generated unit.
#[implements("NFR-141-AC-10")]
pub fn protocol(branches: usize, parser: &ParserContext) -> Result<World, AxisError> {
    let attempt = |index: usize| {
        format!(
            "branch b{index} attempt A{index} by w on M::Cell::inc contracts [IncPre, IncPost] \
             as (a{index}: Boolean) {{ true }};"
        )
    };
    let names: Vec<String> = (0..branches).map(|index| format!("b{index}")).collect();
    let branch_text: String = (0..branches).map(attempt).collect::<Vec<_>>().join(" ");
    let body = format!(
        "pre IncPre using v on M::Cell::inc {{ self.v < {branches} }}\n\
         post IncPost using v on M::Cell::inc {{ self.v - pre(self.v) = 1 }}\n\
         protocol P using pp over (k: M::Cell) on origin {{\n\
         role w on M::Cell;\n\
         run sequence Main {{ parallel Both {{ {branch_text} }} join all [{}]; }}\n\
         finish Done as (d: Boolean) {{ d }};\n}}\n",
        names.join(", ")
    );
    let model = Model {
        package: "bench/protocol".to_owned(),
        object: "Cell".to_owned(),
        population: "cells".to_owned(),
        symmetric: false,
        integers: ints("Level", branches),
        fields: vec![("v".to_owned(), "ix://bench/protocol/Level".to_owned())],
        operations: vec![operation("inc", &["v"])],
        profiles: "profile pp = \"filament.protocol.finite-global/v1\";\n".to_owned(),
        body,
        objects: keyed("c", 1, &[("v".to_owned(), 0)]),
        unrelated: 0,
    };
    Ok(World::build_with_context(&model, parser)?)
}

/// `reach/workers`: every reachable state of protocol `P` under `Sc`, each
/// breadth-first level expanded on up to `workers` threads.
///
/// # Errors
///
/// [`AxisError`] when the protocol system does not build or the search
/// refuses.
pub fn run_reach(world: &World, workers: NonZeroUsize) -> Result<Work, AxisError> {
    let checked = world
        .package
        .checked()
        .protocol("P")
        .ok_or_else(|| fail("protocol", "P is not checked"))?;
    let memory = ResolvedMemory::resolve(checked, &[]).map_err(|e| fail("memory", e))?;
    let subject = ProtocolSubject {
        model: world.subject(),
        protocol: "P".to_owned(),
        over: ModelInstance {
            population: world.population.clone(),
            key: "c0".to_owned(),
        },
        roles: vec![RoleBinding {
            role: "w".to_owned(),
            model: "bench/protocol".to_owned(),
        }],
        capacities: Vec::new(),
        memory,
    };
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let mut context = crate::route::root(&bounds);
    let model = ModelSystem::new(subject.model.simulation.clone(), &mut context)
        .map_err(|failure| fail("ModelSystem::new", failure))?;
    let system = ProtocolSystem::new(model, &subject, Sc, &mut context)
        .map_err(|refusal| fail("ProtocolSystem::new", refusal))?;
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let context_for_worker = || crate::route::root(&bounds);
    let reached = system
        .reachable(
            workers,
            fsl_eval::simulation::ExplorationLimits::default().max_states,
            &context_for_worker,
        )
        .map_err(|refusal| fail("reachable", refusal))?;
    let edges: usize = reached.states.iter().map(|state| state.steps.len()).sum();
    Ok(Work {
        states: count(reached.states.len()),
        edges: count(edges),
        ..Work::default()
    })
}

/// `objects` objects `c0 ..` each of `fields` integer fields `f0 ..` over
/// `Int[0, 9]`, and no operation: the initial state is the one state keyed.
///
/// # Errors
///
/// [`AxisError`] when a layer refuses the generated unit.
#[implements("NFR-141-AC-10")]
pub fn keys(objects: usize, fields: usize, parser: &ParserContext) -> Result<World, AxisError> {
    let names: Vec<String> = (0..fields).map(|index| format!("f{index}")).collect();
    let values: Vec<(String, i64)> = names
        .iter()
        .enumerate()
        .map(|(index, name)| (name.clone(), i64::try_from(index % 10).unwrap_or(0)))
        .collect();
    let model = Model {
        package: "bench/keys".to_owned(),
        object: "Cell".to_owned(),
        population: "cells".to_owned(),
        symmetric: false,
        integers: ints("Digit", 9),
        fields: names
            .iter()
            .map(|name| (name.clone(), "ix://bench/keys/Digit".to_owned()))
            .collect(),
        operations: Vec::new(),
        profiles: String::new(),
        body: NOOP.to_owned(),
        objects: keyed("c", objects, &values),
        unrelated: 0,
    };
    Ok(World::build_with_context(&model, parser)?)
}

/// `key/encode`: the canonical state key (`ModelSystem::state_key`) of the
/// initial state, once.
///
/// # Errors
///
/// [`AxisError`] when the subject has no initial state or the key has no
/// encoding.
pub fn run_encode(system: &ModelSystem<'_>, ctx: &mut EvalContext<'_>) -> Result<Work, AxisError> {
    let initial = system
        .try_initial(ctx)
        .map_err(|stop| fail("ModelSystem::try_initial", stop))?;
    let state = initial
        .first()
        .ok_or_else(|| fail("initial", "the subject has no initial state"))?;
    let (bytes, _) = system
        .state_key(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            ctx,
        )
        .map_err(|refusal| fail("state_key", refusal))?;
    Ok(Work {
        states: 1,
        key_bytes: count(bytes.len()),
        ..Work::default()
    })
}

/// The `Service` model of the statistical engine's own tests: one server
/// that is requested, attempted with a random duration and outcome, and
/// reset, with the claim `P95` of the duration from Busy to Done within ten
/// steps at indifference `epsilon_ten_thousandths / 10000`.
///
/// # Errors
///
/// [`AxisError`] when a layer refuses the generated unit.
#[implements("NFR-141-AC-10")]
pub fn service(epsilon_ten_thousandths: u32, parser: &ParserContext) -> Result<World, AxisError> {
    const PACKAGE: &str = "bench/service";
    let int = |name: &str| format!("ix://{PACKAGE}/{name}");
    let epsilon = format!(
        "{}.{:04}",
        epsilon_ten_thousandths / 10_000,
        epsilon_ten_thousandths % 10_000
    );
    let body = format!(
        "pre Idle using v on M::Server::request {{ self.phase = 0 }}\n\
         post Started using v on M::Server::request {{ self.phase = 1 and self.attempts = 0 }}\n\
         pre Busy using v on M::Server::attempt {{ self.phase = 1 }}\n\
         post Attempted using v on M::Server::attempt {{ \
            self.attempts - pre(self.attempts) = 1 and \
            ((ok and self.phase = 2) or \
             (not ok and pre(self.attempts) = 1 and self.phase = 2) or \
             (not ok and pre(self.attempts) = 0 and self.phase = 1)) }}\n\
         pre Done using v on M::Server::reset {{ self.phase = 2 }}\n\
         post Reset using v on M::Server::reset {{ self.phase = 0 }}\n\
         random Server::attempt(d) ~ {{ 1: 90, 3: 7, 12: 3 }};\n\
         random Server::attempt(ok) ~ {{ true: 98, false: 2 }};\n\
         reward duration on Server::attempt = d;\n\
         workload Steady on M {{ weight Server::request = 1; weight Server::attempt = 1; \
            weight Server::reset = 1; }}\n\
         probabilistic P95 using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference {epsilon} \
         {{ quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= 5 }}\n"
    );
    let model = Model {
        package: PACKAGE.to_owned(),
        object: "Server".to_owned(),
        population: "servers".to_owned(),
        symmetric: false,
        integers: vec![
            ("Phase".to_owned(), 0, 2),
            ("Attempts".to_owned(), 0, 2),
            ("Millis".to_owned(), 1, 12),
        ],
        fields: vec![
            ("phase".to_owned(), int("Phase")),
            ("attempts".to_owned(), int("Attempts")),
        ],
        operations: vec![
            operation("request", &["phase", "attempts"]),
            Operation {
                name: "attempt".to_owned(),
                parameters: vec![
                    ("d".to_owned(), int("Millis")),
                    ("ok".to_owned(), BOOLEAN.to_owned()),
                ],
                modifies: vec!["phase".to_owned(), "attempts".to_owned()],
            },
            operation("reset", &["phase"]),
        ],
        profiles: "profile ev = \"filament.temporal.event-position.false-extension/v1\";\n\
                   profile inf = \"filament.temporal.infinite-trace/v1\";\n"
            .to_owned(),
        body,
        objects: vec![(
            "s".to_owned(),
            vec![("phase".to_owned(), 0), ("attempts".to_owned(), 0)],
        )],
        unrelated: 0,
    };
    Ok(World::build_with_context(&model, parser)?)
}

/// `en4/sample`: `check_statistical` of `P95` by the Okamoto method with the
/// requested sample worker count. The work's `samples` is the counted samples.
///
/// # Errors
///
/// [`AxisError`] when the claim does not complete.
#[implements("FR-191-AC-6")]
pub fn run_sample(world: &World, workers: usize) -> Result<Work, AxisError> {
    let graph = world.package.checker_record();
    let claim = graph
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .zip(
            world
                .package
                .checker_record()
                .probabilistic_facts()
                .claims(),
        )
        .find(|(claim, _)| claim.name() == "P95")
        .map(|(claim, facts)| fsl_replay::ClaimRef::new(claim, facts))
        .ok_or_else(|| fail("claim", "P95 is not checked"))?;
    let sampler = DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1")
        .map_err(|e| fail("sampler", e))?;
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let mut context = crate::route::root(&bounds);
    let outcome = check_statistical(
        StatisticalRequest {
            workers,
            subject: world.subject(),
            claim,
            method: StatisticalMethod::Okamoto,
            seed: 7,
            sampler,
            limits: StatisticalLimits::default(),
            max_witnesses: 0,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
        &mut context,
    )
    .map_err(|refusal| fail("check_statistical", refusal))?;
    match outcome {
        StatisticalOutcome::Completed(verdict) => Ok(Work {
            samples: verdict.basis.samples,
            ..Work::default()
        }),
        other => Err(fail("check_statistical", other)),
    }
}

/// Run an existing model-check/key axis once with the shared engine probe.
/// Timing measurements use the ordinary observer-free entry points.
#[cfg(feature = "engine-probe")]
#[ix_trace_rs::string_edge]
pub fn run_identity_probe(
    axis: &str,
    objects: usize,
    values: usize,
    parser: &ParserContext,
) -> Result<
    (
        Work,
        fsl_engine_explicit::model_check::ModelCheckProbeSnapshot,
    ),
    AxisError,
> {
    use fsl_engine_explicit::model_check::{check_model_with_probe_counters, ModelCheckProbe};
    let world = match axis {
        "state_graph" | "state_graph_symmetric" => {
            ring_state_graph(objects, values, axis == "state_graph_symmetric", parser)?
        }
        "liveness" => ring_liveness(objects, values, parser)?,
        "encode" => keys(objects, values, parser)?,
        _ => return Err(fail("identity probe axis", axis)),
    };
    let probe = std::sync::Arc::new(ModelCheckProbe::default());
    let mut subject = world.subject();
    subject.simulation.input = subject.simulation.input.with_work_observer(probe.clone());
    let work = match axis {
        "state_graph" | "state_graph_symmetric" => {
            run_state_graph_subject(&world, axis == "state_graph_symmetric", subject)?
        }
        "liveness" => {
            let letters = FieldLetters::new(&world, "Cell", "v", |value| value == 0);
            let bounds = crate::route::bounds(crate::world::AMPLE);
            let mut context = crate::route::root(&bounds);
            let outcome = check_model_with_probe_counters(
                ModelCheckRequest {
                    workers: 1,
                    temporal_clock_selections: &[],
                    subject,
                    item: ModelCheckItem::Clause {
                        clause: first_clause(&world)?,
                        letters: &letters,
                    },
                    max_depth: None,
                    limits: ModelCheckLimits::default(),
                    smt_encoding: Default::default(),
                    smt_run: Default::default(),
                    reductions: Default::default(),
                    fingerprint: None,
                    spill_memory_ceiling_bytes: None,
                },
                &probe,
                &mut context,
            )
            .map_err(|error| fail("identity probe", error))?;
            model_work(&outcome, letters.evaluations())?.0
        }
        "encode" => {
            let bounds = crate::route::bounds(crate::world::AMPLE);
            let mut context = crate::route::root(&bounds);
            let system = ModelSystem::new(subject.simulation, &mut context)
                .map_err(|error| fail("identity probe", error))?;
            let first = run_encode(&system, &mut context)?;
            let second = run_encode(&system, &mut context)?;
            if first != second {
                return Err(fail("identity probe", "warm and cold identities differ"));
            }
            second
        }
        _ => unreachable!("validated axis"),
    };
    Ok((work, probe.snapshot()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    pub(super) fn work(states: u64, edges: u64) -> Work {
        Work {
            states,
            edges,
            ..Work::default()
        }
    }

    #[cfg(feature = "engine-probe")]
    #[test]
    #[trace("FR-101-AC-2")]
    fn identity_probe_observes_the_actual_explorers_and_warm_key_reuse() {
        let parser = ParserContext::new();
        for (axis, n, k, expected) in [
            ("state_graph", 2, 2, (4, 8)),
            ("state_graph_symmetric", 3, 3, (18, 54)),
            ("liveness", 2, 2, (12, 28)),
        ] {
            let (work, counts) = run_identity_probe(axis, n, k, &parser).expect("axis completes");
            assert_eq!(
                (work.states, work.edges),
                expected,
                "{axis}: canonical graph"
            );
            assert!(
                counts.model_expansions > 0,
                "{axis}: model expansion observed"
            );
            assert!(
                counts.generated_successors > 0,
                "{axis}: successors observed"
            );
            assert!(
                counts.raw_state_encodes > 0,
                "{axis}: raw provider observed"
            );
            if axis == "liveness" {
                let initial_writes = u64::try_from(n).expect("one initial state per bound object");
                let state_writes = counts.raw_state_encodes
                    + counts.budgeted_state_encodes
                    + counts.tree_state_encodes;
                assert!(
                    state_writes <= counts.generated_successors + initial_writes,
                    "{state_writes} state writes exceed one per generated successor plus {initial_writes} initial writes"
                );
                assert_eq!(
                    counts.budgeted_state_encodes, 0,
                    "metadata-only proof passes do not restore and re-encode model states"
                );
                assert_eq!(
                    counts.tree_state_encodes, 0,
                    "reconstruction reuses the admitted raw identity"
                );
            }
            if axis == "state_graph" {
                let state_writes = counts.raw_state_encodes;
                let successors = counts.generated_successors;
                assert!(
                    state_writes <= successors + 1,
                    "{state_writes} raw state writes exceed one initial write plus {successors} generated successors"
                );
                assert_eq!(
                    counts.budgeted_state_encodes + counts.tree_state_encodes,
                    0,
                    "plain graph consumers reuse the raw identity"
                );
            }
            if axis == "state_graph_symmetric" {
                assert!(
                    counts.symmetry_object_encodes > 0,
                    "symmetry object writes observed"
                );
            }
        }
        let (work, counts) = run_identity_probe("encode", 1, 1, &parser).expect("key encodes");
        assert!(work.key_bytes > 0);
        assert_eq!(
            counts.raw_state_encodes, 1,
            "two public reads share one raw write"
        );
        let world = keys(1, 1, &parser).expect("key fixture builds");
        let bounds = crate::route::bounds(crate::world::AMPLE);
        let mut context = crate::route::root(&bounds);
        let system = ModelSystem::new(world.simulation(), &mut context).expect("model admits");
        let state = system
            .try_initial(&mut context)
            .expect("model initial states build")
            .remove(0);
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        let expected = filament_canonical::to_vec(
            &system.key(&state),
            filament_canonical::Limits::new(identity.input_bytes),
        )
        .expect("reference identity encodes");
        let first = system
            .state_key(&state, identity, &context)
            .expect("cold identity");
        let second = system
            .state_key(&state, identity, &context)
            .expect("warm identity");
        assert_eq!(first.0, expected, "cold identity preserves canonical bytes");
        assert_eq!(second, first, "warm identity preserves bytes and state key");
    }

    #[test]
    #[trace("NFR-141-AC-10")]
    fn state_graph_smallest_size_explores_the_ring_product() {
        let parser = ParserContext::new();
        let world = ring_state_graph(2, 2, false, &parser).expect("the ring builds");
        assert_eq!(run_state_graph(&world, false).expect("runs"), work(4, 8));
    }

    /// The run collapses the claim's per-key instances to one orbit
    /// representative and quotients by the subgroup that fixes it
    /// (`common_stabiliser` in `state_graph.rs`), so three interchangeable
    /// rings of three values give `k * C(k + n - 2, n - 1)` = 3 * 6 = 18 states,
    /// not the 10 orbits of the full group; two objects fix one and reduce
    /// nothing. `ModelSystem::canonicalise` under the full group reaches 10.
    #[test]
    #[trace("NFR-141-AC-10")]
    fn state_graph_symmetry_quotients_the_ring_product() {
        let parser = ParserContext::new();
        let world = ring_state_graph(3, 3, true, &parser).expect("the ring builds");
        assert_eq!(run_state_graph(&world, false).expect("runs"), work(27, 81));
        assert_eq!(run_state_graph(&world, true).expect("runs"), work(18, 54));
    }

    #[test]
    #[trace("FR-126-AC-2")]
    fn safety_smallest_size_holds_over_the_ring_product() {
        let parser = ParserContext::new();
        let world = ring_safety(2, 2, &parser).expect("the ring builds");
        assert_eq!(run_safety(&world, false).expect("runs"), (work(4, 8), 8));
        assert_eq!(run_safety(&world, true).expect("runs"), (work(4, 8), 0));
    }

    #[cfg(feature = "handoff-allocation")]
    #[test]
    fn qsl_5067_named_probe_suite_requests_the_five_recorded_ring_cases() {
        assert_eq!(
            QSL_5067_NAMED_PROBE_SUITE,
            [
                NamedProbeCase {
                    axis: "safety",
                    objects: 4,
                    values: 4,
                },
                NamedProbeCase {
                    axis: "safety",
                    objects: 5,
                    values: 4,
                },
                NamedProbeCase {
                    axis: "liveness",
                    objects: 4,
                    values: 4,
                },
                NamedProbeCase {
                    axis: "liveness",
                    objects: 5,
                    values: 4,
                },
                NamedProbeCase {
                    axis: "liveness",
                    objects: 2,
                    values: 2,
                },
            ]
        );
    }

    #[cfg(feature = "handoff-allocation")]
    #[test]
    #[trace("NFR-141-AC-31", "FR-126-AC-18", "FR-149-AC-1", "FR-338-AC-4")]
    fn named_probe_matches_safety_and_liveness_axis_requests() {
        use fsl_replay::ProofCertificate;

        let parser = ParserContext::new();
        let safety = ring_safety(2, 2, &parser).expect("the safety ring builds");
        let safety_clause = first_clause(&safety).expect("the safety clause exists");
        let expected_safety_letters = FieldLetters::new(&safety, "Cell", "v", |value| value >= 0);
        let expected_safety_outcome = check_item(
            &safety,
            ModelCheckItem::Clause {
                clause: safety_clause,
                letters: &expected_safety_letters,
            },
        )
        .expect("the ordinary safety check holds");
        let (expected_safety_work, expected_safety_atoms) = model_work(
            &expected_safety_outcome,
            expected_safety_letters.evaluations(),
        )
        .expect("the safety outcome has work counts");
        assert_eq!(
            run_safety(&safety, false).expect("the ordinary safety run holds"),
            (expected_safety_work, expected_safety_atoms)
        );
        let (safety_outcome, safety_atoms, safety_probe) =
            run_named_probe_world(&safety, "safety").expect("the safety probe holds");
        assert_eq!(
            model_work(&safety_outcome, safety_atoms).expect("probe work counts"),
            (expected_safety_work, expected_safety_atoms)
        );
        let (
            fsl_replay::ModelCheckOutcome::Holds {
                certificate: expected,
                ..
            },
            fsl_replay::ModelCheckOutcome::Holds {
                certificate: actual,
                ..
            },
        ) = (&expected_safety_outcome, &safety_outcome)
        else {
            panic!("safety outcomes carry closure certificates");
        };
        assert_eq!(actual, expected);
        assert_eq!(
            safety_probe.safety_certificate_handoff_retained_vec_capacity_slots,
            match actual {
                ProofCertificate::Closure(certificate) => certificate.states.capacity() as u64,
                ProofCertificate::Component(_) =>
                    panic!("safety checks carry closure certificates"),
            }
        );
        assert!(safety_probe.safety_certificate_handoff_peak_net_live_bytes > 0);
        let certificate_bytes = |certificate: &ProofCertificate| match certificate {
            ProofCertificate::Closure(certificate) => serde_json::to_vec(certificate),
            ProofCertificate::Component(certificate) => certificate.canonical_bytes(),
        };
        assert_eq!(
            certificate_bytes(actual).expect("the probed safety certificate serializes"),
            certificate_bytes(expected).expect("the ordinary safety certificate serializes")
        );
        let captured_safety = run_named_probe_with_certificate_bytes("safety", 2, 2, &parser)
            .expect("the exact safety certificate bytes are captured");
        assert_eq!(
            captured_safety.certificate_bytes,
            certificate_bytes(actual).expect("the existing safety certificate bytes serialize")
        );
        assert_eq!(
            captured_safety.snapshot, safety_probe,
            "capturing proof bytes leaves the probed run's counters unchanged"
        );
        assert!(safety_probe.product_states > 0);
        assert!(safety_probe.model_expansions > 0);
        assert!(safety_probe.safety_atom_evaluations > 0);

        let liveness = ring_liveness(2, 2, &parser).expect("the liveness ring builds");
        let liveness_clause = first_clause(&liveness).expect("the liveness clause exists");
        let expected_liveness_letters =
            FieldLetters::new(&liveness, "Cell", "v", |value| value == 0);
        let expected_liveness_outcome = check_item(
            &liveness,
            ModelCheckItem::Clause {
                clause: liveness_clause,
                letters: &expected_liveness_letters,
            },
        )
        .expect("the ordinary liveness check holds");
        let (expected_liveness_work, expected_liveness_atoms) = model_work(
            &expected_liveness_outcome,
            expected_liveness_letters.evaluations(),
        )
        .expect("the liveness outcome has work counts");
        assert_eq!(
            run_liveness(&liveness).expect("the ordinary liveness run holds"),
            (expected_liveness_work, expected_liveness_atoms)
        );
        let (liveness_outcome, liveness_atoms, liveness_probe) =
            run_named_probe_world(&liveness, "liveness").expect("the liveness probe holds");
        assert_eq!(
            model_work(&liveness_outcome, liveness_atoms).expect("liveness probe work counts"),
            (expected_liveness_work, expected_liveness_atoms)
        );
        let (
            fsl_replay::ModelCheckOutcome::Holds {
                certificate: expected,
                ..
            },
            fsl_replay::ModelCheckOutcome::Holds {
                certificate: actual,
                ..
            },
        ) = (&expected_liveness_outcome, &liveness_outcome)
        else {
            panic!("liveness outcomes carry component certificates");
        };
        assert_eq!(actual, expected);
        let fsl_replay::ProofCertificate::Component(actual_component) = actual else {
            panic!("liveness outcomes carry component certificates");
        };
        let emitted_automaton_keys = actual_component
            .closure
            .states
            .iter()
            .map(|state| state.automaton_state.as_bytes().to_vec())
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(
            liveness_probe.liveness_distinct_automaton_keys,
            emitted_automaton_keys.len() as u64
        );
        assert_eq!(
            certificate_bytes(actual).expect("the probed liveness certificate serializes"),
            certificate_bytes(expected).expect("the ordinary liveness certificate serializes")
        );
        let captured_liveness = run_named_probe_with_certificate_bytes("liveness", 2, 2, &parser)
            .expect("the exact liveness certificate bytes are captured");
        assert_eq!(
            captured_liveness.certificate_bytes,
            certificate_bytes(actual).expect("the existing liveness certificate bytes serialize")
        );
        assert_eq!(
            captured_liveness.snapshot, liveness_probe,
            "capturing proof bytes leaves the probed run's counters unchanged"
        );
        assert!(liveness_probe.product_states > 0);
        assert!(liveness_probe.raw_liveness_expansions > 0);
        assert!(liveness_probe.liveness_atom_evaluations > 0);
        assert!(liveness_probe.liveness_component_build_peak_net_live_bytes > 0);
        assert!(liveness_probe.liveness_certificate_assembly_peak_net_live_bytes > 0);
        assert!(liveness_probe.liveness_component_handoff_retained_vec_capacity_slots > 0);
        assert!(liveness_probe.liveness_state_id_reused_occurrences > 0);
        assert!(liveness_probe.liveness_memoized_state_ids > 0);
    }

    /// Exact spill shares model keys across per-object product states without
    /// changing the sorted closure certificate.
    #[test]
    #[trace("FR-126-AC-34", "TC-3245")]
    fn exact_spill_preserves_multi_instance_closure_certificate() {
        let parser = ParserContext::new();
        let world = ring_safety(2, 2, &parser).expect("the ring builds");
        let clause = first_clause(&world).expect("the world has a clause");
        let letters = FieldLetters::new(&world, "Cell", "v", |value| value >= 0);
        let item = ModelCheckItem::Clause {
            clause,
            letters: &letters,
        };
        let exact = check_item_with_options(&world, item, None, None).expect("exact run");
        let spilled = check_item_with_options(&world, item, None, Some(1024)).expect("spill run");

        match (&spilled, &exact) {
            (
                ModelCheckOutcome::Holds {
                    certificate: actual_certificate,
                    stats: actual_stats,
                },
                ModelCheckOutcome::Holds {
                    certificate: expected_certificate,
                    stats: expected_stats,
                },
            ) => {
                assert_eq!(actual_certificate, expected_certificate);
                assert_eq!(actual_stats, expected_stats);
            }
            _ => panic!(
                "both exhaustive runs must retain their complete closure certificate and counts"
            ),
        }
    }

    #[test]
    #[trace("NFR-141-AC-10")]
    fn liveness_smallest_size_holds_under_weak_fairness() {
        let parser = ParserContext::new();
        let world = ring_liveness(2, 2, &parser).expect("the ring builds");
        assert_eq!(run_liveness(&world).expect("runs"), (work(12, 28), 8));
    }

    #[test]
    #[trace("NFR-141-AC-10")]
    fn frame_candidates_smallest_size_generates_every_assignment() {
        let parser = ParserContext::new();
        // Two fields over Int[0, 1]: four candidate states, each the
        // successor of every state.
        let world = wide(2, 1, &parser).expect("the model builds");
        assert_eq!(run_frame_candidates(&world).expect("runs"), work(4, 16));
    }

    #[test]
    #[trace("NFR-141-AC-10", "NFR-141-AC-32")]
    fn observation_growth_keeps_the_state_count_fixed() {
        let parser = ParserContext::new();
        for records in [1, 8, 50, 400] {
            let world = observation(records, &parser).expect("the model builds");
            let started = std::time::Instant::now();
            assert_eq!(run_observation(&world).expect("runs"), work(2, 2));
            println!(
                "{records} unrelated populations: two states and two edges in {:?}",
                started.elapsed()
            );
        }
    }

    #[test]
    #[trace("NFR-141-AC-10")]
    fn reach_smallest_size_is_the_same_graph_at_every_worker_count() {
        let parser = ParserContext::new();
        let world = protocol(2, &parser).expect("the protocol builds");
        for workers in [1, 2, 4] {
            let limit = NonZeroUsize::new(workers).expect("nonzero");
            assert_eq!(run_reach(&world, limit).expect("runs"), work(7, 7));
        }
    }

    #[test]
    #[trace("NFR-141-AC-10")]
    fn encode_smallest_size_keys_one_state() {
        let parser = ParserContext::new();
        let world = keys(1, 1, &parser).expect("the state builds");
        let bounds = crate::route::bounds(crate::world::AMPLE);
        let mut context = crate::route::root(&bounds);
        let system =
            ModelSystem::new(world.simulation(), &mut context).expect("the subject admits");
        assert_eq!(
            run_encode(&system, &mut context).expect("runs"),
            Work {
                states: 1,
                key_bytes: 845,
                ..Work::default()
            }
        );
        let larger = keys(2, 1, &parser).expect("the state builds");
        let bounds = crate::route::bounds(crate::world::AMPLE);
        let mut context = crate::route::root(&bounds);
        let system =
            ModelSystem::new(larger.simulation(), &mut context).expect("the subject admits");
        assert!(run_encode(&system, &mut context).expect("runs").key_bytes > 845);
    }

    #[test]
    #[trace("NFR-141-AC-10")]
    fn sample_smallest_size_draws_the_okamoto_sample_count() {
        let parser = ParserContext::new();
        let world = service(400, &parser).expect("the model builds");
        let drawn = run_sample(&world, 1).expect("runs").samples;
        assert_eq!(drawn, 1_440);
    }
}

#[cfg(all(test, feature = "counters"))]
mod counter_tests {
    use super::tests::work;
    use super::*;
    use crate::counters::{fingerprint, Counters};
    use ix_trace_rs::trace;

    fn counters(states: u64, edges: u64, encodes: u64, atoms: u64, expansions: u64) -> Counters {
        Counters {
            states,
            edges,
            generated_candidates: edges,
            canonical_encodes: encodes,
            atom_evaluations: atoms,
            expansions,
        }
    }

    /// Four model states, two bindings and one atom need eight cached reads.
    /// Spill mode reads each binding at the initial state and eight returned
    /// successors instead, while exploring the same four states and eight edges.
    #[test]
    #[trace("NFR-141-AC-31")]
    fn safety_atom_counts_distinguish_cached_and_spilled_reads() {
        let parser = ParserContext::new();
        let safety = ring_safety(2, 2, &parser).expect("builds");
        let cached = run_safety(&safety, false).expect("cached safety run holds");
        let repeated = run_safety(&safety, false).expect("repeated safety run holds");
        let spilled = run_safety_spill(&safety, false).expect("spilled safety run holds");
        assert_eq!(cached, (work(4, 8), 8));
        assert_eq!(repeated, cached);
        assert_eq!(spilled, (work(4, 8), 18));
    }

    #[test]
    #[trace("NFR-141-AC-31")]
    fn smallest_size_counter_totals_are_fixed() {
        let parser = ParserContext::new();
        let ring = ring_state_graph(2, 2, false, &parser).expect("builds");
        assert_eq!(
            fingerprint(&ring, 0).expect("counts"),
            counters(4, 8, 9, 0, 4)
        );
        let symmetric = ring_state_graph(3, 3, true, &parser).expect("builds");
        assert_eq!(
            Counters::of_work(run_state_graph(&symmetric, true).expect("runs")),
            Counters::of_work(work(18, 54))
        );
        let safety = ring_safety(2, 2, &parser).expect("builds");
        let (_, atoms) = run_safety(&safety, false).expect("runs");
        assert_eq!(
            fingerprint(&safety, atoms).expect("counts"),
            counters(4, 8, 9, 8, 4)
        );
        let liveness = ring_liveness(2, 2, &parser).expect("builds");
        let (_, atoms) = run_liveness(&liveness).expect("runs");
        assert_eq!(
            fingerprint(&liveness, atoms).expect("counts"),
            counters(4, 8, 9, 8, 4)
        );
        let wide = wide(2, 1, &parser).expect("builds");
        assert_eq!(
            fingerprint(&wide, 0).expect("counts"),
            counters(4, 16, 17, 0, 4)
        );
        let observation = observation(1, &parser).expect("builds");
        assert_eq!(
            fingerprint(&observation, 0).expect("counts"),
            counters(2, 2, 3, 0, 2)
        );
        let protocol = protocol(2, &parser).expect("builds");
        let reached = run_reach(&protocol, NonZeroUsize::MIN).expect("runs");
        assert_eq!(Counters::of_work(reached), Counters::of_work(work(7, 7)));
        let keyed = keys(1, 1, &parser).expect("builds");
        assert_eq!(
            fingerprint(&keyed, 0).expect("counts"),
            counters(1, 0, 1, 0, 1)
        );
        let service = service(400, &parser).expect("builds");
        assert_eq!(
            fingerprint(&service, 0).expect("counts"),
            counters(7, 17, 18, 0, 7)
        );
    }
}
