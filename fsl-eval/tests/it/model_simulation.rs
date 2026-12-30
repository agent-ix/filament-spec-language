// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120 (TC-471, TC-472, TC-473): `ModelSystem`, the transition system of a
//! checked package's state family, over the `test/counters` fixture.

use crate::support::route;
use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_exact::{CancelCause, IntegerInterval, ObjectReference, Stop, Value};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::selection::DefinitionRef;
use fsl_eval::automaton::PolicyStateError;
use fsl_eval::simulation::model::FiniteReplayAdmissionError;
use fsl_eval::simulation::model::{
    explore_model, sample_model, ClauseOutcome, ExpansionLimits, ModelBoundaryKind, ModelFinding,
    ModelSampleError, ModelSimulationRequest, ModelSystem, PopulationUniverse, StepEffect,
    UndecidedSuccessor, Unsteppable,
};
use fsl_eval::simulation::{
    replay_with, sample_probabilistic, Exploration, ExplorationLimits, NotSimulated, Outcome,
    ReplayError, ReplayWithError, SampleStop, StopReason, TransitionSystem,
};
use fsl_foundation::diagnostic::Code;
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{admit_unit, meaning};
use fsl_semantics::model::observation::{
    declared_type_universe_for, AdmissionFailure, AnchorKind, DocumentRef, ObservationLimits,
    PathStep, SelectedAnchor,
};
use fsl_semantics::model::state::{ModelState, StateModel};
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

#[track_caller]
fn expect_model_request_refusal(
    original: fsl_eval::simulation::model::ModelBasedTestError,
) -> fsl_eval::simulation::model::ModelBasedTestRefusal {
    match original {
        fsl_eval::simulation::model::ModelBasedTestError::RequestRefused(refusal) => *refusal,
        original => panic!("expected the request-refusal branch, got {original:?}"),
    }
}

#[path = "model_simulation/deep_state_key.rs"]
mod deep_state_key;
mod evaluator_closure_cases;
#[path = "mbt_generate.rs"]
mod mbt_generate;
#[path = "mbt_shrink.rs"]
mod mbt_shrink;
#[path = "model_simulation/model_based_preparation.rs"]
mod model_based_preparation;
#[path = "model_simulation/model_based_run.rs"]
mod model_based_run;
#[path = "model_simulation/reference_literals.rs"]
mod reference_literals;

#[path = "../support/model_simulation_fixtures.rs"]
#[allow(dead_code, reason = "some fixtures are used only by other binaries")]
mod fixtures;
pub(crate) use fixtures::*;

fn assert_model_trace_matches(
    system: &ModelSystem<'_>,
    actual: &fsl_eval::simulation::model::ModelTrace,
    expected: &fsl_eval::simulation::model::ModelTrace,
) {
    assert!(system
        .traces_equal(
            actual,
            expected,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES)
        )
        .expect("the original model request funds trace findings comparison"));
    assert_eq!(actual.effects, expected.effects);
    assert_eq!(actual.attempted, expected.attempted);
    assert_eq!(actual.boundary_partitions, expected.boundary_partitions);
}

fn assert_exploration_matches(
    system: &ModelSystem<'_>,
    actual: &Exploration<ModelFinding>,
    expected: &Exploration<ModelFinding>,
) {
    assert_eq!(actual.outcome, expected.outcome);
    assert_eq!(actual.findings.len(), expected.findings.len());
    for (actual, expected) in actual.findings.iter().zip(&expected.findings) {
        assert_eq!(actual.state, expected.state);
        assert_eq!(actual.depth, expected.depth);
        assert!(system
            .findings_equal(
                &actual.findings,
                &expected.findings,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES)
            )
            .expect("the original model request funds findings comparison"));
    }
}

fn key(suffix: &str) -> DeclarationKey {
    DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident(suffix),
    }
}

fn counters() -> DeclarationKey {
    key("counters")
}

fn counter() -> DeclarationKey {
    key("Counter")
}

fn field(name: &str) -> DeclarationKey {
    key(&format!("Counter/{name}"))
}

/// An operation's declaration identity text (FR-120 "Identities").
fn operation_text(name: &str) -> String {
    format!(
        r#"{{"node":"{}","package":"{PACKAGE}"}}"#,
        ident(&format!("Counter/{name}"))
    )
}

// ---------------------------------------------------------------------------
// The fixture domain package
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// A checked package over the fixture
// ---------------------------------------------------------------------------

struct World {
    extras: bool,
    enum_mode: bool,
    package: CheckedPackage,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    header: Json,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
}

/// The fixture package with `operations`, checked with `clauses` as its unit.
fn world(operations: Vec<Json>, clauses: &str) -> World {
    try_world(operations, clauses).expect("the unit checks")
}

/// [`world`] with the counter's value domain extended to `upper`.
fn world_with_level_bound(operations: Vec<Json>, clauses: &str, upper: u64) -> World {
    let mut document: Json =
        serde_json::from_slice(&counters_document(operations, false)).expect("fixture JSON");
    let types = document["types"].as_array_mut().expect("types array");
    let level = types
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Level"))
        .expect("Level declaration");
    *level = bound_type("Level", upper);
    build_world_document(
        serde_json::to_vec(&document).expect("fixture serializes"),
        clauses,
        false,
        false,
    )
    .expect("the unit checks")
}

/// [`world`] with `tag: Integer?` and `id: Integer` added to `Counter`: fields
/// no frame grants and no finite domain covers.
fn world_with_unbounded_fields(operations: Vec<Json>) -> World {
    build_world(operations, "", true).expect("the unit checks")
}

/// [`world`], or the refusals S3 gives the unit.
fn try_world(
    operations: Vec<Json>,
    clauses: &str,
) -> Result<World, Vec<fsl_semantics::check::SemanticCheckRefusal>> {
    build_world(operations, clauses, false)
}

fn build_world(
    operations: Vec<Json>,
    clauses: &str,
    extras: bool,
) -> Result<World, Vec<fsl_semantics::check::SemanticCheckRefusal>> {
    build_world_with(operations, clauses, extras, Vec::new())
}

fn build_world_with(
    operations: Vec<Json>,
    clauses: &str,
    extras: bool,
    relationships: Vec<Json>,
) -> Result<World, Vec<fsl_semantics::check::SemanticCheckRefusal>> {
    let document = counters_document_with(operations, extras, relationships);
    build_world_document(document, clauses, extras, false)
}

/// The same fixture with an admitted two-case enum field, used to exercise
/// FR-120's typed enum identity through state keys and sampled transitions.
fn build_world_with_enum_mode(
    operations: Vec<Json>,
    clauses: &str,
) -> Result<World, Vec<fsl_semantics::check::SemanticCheckRefusal>> {
    let mut document: Json =
        serde_json::from_slice(&counters_document_with(operations, false, Vec::new()))
            .expect("the fixture document is JSON");
    let mode = ident("Mode");
    let type_origin = origin(&mode);
    let cases = ["Ready", "Busy"];
    document["constructs"].as_array_mut().unwrap().push(json!({
        "kind": {"module": PACKAGE, "name": "tier"}, "moduleVersion": "1.0.0",
        "construct": {"identity": "none", "shape": "enumeration",
            "members": {"variants": "required"},
            "meaning": fsl_semantics::model::intake::meaning::VARIANT_TYPE}
    }));
    document["types"].as_array_mut().unwrap().push(json!({
        "identity": mode, "displayName": "Mode",
        "kind": {"module": PACKAGE, "name": "tier"}, "roles": [],
        "origin": type_origin, "constraints": [], "extensions": [],
        "unknownPolicy": "reject",
        "variants": cases.iter().map(|case| {
            let identity = ident(&format!("variant/Mode-{case}"));
            json!({"identity": identity, "name": case, "origin": {"source": {
                "sourceIdentity": ident("spec"), "path": "spec.fspec",
                "startLine": 1, "startColumn": 1
            }}})
        }).collect::<Vec<_>>()
    }));
    document["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Counter"))
        .expect("Counter declaration")["fields"]
        .as_array_mut()
        .unwrap()
        .push(wire_field("mode", &mode, "required"));
    build_world_document(
        serde_json::to_vec(&document).expect("the fixture serializes"),
        clauses,
        false,
        true,
    )
}

fn build_world_document(
    document: Vec<u8>,
    clauses: &str,
    extras: bool,
    enum_mode: bool,
) -> Result<World, Vec<fsl_semantics::check::SemanticCheckRefusal>> {
    build_world_document_with_header(document, clauses, "", extras, enum_mode)
}

fn build_world_document_with_header(
    document: Vec<u8>,
    clauses: &str,
    header: &str,
    extras: bool,
    enum_mode: bool,
) -> Result<World, Vec<fsl_semantics::check::SemanticCheckRefusal>> {
    build_world_document_checked(
        document,
        clauses,
        header,
        extras,
        enum_mode,
        CheckMode::Linked,
    )
}

fn build_world_document_checked(
    document: Vec<u8>,
    clauses: &str,
    header: &str,
    extras: bool,
    enum_mode: bool,
    mode: CheckMode,
) -> Result<World, Vec<fsl_semantics::check::SemanticCheckRefusal>> {
    let packages = fsl_model_intake::package_input(
        [document.as_slice()],
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\n{header}\
         model M = \"{PACKAGE}\";\nfunction Noop using v(): Boolean pure {{ true }}\n{clauses}\n",
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", "fr-120"),
        "fr-120.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 parses the unit");
    assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the model selection admits")
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_form(
            &fsl_cst::ParserContext::new(),
            text,
            fsl_cst::SyntaxLimits::default(),
            &filament_exact::Cancel::new(),
        )
    })
    .expect("the kept operation clauses parse");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        built,
        models,
        Vec::new(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the unit assembles");
    let graph = declarations.check(
        mode,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )?;
    Ok(World {
        extras,
        enum_mode,
        package: CheckedPackage::link(graph),
        header: json!({"identity": PACKAGE}),
        packages,
        snapshots: BTreeMap::new(),
    })
}

/// One object of a snapshot: key, `value`, `label` and `next`.
struct Obj<'a>(&'a str, i64, i64, Option<&'a str>);

fn object_json(object: &Obj<'_>, extras: bool, enum_mode: bool) -> Json {
    let next = match object.3 {
        None => json!({"absent": {}}),
        Some(target) => {
            json!({"present": {"reference": {"population": ident("counters"), "key": target}}})
        }
    };
    let mut fields = json!({"value": {"integer": object.1.to_string()},
        "label": {"integer": object.2.to_string()}, "next": next});
    if extras {
        fields["tag"] = json!({"absent": {}});
        fields["id"] = json!({"integer": "0"});
    }
    if enum_mode {
        let case = if object.2 == 0 { "Ready" } else { "Busy" };
        fields["mode"] = json!({"variant": {"type": ident("Mode"), "case": case}});
    }
    json!({"key": object.0, "type": ident("Counter"), "fields": fields})
}

impl World {
    /// A snapshot document `name`, provisioned into this world.
    fn snapshot(
        &mut self,
        name: &str,
        observation: &str,
        anchor: Json,
        objects: &[Obj<'_>],
    ) -> DocumentRef {
        self.snapshot_with(name, observation, anchor, objects, Json::Null)
    }

    /// [`Self::snapshot`] listing `relationships` (a JSON array) when not null.
    fn snapshot_with(
        &mut self,
        name: &str,
        observation: &str,
        anchor: Json,
        objects: &[Obj<'_>],
        relationships: Json,
    ) -> DocumentRef {
        let mut document = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": name},
            "observation": observation, "model": self.header,
            "populations": [{"population": ident("counters"), "complete": true,
                "objects": objects.iter().map(|object| object_json(object, self.extras, self.enum_mode)).collect::<Vec<_>>()}],
        });
        if !anchor.is_null() {
            document["anchor"] = anchor;
        }
        if !relationships.is_null() {
            document["relationships"] = relationships;
        }
        let bytes = document.to_string().into_bytes();
        self.snapshots.insert(
            fsl_semantics::model::observation::document_reference(&bytes)
                .expect("a document names itself"),
            bytes,
        );
        DocumentRef {
            authority: "test".to_owned(),
            identity: name.to_owned(),
        }
    }

    /// The initial snapshot `s0`: `c1` with `value` `value`, anchored
    /// `{initialization, start}`.
    fn start(&mut self, name: &str, objects: &[Obj<'_>]) -> DocumentRef {
        self.snapshot(
            name,
            "current",
            json!({"kind": "initialization", "name": "start"}),
            objects,
        )
    }

    fn model(&self) -> StateModel {
        let bounds = route::bounds();
        let storage = route::builder(route::STORAGE_BYTES);
        StateModel::new(
            self.package.checked().model_selections(),
            self.package
                .checked()
                .scope()
                .types()
                .checked_copy(&bounds, &storage)
                .expect("the route bounds admit the type environment copy"),
            &self.packages,
            ModelNormalizationLimits::default(),
            &bounds,
            &storage,
        )
        .expect("model views")
    }

    /// The reference to `object` of `Counter`, derived from the package's
    /// own universe rule rather than from the simulator.
    fn reference(&self, object: &str) -> ObjectReference {
        let (effective, universe) = declared_type_universe_for(
            self.package.checked().model_selections(),
            &self.packages,
            ModelNormalizationLimits::default(),
            &counter(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("universe derives")
        .expect("Counter is declared");
        crate::object_reference(universe, effective, crate::object_id(object))
    }
}

fn sampler() -> DefinitionRef {
    DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1").expect("a valid DefinitionRef")
}

fn universe(keys: &[&str]) -> Vec<PopulationUniverse> {
    vec![PopulationUniverse {
        population: counters(),
        keys: keys.iter().map(|key| (*key).to_owned()).collect(),
    }]
}

fn request<'a>(
    world: &'a World,
    initial: Vec<DocumentRef>,
    universes: Vec<PopulationUniverse>,
    max_candidates: u64,
) -> ModelSimulationRequest<'a> {
    ModelSimulationRequest {
        input: fsl_eval::simulation::model::ModelCheckInput::source(&world.package),
        packages: &world.packages,
        snapshots: &world.snapshots,
        initial,
        universes,
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits { max_candidates },
            emit: fsl_package::EmitLimits::fixture(),
        },
    }
}

fn system<'w>(world: &'w World, initial: Vec<DocumentRef>, keys: &[&str]) -> ModelSystem<'w> {
    ModelSystem::new(
        request(world, initial, universe(keys), 1_000_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the system admits")
}

/// Projection lookup in `SeenSet` uses the exported evaluator key type and
/// avoids joining its fragments before probing resident or spill storage.
#[trace("FR-1097-AC-9", "FR-126-AC-34")]
#[test]
fn stored_parent_projection_queries_memory_and_spill_seen_sets() {
    use fsl_eval::simulation::model::{
        ModelRowArena, NativeExpansionCandidateDisposition, NativeExpansionPageEvent,
        NativeExpansionPageState, NativeParentOrdinal, NativePostKeyOutcome, NativeRowOrdinal,
        NativeStoredParentRange, NativeStoredParentRow, NativeStoredParentSessionStart,
    };
    use fsl_replay_base::model_check::spill::{Scratch, SeenSet};

    let mut world = world(vec![increment()], "");
    let initial_ref = world.start("projection", &[Obj("c1", 0, 0, None)]);
    let system = self::system(&world, vec![initial_ref], &["c1", "c2"]);
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let initial = system
        .try_initial(&mut ctx)
        .expect("initial state is admitted");
    let arena = ModelRowArena::new();
    let mut meter = || Ok::<(), std::convert::Infallible>(());
    let parent = NativeStoredParentRow::from_model_state(
        NativeParentOrdinal(0),
        &arena,
        &system,
        &initial[0],
        &ctx,
        &mut meter,
    )
    .expect("the parent row and owner are admitted");
    let parents = [parent];
    let mut range = NativeStoredParentRange::new(
        &system,
        &arena,
        &parents,
        &ctx,
        &mut meter,
        NativeRowOrdinal(0),
    )
    .expect("the range binds this model's checked layout");
    let NativeStoredParentSessionStart::Ready(mut session) = range
        .start_next_parent(&mut ctx, 1 << 20, 1 << 20)
        .expect("the native parent preflight completes")
    else {
        panic!("the one-parent range opens its native cursor");
    };
    let page = session.next_page(128, 1 << 20, 1 << 20);
    drop(session);
    assert!(matches!(&page.state, NativeExpansionPageState::Complete));
    let candidate = page
        .events
        .iter()
        .find_map(|event| match event {
            NativeExpansionPageEvent::Candidate(candidate)
                if candidate.disposition == NativeExpansionCandidateDisposition::Successor =>
            {
                Some(candidate)
            }
            _ => None,
        })
        .expect("the increment has a successor");
    let key = match page
        .post_key(&system, candidate, &ctx)
        .expect("the page validates the candidate and projects its key")
    {
        NativePostKeyOutcome::Encoded(key) | NativePostKeyOutcome::Projected(key) => key,
        other => panic!("the fixture state key is exact and bounded: {other:?}"),
    };
    let bytes: Vec<u8> = key.bytes().collect();

    let mut seen = SeenSet::new();
    let mut scratch = None;
    seen.insert(&bytes, 41, None, &mut scratch)
        .expect("the in-memory key is retained");
    assert_eq!(seen.get_projection(&key).unwrap(), Some(41));

    let mut spilled = SeenSet::new();
    let mut scratch = Some(Scratch::create("seen-set").unwrap());
    spilled
        .insert(&bytes, 73, Some(1), &mut scratch)
        .expect("the key is retained in spill storage");
    assert_eq!(spilled.get_projection(&key).unwrap(), Some(73));
    spilled.close().unwrap();
}

#[trace("FR-126-AC-26")]
#[test]
fn try_initial_rechecks_cancellation_after_initial_states_were_read() {
    let mut world = world(vec![], "");
    let start = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![start], &["c1"]);

    assert_eq!(
        system
            .initial_states(&route::root(&route::bounds()))
            .expect("initial states are admitted")
            .len(),
        1
    );

    let bounds = route::cancelled(CancelCause::Requested);
    let failure = system
        .try_initial(&mut route::root(&bounds))
        .expect_err("a later caller's cancellation still applies");
    assert!(matches!(
        failure.stop_record().map(|record| record.cause),
        Some(fsl_foundation::stop_record::StopCause::Cancelled)
    ));
}

// ---------------------------------------------------------------------------
// Reading results
// ---------------------------------------------------------------------------

fn int_field(state: &ModelState, object: &str, name: &str) -> String {
    match state.populations[&counters()][object]
        .fields
        .get(&field(name))
        .map(|value| &**value)
    {
        Some(Value::Integer(value)) => crate::kernel::integer_text(value),
        other => panic!("{object}.{name} is not an integer: {other:?}"),
    }
}

/// The `(value, successor)` pairs of expanding the only initial state.
fn successors_of(system: &ModelSystem<'_>, index: usize) -> Vec<(String, ModelStateView)> {
    let initial = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs");
    let expansion = system
        .successors(&initial[index], &mut route::root(&route::bounds()))
        .expect("the state expands");
    expansion
        .successors
        .into_iter()
        .map(|(transition, state)| {
            let bytes =
                filament_canonical::to_vec(&transition, filament_canonical::Limits::new(1 << 20))
                    .expect("a transition encodes");
            (
                String::from_utf8(bytes).expect("UTF-8"),
                ModelStateView(state.state().clone()),
            )
        })
        .collect()
}

struct ModelStateView(ModelState);

impl ModelStateView {
    fn value(&self, object: &str) -> String {
        int_field(&self.0, object, "value")
    }

    fn objects(&self) -> Vec<&str> {
        self.0.populations[&counters()]
            .keys()
            .map(|key| key.as_ref())
            .collect()
    }
}

fn explore(system: &ModelSystem<'_>) -> Exploration<ModelFinding> {
    explore_under(system, &route::bounds())
}

/// An exploration of `system` under `bounds`.
fn explore_under(
    system: &ModelSystem<'_>,
    bounds: &filament_exact::Bounds,
) -> Exploration<ModelFinding> {
    explore_model(
        system,
        10_000,
        ExplorationLimits::default(),
        || false,
        &mut route::root(bounds),
    )
    .expect("the request is bounded")
}

/// Bounds that admit the model's own values and no clause over the wide
/// literal of [`SMALL_WIDE`] and [`CAN_INC_WIDE`], so a clause evaluation
/// stops where setup does not.
fn starved() -> filament_exact::Bounds {
    route::bounds_of(filament_exact::ValueLimits {
        integer_bits: 9,
        ..route::LIMITS
    })
}

fn stats(exploration: &Exploration<ModelFinding>) -> (usize, usize, usize) {
    match &exploration.outcome {
        Outcome::Exhaustive(stats) => (stats.states, stats.transitions, stats.depth),
        other => panic!("expected an exhaustive run, got {other:?}"),
    }
}

fn expected_transition(operation: &str, receiver: &ObjectReference, arguments: &[&str]) -> String {
    let receiver = {
        let enc = format!(
            r#"{{"identity":"{}","object_type":{},"type":"reference","universe":{}}}"#,
            receiver.object().as_str(),
            crate::support::ids::effective_json(receiver.object_type()),
            crate::support::ids::node_json(receiver.universe().root_type()),
        );
        enc
    };
    format!(
        r#"{{"arguments":[{}],"operation":{},"receiver":{receiver},"type":"transition"}}"#,
        arguments.join(","),
        serde_json::to_string(&operation_text(operation)).expect("a JSON string"),
    )
}

fn int_arg(value: i64) -> String {
    format!(r#"{{"type":"integer","value":"{value}"}}"#)
}

// ---------------------------------------------------------------------------
// TC-471: successors, state key
// ---------------------------------------------------------------------------

/// FR-120-AC-1 (TC-471): `increment()` over `s0` has three successors with
/// the receiver apart from the (empty) arguments, and `label` and `next`
/// keep their values.
#[trace("TC-471", "FR-120-AC-1")]
#[test]
fn an_unconstrained_increment_has_one_successor_per_value() {
    let mut world = world(vec![increment()], "");
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![s0], &["c1", "c2"]);

    let successors = successors_of(&system, 0);
    let identity = expected_transition("increment", &world.reference("c1"), &[]);
    let mut values: Vec<String> = successors
        .iter()
        .map(|(_, state)| state.value("c1"))
        .collect();
    values.sort();
    assert_eq!(values, ["0", "1", "2"]);
    for (transition, state) in &successors {
        assert_eq!(transition, &identity);
        assert_eq!(int_field(&state.0, "c1", "label"), "0");
        assert!(!state.0.populations[&counters()]["c1"]
            .fields
            .contains_key(&field("next")));
    }
}

/// FR-120-AC-1 (TC-471): a postcondition leaves only `v1`; a precondition
/// removes the `increment` successors of `v2` and keeps three at `v0`, `v1`.
#[trace("TC-471", "FR-120-AC-1")]
#[test]
fn increment_contracts_select_successors() {
    let post = "post Inc using v on M::Counter::increment { self.value - pre(self.value) = 1 }";
    let mut world = world(vec![increment()], post);
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = self::system(&world, vec![s0], &["c1", "c2"]);
    let successors = successors_of(&system, 0);
    assert_eq!(successors.len(), 1);
    assert_eq!(successors[0].1.value("c1"), "1");

    let pre = "pre CanInc using v on M::Counter::increment { self.value < 2 }";
    let mut world = self::world(vec![increment()], pre);
    let docs = [
        world.start("v0", &[Obj("c1", 0, 0, None)]),
        world.start("v1", &[Obj("c1", 1, 0, None)]),
        world.start("v2", &[Obj("c1", 2, 0, None)]),
    ];
    let system = self::system(&world, docs.to_vec(), &["c1", "c2"]);
    let by_value: BTreeMap<String, usize> = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs")
        .iter()
        .enumerate()
        .map(|(index, state)| (int_field(state.state(), "c1", "value"), index))
        .collect();
    assert_eq!(successors_of(&system, by_value["0"]).len(), 3);
    assert_eq!(successors_of(&system, by_value["1"]).len(), 3);
    assert_eq!(successors_of(&system, by_value["2"]).len(), 0);
}

/// FR-120-AC-2 (TC-471): `setTo(n: Int[0, 2])` has one successor per `n`,
/// each receiver its own identity, and two preconditions both must hold.
#[trace("TC-471", "FR-120-AC-2")]
#[test]
fn arguments_come_from_the_parameter_domain_and_preconditions_conjoin() {
    let set_to = operation(
        "setTo",
        &[("n", &ident("Level"))],
        None,
        frame(&["value"], false, false),
    );
    let clauses = "post SetsIt using v on M::Counter::setTo { self.value - n = 0 }";
    let mut world = world(vec![set_to.clone()], clauses);
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = self::system(&world, vec![s0], &["c1", "c2"]);
    let successors = successors_of(&system, 0);
    let c1 = world.reference("c1");
    let mut transitions: Vec<String> = successors.iter().map(|(t, _)| t.clone()).collect();
    transitions.sort();
    let expected: Vec<String> = (0..3)
        .map(|n| expected_transition("setTo", &c1, &[&int_arg(n)]))
        .collect();
    assert_eq!(transitions, expected);

    let mut world = self::world(vec![set_to.clone()], clauses);
    let both = world.start("both", &[Obj("c1", 0, 0, None), Obj("c2", 0, 0, None)]);
    let system = self::system(&world, vec![both], &["c1", "c2"]);
    let successors = successors_of(&system, 0);
    let receivers: std::collections::BTreeSet<String> = successors
        .iter()
        .map(|(transition, _)| transition.clone())
        .collect();
    assert_eq!(receivers.len(), 6, "each receiver gives its own identity");

    let guarded = "pre A using v on M::Counter::setTo { self.value >= 1 }\n\
                   pre B using v on M::Counter::setTo { self.value <= 1 }";
    let mut world = self::world(vec![set_to], guarded);
    let docs = [
        world.start("v0", &[Obj("c1", 0, 0, None)]),
        world.start("v1", &[Obj("c1", 1, 0, None)]),
        world.start("v2", &[Obj("c1", 2, 0, None)]),
    ];
    let system = self::system(&world, docs.to_vec(), &["c1"]);
    let counts: BTreeMap<String, usize> = (0..3)
        .map(|index| {
            (
                int_field(
                    system
                        .try_initial(&mut route::root(&route::bounds()))
                        .expect("the fixture native initial domain constructs")[index]
                        .state(),
                    "c1",
                    "value",
                ),
                successors_of(&system, index)
                    .into_iter()
                    .map(|(transition, _)| transition)
                    .collect::<std::collections::BTreeSet<_>>()
                    .len(),
            )
        })
        .collect();
    assert_eq!(counts["0"], 0);
    assert_eq!(counts["1"], 3);
    assert_eq!(counts["2"], 0);
}

/// FR-120-AC-3 (TC-471): `spawn()` creates `c2` under every value of its
/// fields, and `remove()` deletes any closed subset of the objects.
#[trace("TC-471", "FR-120-AC-3")]
#[test]
fn creation_and_deletion_candidates_are_closed_and_framed() {
    let spawn = operation("spawn", &[], None, frame(&[], true, false));
    let mut world = world(vec![spawn], "");
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = self::system(&world, vec![s0], &["c1", "c2"]);
    let successors = successors_of(&system, 0);
    assert_eq!(successors.len(), 1 + 18);
    assert_eq!(
        successors
            .iter()
            .filter(|(_, state)| state.objects() == ["c1"])
            .count(),
        1
    );
    assert_eq!(
        successors
            .iter()
            .filter(|(_, state)| state.objects() == ["c1", "c2"])
            .count(),
        18
    );

    let remove = operation("remove", &[], None, frame(&[], false, true));
    let mut world = self::world(vec![remove], "");
    let linked = world.start(
        "linked",
        &[Obj("c1", 0, 0, Some("c2")), Obj("c2", 0, 0, None)],
    );
    let system = self::system(&world, vec![linked], &["c1", "c2"]);
    let successors = successors_of(&system, 0);
    let c1 = expected_transition("remove", &world.reference("c1"), &[]);
    let c2 = expected_transition("remove", &world.reference("c2"), &[]);
    let kept = |receiver: &str| -> Vec<Vec<String>> {
        let mut sets: Vec<Vec<String>> = successors
            .iter()
            .filter(|(transition, _)| transition == receiver)
            .map(|(_, state)| state.objects().iter().map(|s| (*s).to_owned()).collect())
            .collect();
        sets.sort();
        sets
    };
    // Deleting {c2} alone leaves c1.next dangling and is no candidate.
    let expected: Vec<Vec<String>> =
        vec![vec![], vec!["c1".into(), "c2".into()], vec!["c2".into()]];
    assert_eq!(kept(&c1), expected);
    assert_eq!(kept(&c2), expected);
    assert_eq!(successors.len(), 6);
}

/// FR-120-AC-4 (TC-471): the state key of `s0` is FR-181's envelope with the
/// population's objects as records, the `U` and `E` of the reference admission
/// gives `c1`, and a changed field changes the key.
#[trace("TC-471", "FR-120-AC-4")]
#[test]
fn the_state_key_is_the_simulation_state_envelope() {
    let mut world = world(vec![increment()], "");
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let s0_label = world.start("s0-label", &[Obj("c1", 0, 1, None)]);
    let s0_next = world.start("s0-next", &[Obj("c1", 0, 0, Some("c1"))]);
    let system = self::system(&world, vec![s0.clone(), s0_label, s0_next], &["c1", "c2"]);
    let model = world.model();
    let (state, _) = model
        .admit_initial(
            &world.snapshots,
            &s0,
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("s0 admits");
    let observation = model
        .observation(
            &state,
            s0.clone(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the observation builds");
    let reference = world.reference("c1");
    assert!(
        observation.environment.objects().contains(&reference),
        "admission gives c1 the universe and type the key reads"
    );

    let initial = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs");
    let bytes = |index: usize| -> String {
        let key = system.key(&initial[index]);
        String::from_utf8(
            filament_canonical::to_vec(&key, filament_canonical::Limits::new(1 << 20))
                .expect("encodes"),
        )
        .expect("UTF-8")
    };
    // FSpec FR-181: an absent presence-optional field is a plain `null`
    // entry; a present one is its bare encoded value.
    let own = json!({"type": "reference",
        "universe": crate::support::ids::node_json(reference.universe().root_type()),
        "object_type": crate::support::ids::effective_json(reference.object_type()),
        "identity": "c1"});
    let record = |label: i64, next: Json| {
        json!({"type": "record", "name": counter_text(), "fields": [
            {"name": "value", "value": {"type": "integer", "value": "0"}},
            {"name": "label", "value": {"type": "integer", "value": label.to_string()}},
            {"name": "next", "value": next}]})
    };
    let envelope = |label: i64, next: Json| {
        let empty = json!({"type": "map", "entries": []});
        json!({"type": "simulation-state",
            "semantic": {"type": "map", "entries": [{
                "key": {"type": "text", "value": population_text()},
                "value": {"type": "map", "entries": [{
                    "key": {"type": "reference",
                        "universe": crate::support::ids::node_json(reference.universe().root_type()),
                        "object_type": crate::support::ids::effective_json(reference.object_type()),
                        "identity": "c1"},
                    "value": record(label, next)}]}}]},
            "control": empty, "queues": empty, "roles": empty, "observations": empty,
            "bounds": empty, "memory": empty})
    };
    let canonical = |value: Json| -> String {
        let read = filament_canonical::read(value.to_string().as_bytes(), u64::MAX).expect("reads");
        String::from_utf8(
            filament_canonical::to_vec(&read, filament_canonical::Limits::new(1 << 20))
                .expect("encodes"),
        )
        .expect("UTF-8")
    };
    assert_ne!(bytes(0), bytes(1), "label 1 is a different key");
    let keys = [bytes(0), bytes(1), bytes(2)];
    for (label, next) in [(0, Json::Null), (1, Json::Null), (0, own)] {
        let expected = canonical(envelope(label, next));
        assert!(keys.contains(&expected), "no key equals {expected}");
    }
}

/// FR-101-AC-21 (TC-1417): the checked bounded scalar layout is a bijection
/// with canonical model-state bytes over 201 states reached from one root.
#[trace("TC-1417", "FR-101-AC-21")]
#[test]
fn checked_packed_states_round_trip_to_the_same_canonical_keys() {
    const LAST: u64 = 200;
    let clauses = format!(
        "pre CanInc using v on M::Counter::increment {{ self.value < {LAST} }}\n\
         post Inc using v on M::Counter::increment {{ self.value - pre(self.value) = 1 }}"
    );
    let mut world = world_with_level_bound(vec![increment()], &clauses, LAST);
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1", "c2"]);
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let layout = system
        .packed_layout(&ctx)
        .expect("the layout is formed within the route bounds")
        .expect("bounded fields and finite object universes have a layout");
    let mut initial = system
        .try_initial(&mut ctx)
        .expect("the fixture native initial domain constructs");
    assert_eq!(initial.len(), 1, "only the lower endpoint is seeded");
    let mut state = initial.pop().expect("the initial state");
    let mut records = Vec::new();

    for expected in 0..=LAST {
        assert_eq!(
            int_field(state.state(), "c1", "value"),
            expected.to_string()
        );
        let packed = system
            .pack_state(&state, &ctx)
            .expect("the state packs within the route bounds")
            .expect("the reached state is in the layout");
        let (_, key) = system
            .state_key(&state, Default::default(), &ctx)
            .expect("the reached state has a canonical key");
        let unpacked = layout
            .unpack(&packed, ctx.bounds(), ctx.builder())
            .expect("the packed state unpacks within the route bounds")
            .expect("packed state unpacks");
        assert_eq!(int_field(&unpacked, "c1", "value"), expected.to_string());
        assert_eq!(
            system
                .packed_state_key(&packed, &ctx)
                .expect("canonical key")
                .expect("the packed state is in the layout")
                .as_bytes(),
            key.as_bytes(),
        );
        records.push((packed, key));

        let mut successors = system
            .successors(&state, &mut ctx)
            .expect("the checked counter expands")
            .successors;
        if expected == LAST {
            assert!(successors.is_empty(), "the upper endpoint is terminal");
        } else {
            assert_eq!(successors.len(), 1, "one checked step from {expected}");
            let (_, next) = successors.pop().expect("the next counter state");
            state = next;
        }
    }
    for (left, (left_packed, left_key)) in records.iter().enumerate() {
        for (right, (right_packed, right_key)) in records.iter().enumerate() {
            assert_eq!(
                left_packed == right_packed,
                left_key.as_bytes() == right_key.as_bytes(),
                "counter values {left} and {right}",
            );
        }
    }
}

#[trace("TC-1417", "FR-101-AC-22")]
#[test]
fn typed_product_directory_restores_original_sharing_for_a_checked_write() {
    use std::panic::{catch_unwind, AssertUnwindSafe};
    use std::sync::Arc;

    let mut document: Json =
        serde_json::from_slice(&counters_document(vec![increment()], false)).expect("fixture JSON");
    let types = document["types"]
        .as_array_mut()
        .expect("the declared types");
    let counter = types
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Counter"))
        .expect("Counter declaration");
    counter["fields"]
        .as_array_mut()
        .expect("Counter fields")
        .retain(|field| field["name"] != "next");
    counter["fields"]
        .as_array_mut()
        .expect("Counter fields")
        .push(wire_field(
            "zz_enabled",
            "ix://filament/native/Boolean",
            "required",
        ));
    let mut world = build_world_document(
        serde_json::to_vec(&document).expect("fixture serializes"),
        "post Inc using v on M::Counter::increment { self.value - pre(self.value) = 1 }",
        false,
        false,
    )
    .expect("the scalar counter checks");
    let mut initial = object_json(&Obj("c1", 0, 0, None), false, false);
    initial["fields"]
        .as_object_mut()
        .expect("counter fields")
        .remove("next");
    initial["fields"]["zz_enabled"] = json!({"boolean": true});
    let root = store_counter_snapshot(&mut world, "s0", initial);
    let system = system(&world, vec![root], &["c1"]);
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let mut donor = system
        .try_initial(&mut ctx)
        .expect("native initial state")
        .remove(0);
    let (_, mut state) = system
        .successors(&donor, &mut ctx)
        .expect("the root expands")
        .successors
        .remove(0);

    // A checked successor commits its origins as a delta. A subsequent
    // native cell assignment, even of the same value, also creates a
    // negative-write mask for that actual holder.
    let (population, objects) = state
        .state()
        .populations
        .iter()
        .next()
        .expect("the state population");
    let object = objects.get("c1").expect("the counter");
    let (field, value) = object
        .fields
        .iter()
        .find(|(field, _)| field.node == ident("Counter/value"))
        .expect("the admitted value field");
    let cell = fsl_eval::simulation::model::Cell {
        population: population.clone(),
        key: "c1".to_owned(),
        field: field.clone(),
        name: "value".to_owned(),
    };
    let value = value.clone();
    state.set_product_test_cell(&cell, value);

    // Preserve an existing sharer so the next write must copy the population.
    let shared = state.clone();
    let population = Arc::as_ptr(
        state
            .state()
            .populations
            .values()
            .next()
            .expect("state population"),
    );
    let donor_population = Arc::as_ptr(
        donor
            .state()
            .populations
            .values()
            .next()
            .expect("donor population"),
    );
    let count = Arc::strong_count(
        shared
            .state()
            .populations
            .values()
            .next()
            .expect("shared population"),
    );
    let original_object = shared
        .state()
        .populations
        .values()
        .next()
        .expect("shared population")
        .get("c1")
        .expect("shared object");
    let object_count = Arc::strong_count(original_object);
    let (original_indices, original_writes) = shared
        .product_test_origin_custody()
        .expect("the checked successor has its original admission");
    let original_writes = original_writes.expect("the native cell assignment has a write mask");
    assert!(original_writes.contains(&(cell.population, cell.key, cell.field)));
    let (_, key) = system
        .state_key(&state, Default::default(), &ctx)
        .expect("native key");
    let provenance = state.provenance().clone();
    let (_, expected) = system
        .successors(&state, &mut ctx)
        .expect("native copy-on-write")
        .successors
        .remove(0);
    let denied = |native: &fsl_eval::simulation::model::ModelSimState| {
        system
            .actions_with_budget(
                native,
                Default::default(),
                &mut route::root_with_storage(&bounds, 0),
            )
            .expect_err("the native expansion has no builder or pending allowance")
    };
    let native_denial = denied(&state);
    assert!(matches!(
        &native_denial,
        fsl_eval::simulation::model::ModelKeyExpansionError::Expansion(stop)
            if stop.stop_record().is_some_and(|record|
                record.cause == fsl_foundation::stop_record::StopCause::StorageLimit)
    ));

    let conversion = system.product_packing_conversion_bytes(&donor);
    assert!(system
        .prepare_product_directory(&state, &donor, conversion - 1)
        .is_none());
    assert_eq!(
        Arc::strong_count(shared.state().populations.values().next().unwrap()),
        count
    );
    let mut packed = system
        .prepare_product_directory(&state, &donor, conversion)
        .expect("the ordinary native row can be backed after refusal")
        .retain(&mut state);
    assert!(state.state().populations.is_empty());

    let interrupted = catch_unwind(AssertUnwindSafe(|| {
        system.with_restored_product_state(&mut state, &mut donor, &mut packed, |_| {
            panic!("exercise restoration cleanup")
        });
    }));
    assert!(interrupted.is_err());
    assert!(state.state().populations.is_empty());
    assert_eq!(
        Arc::as_ptr(donor.state().populations.values().next().unwrap()),
        donor_population
    );
    let packed_denial =
        system.with_restored_product_state(&mut state, &mut donor, &mut packed, denied);
    let fsl_eval::simulation::model::ModelKeyExpansionError::Expansion(native_denial) =
        native_denial
    else {
        panic!("a native storage refusal")
    };
    let fsl_eval::simulation::model::ModelKeyExpansionError::Expansion(packed_denial) =
        packed_denial
    else {
        panic!("a restored storage refusal")
    };
    assert_eq!(native_denial, packed_denial);

    let mut actual =
        system.with_restored_product_state(&mut state, &mut donor, &mut packed, |restored| {
            let handle = restored
                .state()
                .populations
                .values()
                .next()
                .expect("restored population");
            assert_eq!(Arc::as_ptr(handle), population);
            assert_eq!(Arc::strong_count(handle), count);
            let object = handle.get("c1").expect("restored object");
            assert!(Arc::ptr_eq(object, original_object));
            assert_eq!(Arc::strong_count(object), object_count);
            assert_eq!(restored.provenance(), &provenance);
            let (indices, writes) = restored
                .product_test_origin_custody()
                .expect("restored origin");
            assert!(indices.shares_storage_with(original_indices));
            assert!(Arc::ptr_eq(
                writes.expect("restored native writes"),
                original_writes
            ));
            let encodes = system.canonical_encode_count();
            let (_, restored_key) = system
                .state_key(restored, Default::default(), &ctx)
                .expect("the restored key");
            assert_eq!(restored_key.as_bytes(), key.as_bytes());
            assert_eq!(
                system.canonical_encode_count(),
                encodes,
                "retention preserves the warm memo"
            );
            system
                .successors(restored, &mut ctx)
                .expect("restored copy-on-write")
                .successors
                .remove(0)
                .1
        });
    assert_eq!(actual.provenance(), expected.provenance());
    assert_eq!(
        actual.required_anchor().unwrap(),
        expected.required_anchor().unwrap()
    );
    assert_eq!(int_field(shared.state(), "c1", "value"), "1");
    assert_eq!(int_field(actual.state(), "c1", "value"), "2");
    assert_eq!(
        system
            .state_key(&actual, Default::default(), &ctx)
            .unwrap()
            .0,
        system
            .state_key(&expected, Default::default(), &ctx)
            .unwrap()
            .0,
    );
    assert!(state.state().populations.is_empty());
    assert_eq!(
        Arc::as_ptr(donor.state().populations.values().next().unwrap()),
        donor_population
    );
    drop(packed);
    let mut reused = system
        .prepare_product_directory(&actual, &donor, conversion)
        .expect("the next checked state fits the same workspace")
        .retain(&mut actual);
    system.with_restored_product_state(&mut actual, &mut donor, &mut reused, |restored| {
        assert_eq!(int_field(restored.state(), "c1", "value"), "2");
    });
}

/// FR-101-AC-21 (TC-1417): unbounded fields use canonical bytes as the retained
/// representation and restore to the same checked state identity.
#[trace("TC-1417", "FR-101-AC-21")]
#[test]
fn unbounded_model_states_retain_and_restore_the_canonical_byte_fallback() {
    let mut world = world_with_unbounded_fields(Vec::new());
    let initial = world.start("unbounded", &[Obj("c1", 1, 0, None)]);
    let system = self::system(&world, vec![initial], &["c1"]);
    let state = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs")
        .remove(0);
    assert!(system
        .packed_layout(&route::root(&route::bounds()))
        .expect("the layout forms within the route bounds")
        .is_none());

    let retained = system
        .packed_state(&state, &route::root(&route::bounds()))
        .expect("packing stays within the route bounds")
        .expect("canonical bytes cover model states without a finite layout");
    let restored = system
        .restore_packed_state(&retained, &route::root(&route::bounds()))
        .expect("the model recognizes its retained snapshot")
        .expect("the retained canonical bytes restore");
    assert_eq!(
        system
            .state_key(
                &restored,
                Default::default(),
                &route::root(&route::bounds())
            )
            .expect("restored key")
            .0,
        system
            .state_key(&state, Default::default(), &route::root(&route::bounds()))
            .expect("source key")
            .0,
    );
    assert_eq!(restored.provenance(), state.provenance());
}

/// FR-101-AC-21 (TC-1417): a state that lies outside a finite layout falls
/// back to canonical bytes, and exploration coalesces only exact key matches.
#[trace("TC-1417", "FR-101-AC-21")]
#[test]
fn finite_layout_fallback_states_coalesce_by_exact_canonical_identity() {
    let mut world = build_world_with(Vec::new(), "", false, vec![link_relationship()])
        .expect("the relationship fixture checks");
    let objects = [Obj("c1", 0, 0, None), Obj("c2", 0, 0, None)];
    let anchor = || json!({"kind": "initialization", "name": "start"});
    let initial = vec![
        world.snapshot_with(
            "outside-a",
            "current",
            anchor(),
            &objects,
            link_between("c1", "c2"),
        ),
        world.snapshot_with(
            "outside-b",
            "current",
            anchor(),
            &objects,
            link_between("c1", "c2"),
        ),
        world.start("inside-layout", &objects),
    ];
    let system = self::system(&world, initial, &["c1", "c2"]);
    assert!(system
        .packed_layout(&route::root(&route::bounds()))
        .expect("the layout forms within the route bounds")
        .is_some());

    let states = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs");
    assert_eq!(states.len(), 3);
    let keys: Vec<_> = states
        .iter()
        .map(|state| {
            system
                .state_key(state, Default::default(), &route::root(&route::bounds()))
                .expect("key")
                .0
        })
        .collect();
    let outside: Vec<_> = states
        .iter()
        .zip(&keys)
        .filter(|(state, _)| !state.state().extents.is_empty())
        .map(|(_, key)| key)
        .collect();
    let inside: Vec<_> = states
        .iter()
        .zip(&keys)
        .filter(|(state, _)| state.state().extents.is_empty())
        .map(|(_, key)| key)
        .collect();
    assert_eq!(
        outside.len(),
        2,
        "both linked states lie outside the layout"
    );
    assert_eq!(inside.len(), 1, "the unlinked state lies inside the layout");
    assert_eq!(outside[0], outside[1], "duplicate extents have equal keys");
    assert_ne!(
        outside[0], inside[0],
        "extents produce a distinct exact key"
    );

    for state in &states {
        assert_eq!(
            system
                .pack_state(state, &route::root(&route::bounds()))
                .expect("packing stays within the route bounds")
                .is_none(),
            !state.state().extents.is_empty(),
            "only states with extents need the canonical-byte fallback"
        );
        let retained = system
            .packed_state(state, &route::root(&route::bounds()))
            .expect("packing stays within the route bounds")
            .expect("fallback retains every encodable model state");
        let restored = system
            .restore_packed_state(&retained, &route::root(&route::bounds()))
            .expect("the system recognizes the fallback snapshot")
            .expect("canonical bytes restore the state with extents");
        assert_eq!(
            system
                .state_key(
                    &restored,
                    Default::default(),
                    &route::root(&route::bounds())
                )
                .expect("key")
                .0,
            system
                .state_key(state, Default::default(), &route::root(&route::bounds()))
                .expect("key")
                .0,
        );
    }

    assert_eq!(
        stats(&explore(&system)).0,
        2,
        "the explorer merges equal canonical keys and keeps a distinct key"
    );
}

fn counter_text() -> String {
    format!(r#"{{"node":"{}","package":"{PACKAGE}"}}"#, ident("Counter"))
}

fn population_text() -> String {
    format!(
        r#"{{"node":"{}","package":"{PACKAGE}"}}"#,
        ident("counters")
    )
}

// ---------------------------------------------------------------------------
// TC-472: exploration, findings, stops
// ---------------------------------------------------------------------------

const SMALL: &str = "invariant Small using v on M::Counter at current { self.value < 2 }";
const CAN_INC: &str = "pre CanInc using v on M::Counter::increment { self.value < 2 }";
const SMALL_WIDE: &str = "invariant Small using v on M::Counter at current { self.value < 1000 }";
const CAN_INC_WIDE: &str = "pre CanInc using v on M::Counter::increment { self.value < 1000 }";
const INC: &str = "post Inc using v on M::Counter::increment { self.value - pre(self.value) = 1 }";

fn clauses(parts: &[&str]) -> String {
    parts.join("\n")
}

fn handler(name: &str) -> SelectedAnchor {
    SelectedAnchor {
        kind: AnchorKind::Handler,
        name: operation_text(name),
    }
}

/// FR-120-AC-5 (TC-472): the violating state is recorded, kept and expanded.
#[trace("TC-472", "FR-120-AC-5")]
#[test]
fn an_invariant_violation_is_a_finding_and_exploration_continues() {
    let mut world = world(vec![increment()], &clauses(&[CAN_INC, INC, SMALL]));
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = self::system(&world, vec![s0], &["c1", "c2"]);
    let exploration = explore(&system);
    assert_eq!(stats(&exploration), (3, 2, 2));
    assert_eq!(exploration.findings.len(), 1);
    let entry = &exploration.findings[0];
    assert_eq!(entry.depth, 2);
    let [ModelFinding::InvariantViolated {
        clause,
        self_object,
        anchor,
    }] = entry.findings.as_slice()
    else {
        panic!(
            "exactly one invariant violation is retained: {:?}",
            entry.findings
        );
    };
    assert_eq!(clause, "Small");
    assert_eq!(*self_object, world.reference("c1"));
    assert_eq!(*anchor, handler("increment"));

    let reset = operation("reset", &[], None, frame(&["value"], false, false));
    let reset_post = "post Zero using v on M::Counter::reset { self.value <= 0 }";
    let mut world = self::world(
        vec![increment(), reset],
        &clauses(&[CAN_INC, INC, SMALL, reset_post]),
    );
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = self::system(&world, vec![s0], &["c1", "c2"]);
    let exploration = explore(&system);
    assert_eq!(
        stats(&exploration),
        (3, 5, 2),
        "v2 is expanded, reaching v0"
    );
}

/// FR-120-AC-5 (TC-472): `s0`'s findings carry the initialization anchor.
#[trace("TC-472", "FR-120-AC-5")]
#[test]
fn the_initial_state_is_anchored_to_its_initialization() {
    let mut world = world(
        vec![increment()],
        "invariant Zero using v on M::Counter at current { self.value > 0 }",
    );
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = self::system(&world, vec![s0], &["c1"]);
    let findings = system
        .successors(
            &system
                .try_initial(&mut route::root(&route::bounds()))
                .expect("the fixture native initial domain constructs")[0],
            &mut route::root(&route::bounds()),
        )
        .expect("expands")
        .findings;
    let [ModelFinding::InvariantViolated {
        clause,
        self_object,
        anchor,
    }] = findings.as_slice()
    else {
        panic!("exactly one invariant violation is retained: {findings:?}");
    };
    assert_eq!(clause, "Zero");
    assert_eq!(*self_object, world.reference("c1"));
    assert_eq!(
        *anchor,
        SelectedAnchor {
            kind: AnchorKind::Initialization,
            name: "start".to_owned()
        }
    );
}

fn exhausted() -> CatalogCode {
    CatalogCode::new("resource_exhausted", "insufficient-next-charge")
}

/// FR-120-AC-6 (TC-472): bounds that admit no clause value leave the invariant
/// undetermined, or stops the run when a precondition cannot be decided; a
/// small candidate bound stops the run.
#[trace("TC-472", "FR-120-AC-6")]
#[test]
fn an_exhausted_budget_is_undetermined_or_stops_the_run() {
    let mut world = world(vec![increment()], SMALL_WIDE);
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = self::system(&world, vec![s0], &["c1", "c2"]);
    let exploration = explore_under(&system, &starved());
    assert_eq!(stats(&exploration).0, 3);
    assert_eq!(exploration.findings.len(), 3);
    for entry in &exploration.findings {
        let [ModelFinding::InvariantUndetermined {
            clause,
            self_object,
            evaluation,
            ..
        }] = &entry.findings[..]
        else {
            panic!("one undetermined invariant per state: {:?}", entry.findings)
        };
        assert_eq!(clause, "Small");
        assert_eq!(self_object, &world.reference("c1"));
        assert!(matches!(
            evaluation.as_ref(),
            ClauseOutcome::KernelStopped(_)
        ));
        assert_eq!(evaluation.incomplete_code(), Some(exhausted()));
    }

    let mut world = self::world(vec![increment()], CAN_INC_WIDE);
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = self::system(&world, vec![s0], &["c1", "c2"]);
    let exploration = explore_under(&system, &starved());
    let Outcome::Stopped {
        cause, frontier, ..
    } = &exploration.outcome
    else {
        panic!("expected a stopped run, got {:?}", exploration.outcome)
    };
    assert_eq!(*cause, exhausted());
    assert_eq!(frontier.len(), 1);
    assert_eq!(
        exploration.outcome.category(),
        filament_semantic_value::catalog::Category::Incomplete
    );

    let mut world = self::world(vec![increment()], "");
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let bounded = ModelSystem::new(
        request(&world, vec![s0], universe(&["c1", "c2"]), 2),
        &mut route::root(&route::bounds()),
    )
    .expect("admits");
    let exploration = explore(&bounded);
    assert!(
        matches!(&exploration.outcome, Outcome::Stopped { cause, .. } if *cause == exhausted()),
        "{:?}",
        exploration.outcome
    );
}

fn refusal_of(failure: Option<AdmissionFailure>) -> (Code, &'static str) {
    match failure {
        Some(AdmissionFailure::Refused(record)) => (
            Code::from_code(record.catalog.code()).expect("known admission catalog code"),
            record.catalog.cause(),
        ),
        other => panic!("expected a refusal, got {other:?}"),
    }
}

fn admit_replay<'a>(
    request: &ModelSimulationRequest<'a>,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<ModelSystem<'a>, FiniteReplayAdmissionError> {
    ModelSystem::for_finite_replay(
        request.input.clone(),
        request.packages,
        request.snapshots,
        &request.initial,
        &request.universes,
        request.limits,
        ctx,
    )
}

/// Finite replay admission and the request copy it hands a worker both stop
/// on a cancelled handle with the original cause, and complete on a live one.
#[trace("FR-125-AC-8", "FR-255-AC-69")]
#[test]
fn finite_replay_admission_and_its_request_copy_stop_on_a_cancelled_handle() {
    let mut world = world(vec![increment()], "");
    let start = world.start("start", &[Obj("c1", 0, 0, None)]);
    let request = request(
        &world,
        vec![start],
        universe(&["c1", "c2", "c3"]),
        1_000_000,
    );
    let cancelled = route::cancelled(filament_exact::CancelCause::Deadline);
    let Some(FiniteReplayAdmissionError::Setup(stop)) =
        admit_replay(&request, &mut route::root(&cancelled)).err()
    else {
        panic!("a cancelled handle stops finite replay admission");
    };
    assert!(
        matches!(
            &stop,
            PolicyStateError::Stopped(record)
                if record.cause == fsl_foundation::stop_record::StopCause::Deadline
        ),
        "{stop:?}"
    );

    let model = admit_replay(&request, &mut route::root(&route::bounds())).expect("admitted");
    assert!(matches!(
        model
            .finite_replay_simulation(&route::root(&cancelled))
            .err(),
        Some(PolicyStateError::Stopped(record))
            if record.cause == fsl_foundation::stop_record::StopCause::Deadline
    ));
    let copy = model
        .finite_replay_simulation(&route::root(&route::bounds()))
        .expect("the request copies");
    assert_eq!(copy.universes[0].keys, request.universes[0].keys);
}

/// A single complete snapshot supplies both the initial state and the universe;
/// a one-byte builder stops setup before the copy, and a funded one admits it.
#[trace("FR-255-AC-70")]
#[test]
fn finite_replay_universe_admission_stops_on_a_short_storage_bound() {
    let mut world = world(vec![increment()], "");
    let keys: Vec<_> = (1..=1500).map(|n| format!("c{n:04}")).collect();
    let objects: Vec<_> = keys.iter().map(|key| Obj(key, 0, 0, None)).collect();
    let start = world.start("start", &objects);
    let simulation = request(
        &world,
        vec![start],
        vec![PopulationUniverse {
            population: counters(),
            keys: keys.clone(),
        }],
        1_000_000,
    );
    let bounds = route::bounds();
    let Some(FiniteReplayAdmissionError::Setup(PolicyStateError::Stopped(stop))) =
        admit_replay(&simulation, &mut route::root_with_storage(&bounds, 1)).err()
    else {
        panic!("a one-byte builder stops setup before the universe copy");
    };
    assert!(
        matches!(
            stop.cause,
            fsl_foundation::stop_record::StopCause::StorageLimit
        ),
        "{stop:?}"
    );
    let admitted = admit_replay(&simulation, &mut route::root(&bounds)).expect("funded");
    assert!(admitted.has_initial_state());
}

/// FR-120-AC-7 (TC-472): the checks `ModelSystem::new` makes, in order.
#[trace("TC-472", "FR-120-AC-7")]
#[test]
fn a_system_refuses_what_is_not_an_initialization_or_not_in_its_universe() {
    let mut world = world(vec![increment()], "");
    let pre = world.snapshot(
        "pre",
        "pre",
        json!({"kind": "initialization", "name": "start"}),
        &[Obj("c1", 0, 0, None)],
    );
    let validate = world.snapshot(
        "validate",
        "current",
        json!({"kind": "handler", "name": "validate"}),
        &[Obj("c1", 0, 0, None)],
    );
    let other = world.snapshot(
        "other",
        "current",
        json!({"kind": "other", "name": "x"}),
        &[Obj("c1", 0, 0, None)],
    );
    let c3 = world.start("c3", &[Obj("c3", 0, 0, None)]);
    let ok = world.start("ok", &[Obj("c1", 0, 0, None)]);
    let new = |world: &World, initial: DocumentRef, universes| {
        ModelSystem::new(
            request(world, vec![initial], universes, 1000),
            &mut route::root(&route::bounds()),
        )
        .err()
    };
    assert_eq!(
        refusal_of(new(&world, pre, universe(&["c1", "c2"]))),
        (Code::WrongSnapshot, "wrong-observation")
    );
    assert_eq!(
        refusal_of(new(&world, validate, universe(&["c1", "c2"]))),
        (Code::WrongSnapshot, "wrong-anchor")
    );
    assert_eq!(
        refusal_of(new(&world, other, universe(&["c1", "c2"]))),
        (Code::InvalidRuntimeInput, "wrong-value-kind")
    );
    assert_eq!(
        refusal_of(new(&world, c3, universe(&["c1", "c2"]))),
        (Code::InvalidRuntimeInput, "invalid-value")
    );
    assert_eq!(
        refusal_of(new(&world, ok.clone(), universe(&["c1", "c1"]))),
        (Code::InvalidRuntimeInput, "conflicting-identity")
    );
    let unknown = vec![PopulationUniverse {
        population: key("elsewhere"),
        keys: vec!["x".to_owned()],
    }];
    assert_eq!(
        refusal_of(new(&world, ok, unknown)),
        (Code::InvalidRuntimeInput, "wrong-role-mapping")
    );
}

/// FR-120-AC-7 (TC-472): a universe population the snapshot omits is
/// incomplete, and a population without a universe is a requires-bound root.
#[trace("TC-472", "FR-120-AC-7")]
#[test]
fn an_unbounded_population_requires_a_bound() {
    let mut world = world(vec![increment()], "");
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let unbounded = ModelSystem::new(
        request(&world, vec![s0.clone()], Vec::new(), 1000),
        &mut route::root(&route::bounds()),
    )
    .expect("a system with no universe admits");
    let Err(NotSimulated::RequiresBound(bound)) = explore_model(
        &unbounded,
        10_000,
        ExplorationLimits::default(),
        || false,
        &mut route::root(&route::bounds()),
    ) else {
        panic!("a population with no universe is unbounded")
    };
    assert!(
        bound
            .domains
            .as_ref()
            .expect("generic unbounded domains")
            .iter()
            .any(|(key, _)| *key == root_key(&counters())),
        "the population root is its structural population node"
    );
    let sampler = sampler();
    assert!(matches!(
        sample_model(
            &unbounded,
            10_000,
            &sampler,
            424_242,
            0,
            4,
            &mut route::root(&route::bounds())
        ),
        Err(ModelSampleError::NotSimulated(NotSimulated::RequiresBound(
            _
        )))
    ));
}

/// The requires-bound domain key FR-120 "Bounds" gives the population
/// `key` names: its structural population node.
fn root_key(key: &DeclarationKey) -> filament_semantic_value::bound::DomainKey {
    filament_semantic_value::bound::DomainKey::Node {
        node: fsl_semantics::model::key::population_node_key(
            key,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("a population key is well formed"),
        path: Vec::new(),
    }
}

/// FR-120-AC-7 (TC-472): a universe population the snapshot omits returns
/// `Incomplete` with `incomplete_population`/`incomplete-scope`.
#[trace("TC-472", "FR-120-AC-7")]
#[test]
fn a_universe_population_the_snapshot_omits_is_incomplete() {
    let mut world = world(vec![increment()], "");
    let document = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "empty"},
        "observation": "current", "model": world.header,
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [],
    });
    let bytes = document.to_string().into_bytes();
    world.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let omitted = DocumentRef {
        authority: "test".to_owned(),
        identity: "empty".to_owned(),
    };
    let failure = ModelSystem::new(
        request(&world, vec![omitted], universe(&["c1"]), 10),
        &mut route::root(&route::bounds()),
    )
    .err();
    let Some(AdmissionFailure::Incomplete(record)) = failure else {
        panic!("expected Incomplete, got {failure:?}")
    };
    assert_eq!(
        (record.catalog.code(), record.catalog.cause()),
        (Code::IncompletePopulation.as_str(), "incomplete-scope")
    );
}

/// FR-120 "Post-states": only the (candidate, result) pairs actually
/// evaluated are counted, so an operation whose first pair is accepted stays
/// exhaustive however large its result domain is.
#[trace("TC-472", "FR-120-AC-6")]
#[test]
fn only_evaluated_result_pairs_are_counted() {
    let count = operation(
        "count",
        &[],
        Some(&ident("Count")),
        frame(&[], false, false),
    );
    let mut world = world(vec![count], "");
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = ModelSystem::new(
        request(&world, vec![s0], universe(&["c1"]), 50),
        &mut route::root(&route::bounds()),
    )
    .expect("admits");
    let exploration = explore(&system);
    assert_eq!(stats(&exploration), (1, 1, 0));
}

/// FR-120 "Post-states": every argument vector counts against the bound,
/// enabled or not, so a huge parameter domain behind a false precondition
/// stops the expansion.
#[trace("TC-472", "FR-120-AC-13")]
#[test]
fn every_argument_vector_counts_against_the_bound() {
    let set_to = operation(
        "setTo",
        &[("n", &ident("Huge"))],
        None,
        frame(&["value"], false, false),
    );
    let mut world = world(
        vec![set_to],
        "pre Match using v on M::Counter::setTo { self.value - n = 0 }",
    );
    let s0 = world.start("s0", &[Obj("c1", 2, 0, None)]);
    let system = ModelSystem::new(
        request(&world, vec![s0], universe(&["c1"]), 10),
        &mut route::root(&route::bounds()),
    )
    .expect("admits");
    let exploration = explore(&system);
    assert!(
        matches!(&exploration.outcome, Outcome::Stopped { cause, .. } if *cause == exhausted()),
        "{:?}",
        exploration.outcome
    );
}

/// FR-120-AC-13 (TC-472): a candidate product over 10^9 stops after at most
/// eleven candidates without being allocated.
#[trace("TC-472", "FR-120-AC-13")]
#[test]
fn a_huge_candidate_product_stops_at_the_candidate_bound() {
    let spawn = operation("spawn", &[], None, frame(&[], true, false));
    let mut world = world(vec![spawn], "");
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let keys: Vec<String> = (2..32).map(|n| format!("c{n}")).collect();
    let mut all = vec![PopulationUniverse {
        population: counters(),
        keys: vec!["c1".to_owned()],
    }];
    all[0].keys.extend(keys);
    let system = ModelSystem::new(
        request(&world, vec![s0], all, 10),
        &mut route::root(&route::bounds()),
    )
    .expect("admits");
    let exploration = explore_model(
        &system,
        10_000,
        ExplorationLimits::default(),
        || false,
        &mut route::root(&route::bounds()),
    )
    .expect("bounded");
    assert!(
        matches!(&exploration.outcome, Outcome::Stopped { cause, .. } if *cause == exhausted()),
        "{:?}",
        exploration.outcome
    );
}

/// FR-120-AC-8 (TC-472), TC-1195: state keys, transition effects, and replay
/// all pass through the shared typed value encoder.
#[trace("TC-472", "TC-1195", "FR-120-AC-8")]
#[test]
fn a_sampled_trace_replays_and_two_equal_runs_agree() {
    let toggle_mode =
        "post ToggleMode using v on M::Counter::increment { self.mode != pre(self.mode) }";
    let increment_with_mode = operation(
        "increment",
        &[("mode", &ident("Mode"))],
        None,
        frame(&["value", "mode"], false, false),
    );
    let mut world = build_world_with_enum_mode(
        vec![increment_with_mode],
        &clauses(&[CAN_INC, INC, toggle_mode, SMALL]),
    )
    .expect("the enum-typed fixture checks");
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = self::system(&world, vec![s0], &["c1", "c2"]);
    let sampler = sampler();
    let initial = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs");
    let (_, initial_key) = system
        .state_key(
            &initial[0],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &route::root(&route::bounds()),
        )
        .expect("the state key encodes");
    let sampled = sample_model(
        &system,
        10_000,
        &sampler,
        424_242,
        0,
        4,
        &mut route::root(&route::bounds()),
    )
    .expect("samples");
    assert_eq!(sampled.trace.initial, initial_key);
    assert_eq!(sampled.trace.steps.len(), 2);
    assert_eq!(
        sampled.trace.provenance.as_ref().map(|p| p.stopped),
        Some(StopReason::NoSuccessors)
    );
    assert_eq!(sampled.trace.findings.len(), 1);
    assert_eq!(sampled.trace.findings[0].depth, 2);
    assert_eq!(sampled.effects.len(), 2);
    let first_change = sampled.effects[0]
        .changed
        .iter()
        .find(|change| change.field == "value")
        .expect("the first transition changes its integer value");
    assert_eq!(
        first_change.pre.as_deref(),
        Some(r#"{"type":"integer","value":"0"}"#)
    );
    assert_eq!(
        first_change.post.as_deref(),
        Some(r#"{"type":"integer","value":"1"}"#)
    );
    assert!(sampled.effects[0]
        .changed
        .iter()
        .any(|change| change.field == "mode"));
    assert!(replay_with(
        &system,
        &sampled.trace,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        |actual, recorded| system.findings_equal(
            actual,
            recorded,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES)
        ),
        &mut route::root(&route::bounds()),
    )
    .is_ok());

    let mut missing = sampled.trace.clone();
    missing.findings.clear();
    assert!(matches!(
        replay_with(
            &system,
            &missing,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            |actual, recorded| system.findings_equal(
                actual,
                recorded,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES)
            ),
            &mut route::root(&route::bounds()),
        ),
        Err(ReplayWithError::Replay(ReplayError::FindingMismatch {
            step: 2
        }))
    ));

    let again = sample_model(
        &system,
        10_000,
        &sampler,
        424_242,
        0,
        4,
        &mut route::root(&route::bounds()),
    )
    .expect("samples again");
    assert_model_trace_matches(&system, &sampled, &again);
    assert_exploration_matches(&system, &explore(&system), &explore(&system));

    let mut world = self::world(vec![increment()], CAN_INC_WIDE);
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let starved_system = self::system(&world, vec![s0.clone()], &["c1", "c2"]);
    let stopped = {
        let bounds = starved();
        sample_model(
            &starved_system,
            10_000,
            &sampler,
            424_242,
            0,
            4,
            &mut route::root(&bounds),
        )
        .expect("samples")
    };
    assert_eq!(stopped.trace.steps.len(), 0);
    assert_eq!(
        stopped.trace.provenance.as_ref().map(|p| p.stopped),
        Some(StopReason::Stopped(exhausted()))
    );
    let funded = self::system(&world, vec![s0], &["c1", "c2"]);
    let replayed = replay_with(
        &funded,
        &stopped.trace,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        |actual, recorded| {
            funded.findings_equal(
                actual,
                recorded,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
        },
        &mut route::root(&route::bounds()),
    );
    assert!(matches!(
        replayed,
        Err(ReplayWithError::Replay(ReplayError::Stopped {
            step: 0,
            recorded: Some(_),
            replayed: None
        }))
    ));
}

// ---------------------------------------------------------------------------
// TC-473: effects as data
// ---------------------------------------------------------------------------

/// The effect of the step from initial state `index` with `receiver` whose
/// post-state `pick` selects.
fn effect_of(
    system: &ModelSystem<'_>,
    index: usize,
    receiver: &ObjectReference,
    pick: impl Fn(&ModelStateView) -> bool,
) -> StepEffect {
    let initial = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs");
    let expansion = system
        .successors(&initial[index], &mut route::root(&route::bounds()))
        .expect("expands");
    let receiver_text = receiver.object().as_str();
    expansion
        .successors
        .iter()
        .filter(|(transition, _)| {
            transition
                .receiver()
                .is_some_and(|text| text.contains(receiver_text))
        })
        .find(|(_, state)| pick(&ModelStateView(state.state().clone())))
        .and_then(|(_, state)| state.reached_by().cloned())
        .expect("a matching successor")
}

/// FR-120-AC-10 (TC-473): a query operation's result is part of the step's
/// effect, and its root is in `domains()`.
#[trace("TC-473", "FR-120-AC-10")]
#[test]
fn a_query_result_is_step_effect_data() {
    let is_zero = operation(
        "isZero",
        &[],
        Some("ix://filament/native/Boolean"),
        frame(&[], false, false),
    );
    let z = "post Z using v on M::Counter::isZero { result = (self.value <= 0) }";
    let mut world = world(vec![is_zero], z);
    let docs = [
        world.start("v0", &[Obj("c1", 0, 0, None)]),
        world.start("v1", &[Obj("c1", 1, 0, None)]),
    ];
    let system = self::system(&world, docs.to_vec(), &["c1"]);
    let c1 = world.reference("c1");
    for index in 0..2 {
        let value = int_field(
            system
                .try_initial(&mut route::root(&route::bounds()))
                .expect("the fixture native initial domain constructs")[index]
                .state(),
            "c1",
            "value",
        );
        let effect = effect_of(&system, index, &c1, |_| true);
        let expected = if value == "0" { "true" } else { "false" };
        assert_eq!(
            effect.result.as_deref(),
            Some(format!(r#"{{"type":"boolean","value":{expected}}}"#).as_str())
        );
        assert!(
            effect.created.is_empty() && effect.deleted.is_empty() && effect.changed.is_empty()
        );
    }
    assert!(system
        .domains(&route::root(&route::bounds()))
        .expect("the domains form within the route bounds")
        .iter()
        .any(|(_, value_type)| matches!(value_type, filament_exact::ValueType::Boolean)));
}

/// FR-120-AC-11 (TC-473): increment, spawn and remove steps carry their
/// creations, deletions and field changes as data.
#[trace("TC-473", "FR-120-AC-11")]
#[test]
fn increment_spawn_and_remove_effects_are_typed_data() {
    let spawn = operation("spawn", &[], None, frame(&[], true, false));
    let remove = operation("remove", &[], None, frame(&[], false, true));
    let mut world = world(vec![increment(), spawn, remove], INC);
    let v0 = world.start("v0", &[Obj("c1", 0, 0, None)]);
    let w = world.start("w", &[Obj("c1", 0, 0, None), Obj("c2", 0, 0, None)]);
    let system = self::system(&world, vec![v0.clone(), w], &["c1", "c2"]);
    let c1 = world.reference("c1");
    let c2 = world.reference("c2");
    let index_of = |count: usize| {
        system
            .try_initial(&mut route::root(&route::bounds()))
            .expect("the fixture native initial domain constructs")
            .iter()
            .position(|state| state.state().populations[&counters()].len() == count)
            .expect("an initial state")
    };

    let effect = effect_of(&system, index_of(1), &c1, |state| state.value("c1") == "1");
    assert!(effect.created.is_empty() && effect.deleted.is_empty());
    assert_eq!(effect.result, None);
    let [change] = &effect.changed[..] else {
        panic!("one changed field: {:?}", effect.changed)
    };
    assert_eq!(change.object, c1);
    assert_eq!(change.field, "value");
    assert_eq!(
        change.pre.as_deref(),
        Some(r#"{"type":"integer","value":"0"}"#)
    );
    assert_eq!(
        change.post.as_deref(),
        Some(r#"{"type":"integer","value":"1"}"#)
    );

    let spawned = effect_of(&system, index_of(1), &c1, |state| {
        state.objects() == ["c1", "c2"]
    });
    assert_eq!(spawned.created, vec![c2.clone()]);
    assert!(spawned.deleted.is_empty());

    let removed = effect_of(&system, index_of(2), &c1, |state| state.objects() == ["c2"]);
    assert_eq!(removed.deleted, vec![c1]);
    assert!(removed.created.is_empty());
}

/// FR-120-AC-11 (TC-473): expanding a state changes no input.
#[trace("TC-473", "FR-120-AC-11")]
#[test]
fn expansion_leaves_its_inputs_unchanged() {
    let mut world = world(vec![increment()], &clauses(&[CAN_INC, INC, SMALL]));
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = self::system(&world, vec![s0], &["c1", "c2"]);
    let key = |system: &ModelSystem<'_>| {
        filament_canonical::to_vec(
            &system.key(
                &system
                    .try_initial(&mut route::root(&route::bounds()))
                    .expect("the fixture native initial domain constructs")[0],
            ),
            filament_canonical::Limits::new(1 << 20),
        )
        .expect("encodes")
    };
    let before = key(&system);
    let first = explore(&system);
    let second = explore(&system);
    assert_exploration_matches(&system, &first, &second);
    assert_eq!(
        key(&system),
        before,
        "exploration leaves the initial state key unchanged"
    );
    assert_eq!(
        int_field(
            system
                .try_initial(&mut route::root(&route::bounds()))
                .expect("the fixture native initial domain constructs")[0]
                .state(),
            "c1",
            "value"
        ),
        "0"
    );
}

#[trace("TC-473", "FR-120-AC-11")]
#[test]
fn candidate_writes_isolate_parent_and_siblings_and_share_unchanged_keys() {
    use std::sync::Arc;

    let mut world = world(vec![increment()], &clauses(&[CAN_INC, INC]));
    let start = world.start("start", &[Obj("c1", 0, 0, None), Obj("c2", 0, 0, None)]);
    let system = self::system(&world, vec![start], &["c1", "c2"]);
    let initial = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs");
    let parent = &initial[0];
    let parent_key = system
        .state_key(
            parent,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &route::root(&route::bounds()),
        )
        .expect("parent encodes");
    let expansion = system
        .successors(parent, &mut route::root(&route::bounds()))
        .expect("both receivers expand");
    // The declaration frame grants Counter.value across this population,
    // so each receiver leaves the other object's value free to range.
    assert!(expansion.findings.is_empty(), "{:?}", expansion.findings);
    assert_eq!(expansion.successors.len(), 6);
    let child_at = |first: &str, second: &str| {
        &expansion
            .successors
            .iter()
            .find(|(_, child)| {
                int_field(child.state(), "c1", "value") == first
                    && int_field(child.state(), "c2", "value") == second
            })
            .expect("the independently written state is a successor")
            .1
    };
    let first = child_at("1", "0");
    let sibling = child_at("0", "1");
    for (child, changed, unchanged) in [(first, "c1", "c2"), (sibling, "c2", "c1")] {
        assert_eq!(int_field(child.state(), changed, "value"), "1");
        assert_eq!(int_field(child.state(), unchanged, "value"), "0");
        assert!(!Arc::ptr_eq(
            &parent.state().populations[&counters()][changed],
            &child.state().populations[&counters()][changed]
        ));
        for object in ["c1", "c2"] {
            let (parent_key, _) = parent.state().populations[&counters()]
                .get_key_value(object)
                .expect("parent key");
            let (child_key, _) = child.state().populations[&counters()]
                .get_key_value(object)
                .expect("child key");
            assert!(Arc::ptr_eq(parent_key, child_key));
            assert_eq!(int_field(child.state(), object, "label"), "0");
        }
        assert_ne!(
            system
                .state_key(
                    child,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &route::root(&route::bounds()),
                )
                .expect("child encodes"),
            parent_key
        );
    }
    assert_eq!(int_field(parent.state(), "c1", "value"), "0");
    assert_eq!(int_field(parent.state(), "c2", "value"), "0");
    assert_eq!(
        system
            .state_key(
                parent,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &route::root(&route::bounds()),
            )
            .expect("parent memo remains valid"),
        parent_key
    );
}

/// FR-120-AC-12 (TC-473): the forms that read ambient state outside their
/// anchor refuse at S3, so no package reaches the simulator.
#[trace("TC-473", "FR-120-AC-12")]
#[test]
fn ambient_reads_refuse_before_a_package_exists() {
    for (clause, code, cause) in [
        (
            "function F using v(): Boolean pure { self.value < 1 }",
            "missing_declaration",
            "missing-name",
        ),
        (
            "invariant I using v on M::Counter at current { result }",
            "wrong_snapshot",
            "wrong-anchor",
        ),
        (
            "invariant I using v on M::Counter at current { pre(self.value) < 1 }",
            "wrong_snapshot",
            "forbidden-pre-read",
        ),
        (
            "function F using v(c: M::Counter): Boolean pure { reaches(c, c, next) }",
            "ill_typed",
            "operator-ineligible",
        ),
    ] {
        let Err(refusals) = try_world(vec![increment()], clause) else {
            panic!("{clause} must refuse")
        };
        let [refusal] = &refusals[..] else {
            panic!("one refusal for {clause}: {refusals:?}")
        };
        let catalog = refusal.cause.catalog_code().expect("a catalog code");
        assert_eq!((catalog.code(), catalog.cause()), (code, cause), "{clause}");
    }
}

/// FR-120-AC-9's `test/orders` dispatch fixture with `body`, its initial
/// snapshot `t1` and its universe.
struct OrdersWorld {
    package: CheckedPackage,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    reference: DocumentRef,
}

impl OrdersWorld {
    fn new(body: &str) -> Self {
        Self::over(body, false)
    }

    /// With `wobble`, `A` also declares `wobble()`, which writes `flag` under
    /// no contract: two post-states.
    fn over(body: &str, wobble: bool) -> Self {
        let (package, packages) =
            crate::state_model_family::simulation_package_over(body, false, wobble);
        let document = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "t1"},
            "observation": "current",
            "model": {"identity": "test/orders"},
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": [{"population": "ix://test/orders/pop", "complete": true,
                "objects": [{"key": "t1", "type": "ix://test/orders/A",
                    "fields": {"flag": {"boolean": true},
                        "next": {"reference": {"population": "ix://test/orders/pop",
                            "key": "t1"}}}}]}],
        });
        let bytes = document.to_string().into_bytes();
        let snapshots = BTreeMap::from([(
            fsl_semantics::model::observation::document_reference(&bytes)
                .expect("a document names itself"),
            bytes,
        )]);
        let reference = DocumentRef {
            authority: "test".to_owned(),
            identity: "t1".to_owned(),
        };
        Self {
            package,
            packages,
            snapshots,
            reference,
        }
    }

    fn system(&self) -> ModelSystem<'_> {
        self.system_with_session(filament_eval::SessionLimits::default())
    }

    fn system_with_session(&self, session: filament_eval::SessionLimits) -> ModelSystem<'_> {
        ModelSystem::new(
            ModelSimulationRequest {
                input: fsl_eval::simulation::model::ModelCheckInput::source(&self.package)
                    .with_session_limits(session),
                packages: &self.packages,
                snapshots: &self.snapshots,
                initial: vec![self.reference.clone()],
                universes: vec![PopulationUniverse {
                    population: DeclarationKey {
                        package: "test/orders".to_owned(),
                        node: "ix://test/orders/pop".to_owned(),
                    },
                    keys: vec!["t1".to_owned()],
                }],
                limits: fsl_eval::simulation::model::SubjectRunLimits {
                    normalization: ModelNormalizationLimits::default(),
                    observation: ObservationLimits::default(),
                    expansion: ExpansionLimits {
                        max_candidates: 1000,
                    },
                    emit: fsl_package::EmitLimits::fixture(),
                },
            },
            &mut route::root(&route::bounds()),
        )
        .expect("the dispatch model admits")
    }
}

#[test]
fn model_check_request_keeps_its_live_occurrence_limit() {
    let world = OrdersWorld::new("pre Low using v on M::A::ready { self.ready() }");
    let system = world.system_with_session(filament_eval::SessionLimits {
        live_occurrences: 1,
        ..filament_eval::SessionLimits::default()
    });
    assert_eq!(system.input().session_limits().live_occurrences, 1);
}

/// FR-188-AC-8 (TC-623 step 6): over `OrdersUndecided` (FR-120-AC-9's
/// fixture with `pre Low { self.ready() }` on `ready`, undefined at `t1`)
/// `actions` returns `UndecidedSuccessor{state}`, `weighted_steps`
/// `Unsteppable::UndecidedSuccessor` and `sample_probabilistic` stops
/// `SampleStop::UndecidedSuccessor`. With a further operation `wobble` whose
/// (empty) drawn vector has two post-states, the result is the same
/// undecided one, not `NotMarkov`. An undecided postcondition is the same.
#[trace("TC-623", "FR-188-AC-8")]
#[test]
fn an_undecided_contract_is_an_undecided_successor() {
    let pre = "pre Low using v on M::A::ready { self.ready() }\n";
    // The postcondition half: every candidate of `ready` is undecided.
    let post = "post LowPost using v on M::A::ready { self.ready() }\n";
    for (undecided, wobble, workload) in [
        (
            pre,
            false,
            "workload Steady on M { weight A::ready = 1; }\n",
        ),
        (
            post,
            false,
            "workload Steady on M { weight A::ready = 1; }\n",
        ),
        (
            pre,
            true,
            "workload Steady on M { weight A::ready = 1; weight A::wobble = 1; }\n",
        ),
    ] {
        let world = OrdersWorld::over(&format!("{undecided}{workload}"), wobble);
        let system = world.system();
        let state = system
            .try_initial(&mut route::root(&route::bounds()))
            .expect("the fixture native initial domain constructs")
            .remove(0);
        let (bytes, _) = system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &route::root(&route::bounds()),
            )
            .expect("a key");
        // The fixture's contract has no value (ADR-018 UE-6): the successor
        // names it, and the rest of the value is compared without it.
        let strip = |mut undecided: UndecidedSuccessor| {
            assert!(
                undecided.undefined.is_some(),
                "an undefined contract names itself"
            );
            undecided.undefined = None;
            undecided
        };
        let expected = UndecidedSuccessor {
            state: fsl_eval::simulation::StateKey::from_canonical_bytes(bytes),
            undefined: None,
        };
        let bounds = route::bounds();
        let denied = system
            .actions_with_budget(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut route::root_with_storage(&bounds, 0),
            )
            .expect_err("key admission");
        // The expansion and its keys share the caller's builder owner, so an
        // empty owner stops the expansion before the first key.
        assert!(
            matches!(
                &denied,
                fsl_eval::simulation::model::ModelKeyExpansionError::Expansion(stop)
                    if stop.stop_record().is_some_and(|record| record.cause == fsl_foundation::stop_record::StopCause::StorageLimit)
            ),
            "{denied:?}"
        );
        assert_eq!(
            strip(
                system
                    .actions_with_budget(
                        &state,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &mut route::root(&bounds)
                    )
                    .expect("fresh qualified scope")
                    .expect_err("undecided")
            ),
            expected
        );

        assert_eq!(
            strip(
                system
                    .actions(&state, &mut route::root(&route::bounds()))
                    .expect("expands")
                    .expect_err("undecided")
            ),
            expected,
            "wobble = {wobble}"
        );
        let workload = world
            .package
            .checked()
            .probabilistic_model()
            .workload("Steady")
            .expect("declared");
        let Ok(Err(Unsteppable::UndecidedSuccessor(undecided))) =
            system.weighted_steps(&state, workload, &mut route::root(&route::bounds()))
        else {
            panic!("UndecidedSuccessor (wobble = {wobble})");
        };
        assert_eq!(strip(undecided), expected);
        assert!(
            matches!(
                sample_probabilistic(
                    &system,
                    workload,
                    &state,
                    &sampler(),
                    7,
                    0,
                    3,
                    &mut route::root(&route::bounds())
                )
                .expect_err("undefined"),
                SampleStop::UndefinedContract(_)
            ),
            "an undefined contract is no undecided successor (wobble = {wobble})"
        );
    }
    // Without the undecided precondition, `wobble`'s two post-states are
    // `NotMarkov`: the undecided result above is not that.
    let world = OrdersWorld::over(
        "workload Steady on M { weight A::ready = 1; weight A::wobble = 1; }\n",
        true,
    );
    let system = world.system();
    let state = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let workload = world
        .package
        .checked()
        .probabilistic_model()
        .workload("Steady")
        .expect("declared");
    let Ok(Err(Unsteppable::NotMarkov(not_markov))) =
        system.weighted_steps(&state, workload, &mut route::root(&route::bounds()))
    else {
        panic!("NotMarkov without the undecided precondition");
    };
    assert_eq!(not_markov.post_states, 2);
}

/// FR-120-AC-9 (TC-472): a precondition whose dispatched query is undefined
/// at the state is a contract finding and the operation is not enabled; a
/// clause that is `false` hides it.
#[trace("TC-472", "FR-120-AC-9")]
#[test]
fn an_undecided_precondition_is_a_contract_finding() {
    let run = |body: &str| {
        let world = OrdersWorld::new(body);
        let system = world.system();
        let state = system
            .try_initial(&mut route::root(&route::bounds()))
            .expect("the fixture native initial domain constructs")
            .remove(0);
        let expansion = system
            .successors(&state, &mut route::root(&route::bounds()))
            .expect("expands");
        let key_bytes = filament_canonical::to_vec(
            &system.key(&state),
            filament_canonical::Limits::new(1 << 20),
        )
        .expect("a key encodes");
        let key = fsl_eval::simulation::StateKey::from_canonical_bytes(key_bytes);
        (expansion.successors.len(), expansion.findings, key)
    };

    let (successors, findings, _) = run("pre Low using v on M::A::ready { self.ready() }");
    assert_eq!(successors, 0, "an undecided precondition enables nothing");
    let [ModelFinding::ContractUndetermined {
        candidate,
        clause,
        evaluation,
        ..
    }] = &findings[..]
    else {
        panic!("one contract finding: {findings:?}")
    };
    assert_eq!(clause, "Low");
    assert_eq!(*candidate, None);
    assert!(matches!(
        &**evaluation,
        ClauseOutcome::FamilyUndefined(
            filament_semantic_value::catalog::UndefinedReason::PreconditionFalse
        )
    ));

    let (_, findings, _) = run(
        "pre Low using v on M::A::ready { self.ready() }\npre Aaa using v on M::A::ready { false }",
    );
    assert!(
        findings.is_empty(),
        "a false clause that sorts first hides the undecided one: {findings:?}"
    );

    // The postcondition half: the finding names the candidate by its
    // state key, and no candidate is a successor.
    let (successors, findings, key) = run("post LowPost using v on M::A::ready { self.ready() }");
    assert_eq!(successors, 0);
    assert!(!findings.is_empty());
    for finding in &findings {
        let ModelFinding::ContractUndetermined {
            candidate,
            clause,
            evaluation,
            ..
        } = finding
        else {
            panic!("a contract finding: {finding:?}")
        };
        assert_eq!(clause, "LowPost");
        assert_eq!(*candidate, Some(key.clone()));
        assert!(matches!(
            &**evaluation,
            ClauseOutcome::FamilyUndefined(
                filament_semantic_value::catalog::UndefinedReason::PreconditionFalse
            )
        ));
    }
}

/// FR-120 "Contract clauses", FSpec FR-151-AC-19 (TC-196 D10) on the
/// simulator path (QSL-935): a member's own precondition clauses are
/// conjoined in ascending clause name under FR-006's short-circuit, whatever
/// their source order. A false clause that sorts first is not enabled and
/// records no finding, the undefined clause after it being neither evaluated
/// nor reported; an undefined clause that sorts first records its one finding
/// and the false clause after it is not reached.
#[trace("TC-472", "FR-120-AC-15")]
#[test]
fn precondition_clauses_stop_at_the_first_non_true_clause_in_name_order() {
    let false_clause = |name: &str| format!("pre {name} using v on M::A::ready {{ false }}");
    let undefined_clause =
        |name: &str| format!("pre {name} using v on M::A::ready {{ self.ready() }}");
    let findings_of = |first: String, second: String| {
        let world = OrdersWorld::new(&format!("{first}\n{second}"));
        let system = world.system();
        let state = system
            .try_initial(&mut route::root(&route::bounds()))
            .expect("the fixture native initial domain constructs")
            .remove(0);
        let expansion = system
            .successors(&state, &mut route::root(&route::bounds()))
            .expect("expands");
        assert!(expansion.successors.is_empty(), "nothing is enabled");
        expansion
            .findings
            .iter()
            .map(|finding| match finding {
                ModelFinding::ContractUndetermined {
                    candidate, clause, ..
                } => (clause.clone(), candidate.clone()),
                other => panic!("a contract finding: {other:?}"),
            })
            .collect::<Vec<_>>()
    };
    // `Aaa` (false) sorts before `Zzz` (undefined): no finding, in both
    // source orders.
    for (first, second) in [
        (false_clause("Aaa"), undefined_clause("Zzz")),
        (undefined_clause("Zzz"), false_clause("Aaa")),
    ] {
        assert_eq!(findings_of(first, second), vec![]);
    }
    // `Aaa` (undefined) sorts before `Zzz` (false): the one finding, in both
    // source orders.
    for (first, second) in [
        (undefined_clause("Aaa"), false_clause("Zzz")),
        (false_clause("Zzz"), undefined_clause("Aaa")),
    ] {
        assert_eq!(findings_of(first, second), vec![("Aaa".to_owned(), None)]);
    }
}

const CHILD: &str = "FR120_CHILD_EXPLORATION";

/// The AC-5 package's exploration, rendered.
fn ac5_exploration() -> String {
    let mut world = world(vec![increment()], &clauses(&[CAN_INC, INC, SMALL]));
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = self::system(&world, vec![s0], &["c1", "c2"]);
    format!("{:?}", explore(&system))
}

/// FR-120-AC-11 (TC-473): exploring twice, the second time in a child process
/// started in an empty temporary directory, gives equal explorations and
/// leaves that directory empty.
#[trace("TC-473", "FR-120-AC-11")]
#[test]
fn a_child_process_in_an_empty_directory_explores_the_same() {
    if std::env::var_os(CHILD).is_some() {
        println!("EXPLORATION={}", ac5_exploration());
        return;
    }
    let mine = ac5_exploration();
    let directory = std::env::temp_dir().join(format!("fr120-child-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a temporary directory");
    let output = std::process::Command::new(std::env::current_exe().expect("the test binary"))
        .args([
            "--exact",
            "model_simulation::a_child_process_in_an_empty_directory_explores_the_same",
            "--nocapture",
            "--test-threads=1",
        ])
        .env(CHILD, "1")
        .current_dir(&directory)
        .output()
        .expect("the child runs");
    let untouched = std::fs::read_dir(&directory).expect("readable").count() == 0;
    std::fs::remove_dir(&directory).expect("an empty directory is removed");
    assert!(output.status.success(), "{output:?}");
    assert!(untouched, "the child wrote into its directory");
    let stdout = String::from_utf8(output.stdout).expect("UTF-8");
    let theirs = stdout
        .lines()
        .find_map(|line| line.split_once("EXPLORATION=").map(|(_, rest)| rest))
        .expect("the child printed its exploration");
    assert_eq!(theirs, mine);
}

/// FR-120 "Post-states": a field no frame grants and whose type has no finite
/// domain (here `tag: Integer?` and `id: Integer`) neither stops an expansion nor becomes a
/// requires-bound root.
#[trace("TC-471", "FR-120-AC-1")]
#[test]
fn an_ungranted_unbounded_field_is_neither_probed_nor_a_root() {
    let mut world = world_with_unbounded_fields(vec![increment()]);
    let s0 = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = self::system(&world, vec![s0], &["c1"]);
    assert_eq!(successors_of(&system, 0).len(), 3);
    assert!(system
        .domains(&route::root(&route::bounds()))
        .expect("the domains form within the route bounds")
        .iter()
        .all(|(_, value_type)| !matches!(value_type, filament_exact::ValueType::Integer)));
    assert_eq!(stats(&explore(&system)).0, 3);
}

// ---------------------------------------------------------------------------
// QSL-1367: the state key carries the relationship extents
// ---------------------------------------------------------------------------

fn link_identity() -> String {
    ident("relationship/Counter-link-Counter")
}

fn link_relationship() -> Json {
    let end = |role: Option<&str>| {
        let mut end = json!({"type": ident("Counter"),
            "multiplicity": {"lower": 0, "upper": 2, "ordered": false, "unique": false}});
        if let Some(role) = role {
            end["role"] = json!(role);
        }
        end
    };
    json!({
        "identity": link_identity(),
        "sourceEnd": end(Some("from")),
        "targetEnd": end(None),
        "category": "structural", "composite": false, "direction": "source-to-target",
        "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
            "startLine": 1, "startColumn": 1}},
    })
}

fn link_between(source: &str, target: &str) -> Json {
    link_repeated(source, target, 1)
}

/// The pair listed `times` times.
fn link_repeated(source: &str, target: &str, times: usize) -> Json {
    let pair = json!({
        "source": {"population": ident("counters"), "key": source},
        "target": {"population": ident("counters"), "key": target},
    });
    json!([{
        "relationship": link_identity(), "complete": true,
        "instances": vec![pair; times],
    }])
}

#[trace("TC-471", "FR-120-AC-4", "FR-120-AC-27")]
#[test]
fn raw_model_key_preserves_legacy_reference_enum_and_extent_vectors() {
    fn bounded(
        system: &ModelSystem<'_>,
        state: &fsl_eval::simulation::model::ModelSimState,
    ) -> Vec<u8> {
        system
            .state_key_bytes_with_budget(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &route::root(&route::bounds()),
            )
            .expect("bounded key")
    }

    let mut enums = build_world_with_enum_mode(Vec::new(), "").expect("enum fixture checks");
    let first = enums.start(
        "enum-forward",
        &[Obj("c1", 2, 1, Some("c2")), Obj("c2", 1, 0, None)],
    );
    let second = enums.start(
        "enum-reverse",
        &[Obj("c2", 1, 0, None), Obj("c1", 2, 1, Some("c2"))],
    );
    let enum_system = self::system(&enums, vec![first, second], &["c1", "c2"]);
    let states = enum_system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs");
    let first = enum_system
        .state_key(
            &states[0],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &route::root(&route::bounds()),
        )
        .expect("enum key");
    assert_eq!(bounded(&enum_system, &states[0]), first.0);
    use fsl_eval::simulation::model::ModelKeyError;
    let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
    let bounds = route::bounds();
    let key_at = |bytes: u64| {
        enum_system.state_key_bytes_with_budget(
            &states[0],
            identity,
            &route::root_with_storage(&bounds, bytes),
        )
    };
    let (mut refused, mut held) = (0_u64, route::STORAGE_BYTES);
    assert_eq!(key_at(held).expect("a funded key"), first.0);
    assert!(
        matches!(
            key_at(refused),
            Err(ModelKeyError::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
        ),
        "an empty builder refuses the key"
    );
    while held - refused > 1 {
        let probe = refused + (held - refused) / 2;
        if key_at(probe).is_ok() {
            held = probe;
        } else {
            refused = probe;
        }
    }
    assert_eq!(key_at(held).expect("the held bound admits"), first.0);
    assert!(
        matches!(
            key_at(held - 1),
            Err(ModelKeyError::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
        ),
        "one byte below the held bound refuses"
    );
    for bytes in [0, first.0.len() - 1] {
        let error = enum_system
            .state_key_bytes_with_budget(
                &states[0],
                filament_semantic_value::identity_limits::IdentityLimits {
                    input_bytes: bytes as u64,
                },
                &route::root(&bounds),
            )
            .unwrap_err();
        assert!(matches!(
            error,
            ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Limit(_))
        ));
    }
    let cancelled = route::cancelled(filament_exact::CancelCause::Deadline);
    assert!(matches!(
        enum_system.state_key_bytes_with_budget(&states[0], identity, &route::root(&cancelled)),
        Err(ModelKeyError::Stopped(record))
            if record.cause == fsl_foundation::stop_record::StopCause::Deadline
    ));
    assert_eq!(bounded(&enum_system, &states[0]), first.0);
    assert_eq!(
        enum_system
            .state_key(
                &states[0],
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &route::root(&route::bounds()),
            )
            .unwrap()
            .0,
        first.0,
        "caller denial/cancellation must not change the next legacy call"
    );

    let second = enum_system
        .state_key(
            &states[1],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &route::root(&route::bounds()),
        )
        .expect("permuted enum key");
    assert_eq!(
        first, second,
        "object document order must not change the key"
    );
    assert_eq!(
        first.0,
        include_str!("../fixtures/raw-model-key/legacy-enum.json")
            .trim_end_matches('\n')
            .as_bytes(),
        "literal bytes captured from the unchanged legacy encoder"
    );
    let model = enums.model();
    let (effective, universe) = model
        .reference_components(&counter())
        .expect("reference parts");
    let reference = enums.reference("c1");
    assert_eq!(effective, reference.object_type());
    let universe_bytes = filament_canonical::to_vec(
        &universe
            .identity_view()
            .expect("borrowed universe identity"),
        filament_canonical::Limits::new(1 << 20),
    )
    .expect("borrowed identity encodes");
    assert_eq!(
        universe_bytes,
        br#"{"ordinal":0,"package":"test/counters","path":["model","object_type","ix://test/counters/Counter"]}"#,
        "the borrowed view preserves the old captured reference's universe bytes"
    );
    assert!(model.reference_components(&key("Missing")).is_none());

    let mut extents = build_world_with(Vec::new(), "", false, vec![link_relationship()])
        .expect("relationship fixture checks");
    let linked = extents.snapshot_with(
        "linked-key-vector",
        "current",
        json!({"kind": "initialization", "name": "start"}),
        &[Obj("c1", 2, 1, Some("c2")), Obj("c2", 1, 0, None)],
        link_repeated("c1", "c2", 2),
    );
    let unlinked = extents.start(
        "unlinked-key-vector",
        &[Obj("c2", 1, 0, None), Obj("c1", 2, 1, Some("c2"))],
    );
    let extent_system = self::system(&extents, vec![linked, unlinked], &["c1", "c2"]);
    let states = extent_system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs");
    let linked = extent_system
        .state_key(
            &states[0],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &route::root(&route::bounds()),
        )
        .expect("extent key");
    let unlinked = extent_system
        .state_key(
            &states[1],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &route::root(&route::bounds()),
        )
        .expect("unlinked key");
    assert_eq!(bounded(&extent_system, &states[0]), linked.0);
    assert_eq!(bounded(&extent_system, &states[1]), unlinked.0);
    assert_ne!(
        linked, unlinked,
        "repeated relationship pairs belong to the key"
    );
    assert_eq!(
        linked.0,
        include_str!("../fixtures/raw-model-key/legacy-extents.json")
            .trim_end_matches('\n')
            .as_bytes(),
        "literal bytes captured from the unchanged legacy encoder"
    );
    assert_eq!(
        unlinked.0,
        include_str!("../fixtures/raw-model-key/legacy-unlinked.json")
            .trim_end_matches('\n')
            .as_bytes(),
        "literal bytes captured from the unchanged legacy encoder"
    );
}

/// Actual source states show that the legacy identity cap is independent of
/// caller working storage, including a small initial state with large posts.
#[trace("TC-471", "FR-120-AC-4", "FR-120-AC-27")]
#[test]
fn bounded_raw_model_key_refuses_large_initial_and_post_state_growth() {
    use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};
    let large = "x".repeat(1 << 19);
    let mut world = self::world(Vec::new(), "");
    let initial = world.start("large-identity", &[Obj(&large, 0, 0, None)]);
    let system = self::system(&world, vec![initial], &[&large]);
    let state = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let legacy = system
        .state_key(
            &state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &route::root(&route::bounds()),
        )
        .expect("legacy identity fits its independent default cap")
        .0;
    assert!(legacy.len() > large.len());
    let bounds = route::bounds();
    let denied = system.state_key_bytes_with_budget(
        &state,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &route::root_with_storage(&bounds, 32 * 1024),
    );
    assert!(
        matches!(
            &denied,
            Err(ModelKeyError::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
        ),
        "the large source reaches before-growth admission: {denied:?}"
    );
    assert_eq!(
        system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &route::root(&route::bounds()),
            )
            .unwrap()
            .0,
        legacy
    );

    let large = "y".repeat(256 * 1024);
    let spawn = operation("spawn", &[], None, frame(&[], true, false));
    let mut world = self::world(vec![spawn], "");
    let initial = world.start("small-origin", &[Obj("c1", 0, 0, None)]);
    let system = self::system(&world, vec![initial], &["c1", &large]);
    let state = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let key_at = |bytes: u64| {
        system.state_key_bytes_with_budget(
            &state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &route::root_with_storage(&bounds, bytes),
        )
    };
    let (mut refused, mut held) = (0_u64, route::STORAGE_BYTES);
    key_at(held).expect("the small state keys");
    while held - refused > 1 {
        let probe = refused + (held - refused) / 2;
        if key_at(probe).is_ok() {
            held = probe;
        } else {
            refused = probe;
        }
    }
    let ordinary = system
        .actions(&state, &mut route::root(&route::bounds()))
        .expect("ordinary expansion")
        .expect("decided");
    assert!(
        ordinary
            .iter()
            .flat_map(|action| &action.draws)
            .flat_map(|draw| &draw.successors)
            .any(|(_, post)| post.state().populations[&counters()].contains_key(large.as_str())),
        "ordinary semantic expansion must reach a genuinely larger post state"
    );
    let limit = held * 2;
    assert!(
        limit < large.len() as u64,
        "the fixture separates small-state admission from large post-state growth"
    );
    let denied = system
        .actions_with_budget(
            &state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut route::root_with_storage(&bounds, limit),
        )
        .expect_err("post-state growth admission");
    assert!(
        matches!(
            &denied,
            ModelKeyExpansionError::Expansion(stop)
                if stop.stop_record().is_some_and(|record| record.cause == fsl_foundation::stop_record::StopCause::StorageLimit)
        ),
        "{denied:?}"
    );
    let qualified = system
        .actions_with_budget(
            &state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut route::root(&bounds),
        )
        .expect("fresh scope")
        .expect("decided");
    assert_eq!(qualified.len(), ordinary.len());
    assert_eq!(
        system
            .actions(&state, &mut route::root(&route::bounds()))
            .unwrap()
            .unwrap()
            .len(),
        ordinary.len(),
        "denial must not install persistent key policy"
    );
}

/// Deleting `c1` drops its listed link and a later `spawn` recreates `c1`
/// with the same fields, so the recreated state has the initial state's
/// objects and none of its extent. The two are different states, so they
/// have different keys.
#[trace("TC-471", "FR-120-AC-27")]
#[test]
fn states_that_differ_only_in_extents_have_different_keys() {
    let remove = operation("remove", &[], None, frame(&[], false, true));
    let spawn = operation("spawn", &[], None, frame(&[], true, false));
    let mut world = build_world_with(vec![remove, spawn], "", false, vec![link_relationship()])
        .expect("the unit checks");
    let linked = world.snapshot_with(
        "linked",
        "current",
        json!({"kind": "initialization", "name": "start"}),
        &[Obj("c1", 0, 0, None), Obj("c2", 0, 0, None)],
        link_between("c1", "c2"),
    );
    let system = self::system(&world, vec![linked], &["c1", "c2"]);
    let initial = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs");
    let origin = &initial[0];
    assert_eq!(origin.state().extents.len(), 1);
    assert_eq!(origin.state().extents[0].instances.len(), 1);

    // Step 1: delete c1 (extent loses its pair). Step 2: spawn c1 again.
    let after_remove = system
        .successors(origin, &mut route::root(&route::bounds()))
        .expect("expands");
    let deleted = after_remove
        .successors
        .iter()
        .find(|(_, state)| state.state().populations[&counters()].len() == 1)
        .map(|(_, state)| state.clone())
        .expect("a state with one object");
    let recreated = system
        .successors(&deleted, &mut route::root(&route::bounds()))
        .expect("expands")
        .successors
        .into_iter()
        .map(|(_, state)| state)
        .find(|state| {
            let objects = &state.state().populations[&counters()];
            objects.len() == 2
                && ["value", "label"]
                    .iter()
                    .all(|name| int_field(state.state(), "c1", name) == "0")
                && !objects["c1"].fields.contains_key(&field("next"))
                && !objects["c2"].fields.contains_key(&field("next"))
        })
        .expect("c1 is recreated with the initial fields");
    let objects_of = |state: &ModelState| {
        state.populations[&counters()]
            .iter()
            .map(|(key, object)| {
                let fields: Vec<_> = object
                    .fields
                    .iter()
                    .map(|(name, value)| format!("{name:?}={}", crate::kernel::value_text(value)))
                    .collect();
                format!("{key}: {}", fields.join(", "))
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(recreated.state().populations.len(), 1);
    assert_eq!(
        objects_of(recreated.state()),
        objects_of(origin.state()),
        "the same objects"
    );
    assert_ne!(
        format!("{:?}", recreated.state().extents),
        format!("{:?}", origin.state().extents),
        "different extents"
    );
    let (_, origin_key) = system
        .state_key(
            origin,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &route::root(&route::bounds()),
        )
        .expect("encodes");
    let (_, recreated_key) = system
        .state_key(
            &recreated,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &route::root(&route::bounds()),
        )
        .expect("encodes");
    assert!(origin_key != recreated_key, "two states, two keys");
}

/// Admission keeps a pair listed twice when neither end is unique, so the
/// states that list it once and twice are different states: two keys, and
/// exploration counts both.
#[trace("TC-471", "FR-120-AC-27")]
#[test]
fn a_repeated_extent_pair_is_a_different_state() {
    let mut world =
        build_world_with(vec![], "", false, vec![link_relationship()]).expect("the unit checks");
    let objects = [Obj("c1", 0, 0, None), Obj("c2", 0, 0, None)];
    let anchor = || json!({"kind": "initialization", "name": "start"});
    let once = world.snapshot_with(
        "once",
        "current",
        anchor(),
        &objects,
        link_repeated("c1", "c2", 1),
    );
    let twice = world.snapshot_with(
        "twice",
        "current",
        anchor(),
        &objects,
        link_repeated("c1", "c2", 2),
    );
    let system = self::system(&world, vec![once, twice], &["c1", "c2"]);
    let initial = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs");
    assert_eq!(initial.len(), 2, "both snapshots are admitted");
    let (_, first) = system
        .state_key(
            &initial[0],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &route::root(&route::bounds()),
        )
        .expect("encodes");
    let (_, second) = system
        .state_key(
            &initial[1],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &route::root(&route::bounds()),
        )
        .expect("encodes");
    assert!(first != second, "one pair and a repeated pair are two keys");
    assert_eq!(stats(&explore(&system)).0, 2);
}

// ---------------------------------------------------------------------------
// FR-056-AC-60 (TC-3006): a Float64 model field explored by its IEEE bits
// ---------------------------------------------------------------------------

/// The `Float64` bits of `Counter.a` in `state`'s object `object`.
fn float_bits(state: &ModelState, object: &str) -> u64 {
    match state.populations[&counters()][object]
        .fields
        .get(&field("a"))
        .map(|value| &**value)
    {
        Some(Value::Float(value)) => value.bits(),
        other => panic!("{object}.a is not a float: {other:?}"),
    }
}

/// The counter fixture with a `Float64` field `a` and the operation `flip()`
/// (`modifies a`, `post Flip { self.a = -pre(self.a) }`).
fn float_world() -> World {
    let flip = operation("flip", &[], None, frame(&["a"], false, false));
    float_world_with_body(
        "post Flip using v on M::Counter::flip { self.a = -pre(self.a) }",
        vec![flip],
    )
}

/// The counter fixture with Float fields and a checked unit body.
fn float_world_with_body(body: &str, operations: Vec<Json>) -> World {
    float_world_with_body_and_set_bound(body, operations, 8)
}

fn float_world_with_body_and_set_bound(body: &str, operations: Vec<Json>, set_upper: u64) -> World {
    let mut document: Json =
        serde_json::from_slice(&counters_document_with(operations, false, Vec::new()))
            .expect("fixture JSON");
    let counter = document["types"]
        .as_array_mut()
        .expect("types array")
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Counter"))
        .expect("Counter declaration");
    let fields = counter["fields"].as_array_mut().expect("fields");
    for name in ["a", "b", "reading", "limit"] {
        fields.push(wire_field(name, "ix://filament/native/Float64", "required"));
    }
    fields.push(wire_field(
        "f32",
        "ix://filament/native/Float32",
        "required",
    ));
    let mut levels = wire_field("levels", "ix://filament/native/Float64", "required");
    levels["multiplicity"]["lower"] = json!(0);
    levels["multiplicity"]["upper"] = json!(set_upper);
    fields.push(levels);
    let mut taps = wire_field("taps", "ix://filament/native/Float32", "required");
    taps["multiplicity"]["lower"] = json!(0);
    taps["multiplicity"]["upper"] = json!(3);
    taps["multiplicity"]["unique"] = json!(false);
    fields.push(taps);
    build_world_document(
        serde_json::to_vec(&document).expect("fixture serializes"),
        body,
        false,
        false,
    )
    .expect("the float unit checks")
}

/// An initial snapshot of `c1` (value 0, label 0) whose `a` holds `bits`.
fn float_start(world: &mut World, name: &str, bits: &str) -> DocumentRef {
    float_snapshot(world, name, json!({"a": {"kind": "float64", "bits": bits}}))
}

/// An initial snapshot with default values for the Float fixture's fields,
/// with the supplied fields replacing those defaults.
fn float_snapshot(world: &mut World, name: &str, overrides: Json) -> DocumentRef {
    let mut object = object_json(&Obj("c1", 0, 0, None), false, false);
    object["fields"]["a"] = json!({"kind": "float64", "bits": "0000000000000000"});
    object["fields"]["b"] = json!({"kind": "float64", "bits": "0000000000000000"});
    object["fields"]["reading"] = json!({"kind": "float64", "bits": "0000000000000000"});
    object["fields"]["limit"] = json!({"kind": "float64", "bits": "0000000000000000"});
    object["fields"]["f32"] = json!({"kind": "float32", "bits": "00000000"});
    object["fields"]["levels"] = json!({"set": []});
    object["fields"]["taps"] = json!({"bag": []});
    for (field, value) in overrides.as_object().expect("field overrides") {
        object["fields"][field] = value.clone();
    }
    store_counter_snapshot(world, name, object)
}

fn store_counter_snapshot(world: &mut World, name: &str, object: Json) -> DocumentRef {
    let document = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": name},
        "observation": "current", "model": world.header,
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": ident("counters"), "complete": true,
            "objects": [object]}],
    });
    let bytes = document.to_string().into_bytes();
    world.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    DocumentRef {
        authority: "test".to_owned(),
        identity: name.to_owned(),
    }
}

#[trace("TC-3006", "FR-056-AC-60")]
#[test]
fn a_float_field_model_explores_by_its_ieee_bits() {
    let mut world = float_world();
    let one = float_start(&mut world, "one", "3ff0000000000000");
    let zero = float_start(&mut world, "zero", "0000000000000000");

    let from_one = system(&world, vec![one], &["c1"]);
    let successors: Vec<u64> = successors_of(&from_one, 0)
        .iter()
        .map(|(_, state)| float_bits(&state.0, "c1"))
        .collect();
    assert_eq!(successors, [0xbff0_0000_0000_0000]);
    let from_one_stats = stats(&explore(&from_one));
    assert_eq!(from_one_stats.0, 2, "the two IEEE states are reachable");
    assert_eq!(from_one_stats.1, 2, "one candidate leaves each state");

    let sampled = sample_model(
        &from_one,
        10_000,
        &sampler(),
        424_242,
        0,
        2,
        &mut route::root(&route::bounds()),
    )
    .expect("the two-step float simulation completes");
    assert_eq!(sampled.trace.steps.len(), 2);
    assert!(sampled.trace.findings.is_empty(), "the run has no flag");
    let last_change = sampled.effects[1]
        .changed
        .iter()
        .find(|change| change.field == "a")
        .expect("the second flip changes a");
    let last_bits: Json = serde_json::from_str(last_change.post.as_deref().expect("post value"))
        .expect("the float effect is canonical JSON");
    assert_eq!(last_bits["bits"], "3ff0000000000000");

    let from_zero = system(&world, vec![zero], &["c1"]);
    let mut successors: Vec<u64> = successors_of(&from_zero, 0)
        .iter()
        .map(|(_, state)| float_bits(&state.0, "c1"))
        .collect();
    successors.sort_unstable();
    assert_eq!(successors, [0x0000_0000_0000_0000, 0x8000_0000_0000_0000]);
    let from_zero_stats = stats(&explore(&from_zero));
    assert_eq!(from_zero_stats.0, 2, "the signed-zero states are distinct");
    assert_eq!(from_zero_stats.1, 4, "each signed zero has two candidates");
}

/// FR-056-AC-58 (TC-3005): model state identity retains the Float64 bits of
/// a field, including the sign bit on zero.
#[trace(
    "TC-3005",
    "TC-1417",
    "FR-056-AC-58",
    "FR-106-AC-57",
    "FR-106-AC-58",
    "FR-101-AC-21"
)]
#[test]
fn float_model_state_keys_distinguish_signed_zero() {
    let mut document: Json =
        serde_json::from_slice(&counters_document(Vec::new(), false)).expect("fixture JSON");
    let counter = document["types"]
        .as_array_mut()
        .expect("the declared types")
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Counter"))
        .expect("Counter declaration");
    counter["fields"]
        .as_array_mut()
        .expect("Counter fields")
        .push(wire_field("a", "ix://filament/native/Float64", "required"));
    let mut world = build_world_document(
        serde_json::to_vec(&document).expect("fixture serializes"),
        "",
        false,
        false,
    )
    .expect("the Float64 model checks");
    let mut zero = |name, bits| {
        let mut object = object_json(&Obj("c1", 0, 0, None), false, false);
        object["fields"]["a"] = json!({"kind":"float64", "bits":bits});
        store_counter_snapshot(&mut world, name, object)
    };
    let plus_zero = zero("plus-zero", "0000000000000000");
    let minus_zero = zero("minus-zero", "8000000000000000");
    let system = system(&world, vec![plus_zero, minus_zero], &["c1"]);
    let initial = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs");
    assert_eq!(initial.len(), 2, "both signed-zero snapshots are admitted");
    let plus = initial
        .iter()
        .find(|state| float_bits(state.state(), "c1") == 0x0000_0000_0000_0000)
        .expect("the +0 state is present");
    let minus = initial
        .iter()
        .find(|state| float_bits(state.state(), "c1") == 0x8000_0000_0000_0000)
        .expect("the -0 state is present");
    let conversion = system.product_packing_conversion_bytes(minus);
    assert!(system
        .prepare_product_directory(plus, minus, conversion)
        .is_none());
    assert!(system
        .prepare_product_directory(minus, plus, conversion)
        .is_none());
    let (_, plus_key) = system
        .state_key(
            plus,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &route::root(&route::bounds()),
        )
        .expect("plus-zero key encodes");
    let (_, minus_key) = system
        .state_key(
            minus,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &route::root(&route::bounds()),
        )
        .expect("minus-zero key encodes");
    assert_ne!(
        plus_key, minus_key,
        "states differing only by signed zero have distinct keys"
    );
    let bounds = route::bounds();
    let ctx = route::root(&bounds);
    let layout = system
        .packed_layout(&ctx)
        .expect("the layout forms within the route bounds")
        .expect("the checked Float64 field has a fixed-width layout");
    let mut records = Vec::new();
    for (native, key) in [(plus, &plus_key), (minus, &minus_key)] {
        let record = system
            .pack_state(native, &ctx)
            .expect("packing stays within the route bounds")
            .expect("signed zero is a valid Binary64 value");
        let restored = layout
            .unpack(&record, ctx.bounds(), ctx.builder())
            .expect("unpacking stays within the route bounds")
            .expect("the record unpacks in its checked layout");
        assert_eq!(
            float_bits(&restored, "c1"),
            float_bits(native.state(), "c1")
        );
        assert_eq!(
            system
                .packed_state_key(&record, &ctx)
                .unwrap()
                .unwrap()
                .as_bytes(),
            key.as_bytes(),
        );
        records.push(record);
    }
    assert_ne!(
        records[0], records[1],
        "the sign bit changes the packed record"
    );
    let plus_payload = system
        .packed_state(plus, &route::root(&route::bounds()))
        .expect("packing stays within the route bounds")
        .expect("the exact canonical key is a retained fallback");
    let minus_payload = system
        .packed_state(minus, &route::root(&route::bounds()))
        .expect("packing stays within the route bounds")
        .expect("the exact canonical key is a retained fallback");
    assert_ne!(plus_payload, minus_payload);
    for (source, payload) in [(plus, plus_payload), (minus, minus_payload)] {
        assert!(payload
            .downcast_ref::<fsl_eval::simulation::model::PackedModelSnapshot>()
            .is_none());
        let restored = system
            .restore_packed_state(&payload, &route::root(&route::bounds()))
            .expect("the model recognizes its fallback")
            .expect("canonical fallback restores");
        assert_eq!(
            system
                .state_key(
                    &restored,
                    Default::default(),
                    &route::root(&route::bounds())
                )
                .expect("restored key")
                .0,
            system
                .state_key(source, Default::default(), &route::root(&route::bounds()))
                .expect("source key")
                .0,
        );
    }
}

/// FR-106-AC-57 (TC-1171): admitted Float snapshot fields, sets, and bags
/// retain the specified IEEE bit patterns.
#[trace("TC-1171", "FR-106-AC-57")]
#[test]
fn float_snapshot_admission_preserves_ieee_values_and_collections() {
    let mut world = float_world_with_body("", Vec::new());
    let snapshot = float_snapshot(
        &mut world,
        "float-values",
        json!({
            "a": {"kind": "float64", "bits": "3ff0000000000000"},
            "b": {"kind": "float64", "bits": "7ff8000000000001"},
            "f32": {"kind": "float32", "bits": "7f800001"},
            "levels": {"set": [
                {"kind": "float64", "bits": "fff0000000000000"},
                {"kind": "float64", "bits": "bff0000000000000"},
                {"kind": "float64", "bits": "8000000000000000"},
                {"kind": "float64", "bits": "0000000000000000"},
                {"kind": "float64", "bits": "3ff0000000000000"},
                {"kind": "float64", "bits": "7ff0000000000000"},
                {"kind": "float64", "bits": "7ff8000000000001"},
                {"kind": "float64", "bits": "7ff8000000000002"}
            ]},
            "taps": {"bag": [
                {"kind": "float32", "bits": "3f800000"},
                {"kind": "float32", "bits": "3f800000"}
            ]}
        }),
    );
    let system = system(&world, vec![snapshot], &["c1"]);
    let initial = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs");
    assert_eq!(initial.len(), 1);
    let state = initial[0].state();
    assert_eq!(float_bits(state, "c1"), 0x3ff0_0000_0000_0000);
    assert!(matches!(
        state.populations[&counters()]["c1"].fields.get(&field("b")).map(|value| &**value),
        Some(Value::Float(value)) if value.bits() == 0x7ff8_0000_0000_0001
    ));
    assert!(matches!(
        state.populations[&counters()]["c1"].fields.get(&field("f32")).map(|value| &**value),
        Some(Value::Float(value)) if value.width() == filament_exact::IeeeWidth::Binary32
            && value.bits() == 0x7f80_0001
    ));
    let Some(Value::Collection(levels)) = state.populations[&counters()]["c1"]
        .fields
        .get(&field("levels"))
        .map(|value| &**value)
    else {
        panic!("levels is an admitted Set<Float64>")
    };
    assert_eq!(levels.elements().len(), 8);
    let level_bits: Vec<u64> = levels
        .elements()
        .iter()
        .map(|value| match value {
            Value::Float(value) => value.bits(),
            other => panic!("a Float64 set member: {other:?}"),
        })
        .collect();
    assert_eq!(
        level_bits,
        vec![
            0xfff0_0000_0000_0000,
            0xbff0_0000_0000_0000,
            0x8000_0000_0000_0000,
            0x0000_0000_0000_0000,
            0x3ff0_0000_0000_0000,
            0x7ff0_0000_0000_0000,
            0x7ff8_0000_0000_0001,
            0x7ff8_0000_0000_0002,
        ]
    );
    let Some(Value::Collection(taps)) = state.populations[&counters()]["c1"]
        .fields
        .get(&field("taps"))
        .map(|value| &**value)
    else {
        panic!("taps is an admitted Bag<Float32>")
    };
    assert_eq!(taps.elements().len(), 2);
    assert!(taps
        .elements()
        .iter()
        .all(|value| matches!(value, Value::Float(value) if value.bits() == 0x3f80_0000)));
}

/// FR-106-AC-57: the evaluator executes a checked Float field graph over
/// snapshot values, retaining strict refusal and nearest-even behavior.
#[trace("TC-3005", "FR-056-AC-57", "FR-106-AC-57")]
#[test]
fn checked_float_field_graph_evaluates_exact_and_rounded_sums() {
    let clauses = concat!(
        "invariant StrictSum using v on M::Counter at current { ",
        "self.reading + self.limit = self.limit }\n",
        "invariant RoundedSum using v on M::Counter at current { ",
        "convert<Float64[nearest-even]>(self.reading) + ",
        "convert<Float64[nearest-even]>(self.limit) <= ",
        "convert<Float64[nearest-even]>(self.limit) }\n",
    );
    let mut world = float_world_with_body(clauses, Vec::new());
    let snapshot = float_snapshot(
        &mut world,
        "float-rounding",
        json!({
            "reading": {"kind": "float64", "bits": "3ff0000000000000"},
            "limit": {"kind": "float64", "bits": "3ca0000000000000"}
        }),
    );
    let system = system(&world, vec![snapshot], &["c1"]);
    let state = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let findings = system
        .successors(&state, &mut route::root(&route::bounds()))
        .expect("evaluates checked clauses")
        .findings;
    assert!(findings.iter().any(|finding| matches!(
        finding,
        ModelFinding::InvariantUndetermined { clause, evaluation, .. }
            if clause == "StrictSum" && matches!(evaluation.as_ref(), ClauseOutcome::KernelRefused(_))
    )), "strict exact addition refuses its inexact result: {findings:?}");
    assert!(
        findings.iter().any(|finding| matches!(
            finding,
            ModelFinding::InvariantViolated { clause, .. } if clause == "RoundedSum"
        )),
        "nearest-even sum is evaluated before comparison: {findings:?}"
    );
}

/// FR-106-AC-58: checked comparisons evaluate NaN and signed zero through
/// admitted fields, while the Float64 set retains both zero encodings.
#[trace("TC-3005", "FR-056-AC-58", "FR-106-AC-58")]
#[test]
fn checked_float_field_graph_compares_nan_and_signed_zero() {
    let comparisons = concat!(
        "invariant Equal using v on M::Counter at current { self.a = self.b }\n",
        "invariant NotEqual using v on M::Counter at current { self.a != self.b }\n",
        "invariant Less using v on M::Counter at current { self.a < self.b }\n",
        "invariant LessEqual using v on M::Counter at current { self.a <= self.b }\n",
        "invariant LevelsSelf using v on M::Counter at current { self.levels = self.levels }"
    );
    let mut nan_world = float_world_with_body(comparisons, Vec::new());
    let nan = float_snapshot(
        &mut nan_world,
        "nan-comparison",
        json!({
            "a": {"kind": "float64", "bits": "7ff8000000000001"},
            "b": {"kind": "float64", "bits": "7ff8000000000001"}
        }),
    );
    let nan_system = system(&nan_world, vec![nan], &["c1"]);
    let nan_state = nan_system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let nan_findings = nan_system
        .successors(&nan_state, &mut route::root(&route::bounds()))
        .expect("evaluates checked NaN comparison")
        .findings;
    assert!(
        nan_findings.iter().any(|finding| matches!(
            finding,
            ModelFinding::InvariantViolated { clause, .. } if clause == "Equal"
        )),
        "numeric equality of NaN is false: {nan_findings:?}"
    );
    assert!(
        !nan_findings.iter().any(|finding| matches!(
            finding,
            ModelFinding::InvariantUndetermined { clause, .. } if clause == "NotEqual"
        )),
        "NaN inequality must be determined: {nan_findings:?}"
    );
    assert!(
        !nan_findings.iter().any(|finding| matches!(
            finding,
            ModelFinding::InvariantViolated { clause, .. } if clause == "NotEqual"
        )),
        "numeric inequality of NaN is true: {nan_findings:?}"
    );
    for clause in ["Less", "LessEqual"] {
        assert!(
            nan_findings.iter().any(|finding| matches!(
                finding,
                ModelFinding::InvariantViolated { clause: found, .. } if found == clause
            )),
            "ordered comparison with NaN is false for {clause}: {nan_findings:?}"
        );
    }
    assert!(
        !nan_findings.iter().any(|finding| matches!(
            finding,
            ModelFinding::InvariantUndetermined { clause, .. }
                if clause == "Less" || clause == "LessEqual"
        )),
        "NaN ordered comparisons must be determined: {nan_findings:?}"
    );

    let mut zero_world = float_world_with_body(comparisons, Vec::new());
    let plus_zero = float_snapshot(
        &mut zero_world,
        "plus-zero-graph",
        json!({
            "a": {"kind": "float64", "bits": "0000000000000000"},
            "b": {"kind": "float64", "bits": "8000000000000000"},
            "levels": {"set": [
                {"kind": "float64", "bits": "0000000000000000"},
                {"kind": "float64", "bits": "8000000000000000"}
            ]}
        }),
    );
    let minus_zero = float_snapshot(
        &mut zero_world,
        "minus-zero-graph",
        json!({
            "a": {"kind": "float64", "bits": "8000000000000000"},
            "b": {"kind": "float64", "bits": "8000000000000000"},
            "levels": {"set": [
                {"kind": "float64", "bits": "0000000000000000"},
                {"kind": "float64", "bits": "8000000000000000"}
            ]}
        }),
    );
    let zero_system = system(&zero_world, vec![plus_zero, minus_zero], &["c1"]);
    let initial = zero_system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs");
    assert_eq!(initial.len(), 2);
    for state in &initial {
        let findings = zero_system
            .successors(state, &mut route::root(&route::bounds()))
            .expect("evaluates checked signed-zero comparison")
            .findings;
        for clause in ["Equal", "LessEqual", "LevelsSelf"] {
            assert!(
                !findings.iter().any(|finding| matches!(
                    finding,
                    ModelFinding::InvariantUndetermined { clause: found, .. }
                        if found == clause
                )),
                "signed zero invariant {clause} is determined: {findings:?}"
            );
            assert!(
                !findings.iter().any(|finding| matches!(
                    finding,
                    ModelFinding::InvariantViolated { clause: found, .. } if found == clause
                )),
                "signed zero invariant {clause} holds: {findings:?}"
            );
        }
        for clause in ["NotEqual", "Less"] {
            assert!(
                findings.iter().any(|finding| matches!(
                    finding,
                    ModelFinding::InvariantViolated { clause: found, .. } if found == clause
                )),
                "signed zero invariant {clause} is false: {findings:?}"
            );
        }
        assert!(
            !findings.iter().any(|finding| matches!(
                finding,
                ModelFinding::InvariantUndetermined { clause, .. }
                    if clause == "NotEqual" || clause == "Less"
            )),
            "signed zero comparisons are determined: {findings:?}"
        );
        let Some(Value::Collection(levels)) = state.state().populations[&counters()]["c1"]
            .fields
            .get(&field("levels"))
            .map(|value| &**value)
        else {
            panic!("levels is an admitted Set<Float64>")
        };
        assert_eq!(levels.elements().len(), 2);
    }
    let (_, plus_key) = zero_system
        .state_key(
            &initial[0],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &route::root(&route::bounds()),
        )
        .expect("plus-zero state key encodes");
    let (_, minus_key) = zero_system
        .state_key(
            &initial[1],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &route::root(&route::bounds()),
        )
        .expect("minus-zero state key encodes");
    assert_ne!(
        plus_key, minus_key,
        "the state key retains signed-zero bits"
    );
}

/// FR-106-AC-58: malformed Float bit payloads and Float kinds in the wrong
/// declared slots refuse through snapshot admission.
#[trace("TC-1171", "FR-106-AC-58")]
#[test]
fn float_snapshot_decoder_refuses_malformed_bits_and_wrong_slots() {
    // FR-106: a refusal's `path` is the absolute field prefix plus the typed
    // steps below it, here the one set element.
    let levels_element = |index| {
        vec![
            PathStep::Field("populations".to_owned()),
            PathStep::Index(0),
            PathStep::Field("objects".to_owned()),
            PathStep::Index(0),
            PathStep::Field("fields".to_owned()),
            PathStep::Field("levels".to_owned()),
            PathStep::Index(index),
        ]
    };
    let mut world = float_world_with_body("", Vec::new());
    let model = world.model();
    let cases = [
        (
            "uppercase",
            "a",
            json!({"kind":"float64", "bits":"3FF0000000000000"}),
            "invalid-value",
            "bits",
        ),
        (
            "short",
            "a",
            json!({"kind":"float64", "bits":"3ff000000000000"}),
            "invalid-value",
            "bits",
        ),
        (
            "long",
            "a",
            json!({"kind":"float64", "bits":"03ff00000000000000"}),
            "invalid-value",
            "bits",
        ),
        (
            "bad-hex",
            "a",
            json!({"kind":"float64", "bits":"3ff000000000000g"}),
            "invalid-value",
            "bits",
        ),
        (
            "prefixed",
            "a",
            json!({"kind":"float64", "bits":"0x3ff0000000000000"}),
            "invalid-value",
            "bits",
        ),
        (
            "short-width",
            "f32",
            json!({"kind":"float32", "bits":"3f80000"}),
            "invalid-value",
            "bits",
        ),
        (
            "wide-width",
            "f32",
            json!({"kind":"float32", "bits":"00003f8000000000"}),
            "invalid-value",
            "bits",
        ),
        (
            "number",
            "a",
            json!({"kind":"float64", "bits":0}),
            "wrong-value-kind",
            "bits",
        ),
        (
            "missing",
            "a",
            json!({"kind":"float64"}),
            "missing-member",
            "bits",
        ),
        (
            "extra",
            "a",
            json!({"kind":"float64", "bits":"3ff0000000000000", "value":"1"}),
            "unknown-member",
            "value",
        ),
        (
            "bad-kind",
            "a",
            json!({"kind":"Float64", "bits":"3ff0000000000000"}),
            "invalid-value",
            "kind",
        ),
        (
            "f32-in-f64",
            "a",
            json!({"kind":"float32", "bits":"3f800000"}),
            "wrong-value-kind",
            "kind",
        ),
        (
            "f64-in-f32",
            "f32",
            json!({"kind":"float64", "bits":"3ff0000000000000"}),
            "wrong-value-kind",
            "kind",
        ),
        (
            "float-in-integer",
            "value",
            json!({"kind":"float64", "bits":"3ff0000000000000"}),
            "wrong-value-kind",
            "kind",
        ),
    ];
    for (name, field, value, cause, member) in cases {
        let snapshot = float_snapshot(&mut world, name, json!({field: value}));
        let failure = model
            .admit_initial(
                &world.snapshots,
                &snapshot,
                ObservationLimits::default(),
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect_err("the malformed Float snapshot refuses");
        let AdmissionFailure::Refused(record) = failure else {
            panic!("case {name} refuses with a diagnostic record");
        };
        assert_eq!(
            record.catalog.code(),
            "invalid_runtime_input",
            "case {name}"
        );
        assert_eq!(record.catalog.cause(), cause, "case {name}");
        assert_eq!(
            record.fields.get("member").map(String::as_str),
            Some(member),
            "case {name} identifies the malformed native member"
        );
        assert_eq!(
            record.fields.get("field").map(String::as_str),
            Some(field),
            "case {name} identifies the declared field"
        );
        // FR-663: `path` is the RFC 6901 pointer to the failing member in
        // the document's own spelling, or to the containing object for a
        // member the document lacks.
        let pointer = if cause == "missing-member" {
            format!("/populations/0/objects/0/fields/{field}")
        } else {
            format!("/populations/0/objects/0/fields/{field}/{member}")
        };
        assert_eq!(
            record.fields.get("path").map(String::as_str),
            Some(pointer.as_str()),
            "case {name} identifies the failing member by its document pointer"
        );
        // FR-106: `record.path` is the absolute field prefix plus the typed
        // steps, which here are the one malformed native member.
        assert_eq!(
            record.path,
            vec![
                PathStep::Field("populations".to_owned()),
                PathStep::Index(0),
                PathStep::Field("objects".to_owned()),
                PathStep::Index(0),
                PathStep::Field("fields".to_owned()),
                PathStep::Field(field.to_owned()),
                PathStep::Field(member.to_owned()),
            ],
            "case {name} carries the absolute field prefix and the typed steps"
        );
    }
    let duplicate = float_snapshot(
        &mut world,
        "duplicate-zero",
        json!({"levels": {"set": [
            {"kind":"float64", "bits":"0000000000000000"},
            {"kind":"float64", "bits":"0000000000000000"}
        ]}}),
    );
    let failure = model
        .admit_initial(
            &world.snapshots,
            &duplicate,
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect_err("duplicate Float set members refuse");
    let AdmissionFailure::Refused(record) = failure else {
        panic!("duplicate Float set members refuse");
    };
    assert_eq!(record.catalog.code(), "invalid_runtime_input");
    assert_eq!(record.catalog.cause(), "duplicate-member");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("levels")
    );
    assert_eq!(
        record.fields.get("earlier-index").map(String::as_str),
        Some("0")
    );
    assert_eq!(record.path, levels_element(1));
    let duplicate_nan = float_snapshot(
        &mut world,
        "duplicate-nan",
        json!({"levels": {"set": [
            {"kind":"float64", "bits":"7ff8000000000001"},
            {"kind":"float64", "bits":"7ff8000000000001"}
        ]}}),
    );
    let failure = model
        .admit_initial(
            &world.snapshots,
            &duplicate_nan,
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect_err("duplicate Float NaN members refuse");
    let AdmissionFailure::Refused(record) = failure else {
        panic!("duplicate Float NaN members refuse");
    };
    assert_eq!(record.catalog.code(), "invalid_runtime_input");
    assert_eq!(record.catalog.cause(), "duplicate-member");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("levels")
    );
    assert_eq!(
        record.fields.get("earlier-index").map(String::as_str),
        Some("0")
    );
    assert_eq!(record.path, levels_element(1));
}

/// FR-106-AC-57: a large unique Float set is admitted through the canonical
/// membership-key path, not an all-pairs uniqueness scan.
#[trace("TC-1171", "FR-106-AC-57")]
#[test]
fn a_large_unique_float_set_is_admitted() {
    let mut world = float_world_with_body_and_set_bound("", Vec::new(), 8192);
    let levels = (0..8192_u64)
        .map(|bits| json!({"kind":"float64", "bits":format!("{bits:016x}")}))
        .collect::<Vec<_>>();
    let snapshot = float_snapshot(
        &mut world,
        "large-float-set",
        json!({"levels":{"set":levels}}),
    );
    let system = system(&world, vec![snapshot], &["c1"]);
    let initial = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs");
    assert_eq!(initial.len(), 1, "the large unique set is admitted");
    let Some(Value::Collection(levels)) = initial[0].state().populations[&counters()]["c1"]
        .fields
        .get(&field("levels"))
        .map(|value| &**value)
    else {
        panic!("levels is an admitted Set<Float64>")
    };
    assert_eq!(levels.elements().len(), 8192);
}

/// ADR-018 UE-6, V-6: a contract conjunction the evaluator refuses or leaves
/// without a Boolean is no undefined value. The finding built from an
/// undefined precondition, with its outcome replaced by a refused one, is not
/// an undefined contract and is a refused one, so the successors stay
/// undecided and no engine refutes on it.
#[trace("FR-142-AC-9")]
#[test]
fn a_refused_contract_conjunction_is_not_an_undefined_contract() {
    let world = OrdersWorld::new("pre Low using v on M::A::ready { self.ready() }");
    let system = world.system();
    let state = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let findings = system
        .successors(&state, &mut route::root(&route::bounds()))
        .expect("expands")
        .findings;
    let [ModelFinding::ContractUndetermined {
        transition,
        candidate,
        clause,
        evaluation,
    }] = &findings[..]
    else {
        panic!("one contract finding: {findings:?}")
    };
    assert!(evaluation.undefined_cause().is_some());
    let undefined = findings[0].undefined_contract().expect("undefined");
    assert_eq!(undefined.guard_of.as_ref(), Some(transition));
    assert!(!findings[0].is_refused_contract());
    let refused = ModelFinding::ContractUndetermined {
        transition: transition.clone(),
        candidate: candidate.clone(),
        clause: clause.clone(),
        evaluation: fsl_eval::simulation::model::SharedClauseOutcome::from_shared(
            clause.clone(),
            std::sync::Arc::new(ClauseOutcome::NotBoolean),
        ),
    };
    assert!(refused.undefined_contract().is_none(), "{refused:?}");
    assert!(refused.is_refused_contract(), "{refused:?}");
}
