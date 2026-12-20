// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-155 (TC-574, TC-575, TC-589): the read, write and enabling footprints
//! of model transitions, derived from checked clauses and frames, decided
//! independent or dependent, and enforced against what a step reads.

use crate::support::route;
use filament_semantic_value::checking::CheckMode;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::key::DeclarationKey;
use filament_checked::model::observation::Observation;
use filament_checked::model::operation::OperationLookup;
use filament_checked::model::temporal::FormulaNode;
use filament_exact::{ObjectReference, StorageBox, Value, ValueType};
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimState, ModelSimulationRequest, ModelSystem, PopulationUniverse,
    WithinStop,
};
use fsl_eval::simulation::{independent, Footprint, Location, TransitionSystem};
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::footprint::{
    derive_atom_reads, derive_footprint, FootprintObject, SymbolicFootprint, SymbolicLocation,
};
use fsl_semantics::model::intake::{admit_unit, meaning};
use fsl_semantics::model::observation::{
    declared_type_universe_for, DocumentRef, ObservationLimits,
};
use fsl_semantics::model::population::{
    decide_frame, FrameCharge, FrameDecision, FrameObject, FrameStop,
};
use fsl_semantics::model::refusal::ModelRefusalCause;
use fsl_semantics::model::state::StateObjects;
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};
use std::sync::Arc;

const PACKAGE: &str = "test/footprints";

fn ident(suffix: &str) -> String {
    format!("ix://{PACKAGE}/{suffix}")
}

fn key(suffix: &str) -> DeclarationKey {
    DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident(suffix),
    }
}

// ---------------------------------------------------------------------------
// The fixture domain packages
// ---------------------------------------------------------------------------

fn origin(identity: &str) -> Json {
    json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
        "inputIdentities": [identity]}})
}

fn one() -> Json {
    json!({"lower": 1, "upper": 1, "ordered": false, "unique": true})
}

/// An object type with its fields and operations.
fn object_type(name: &str, fields: Vec<Json>, operations: Vec<Json>) -> Json {
    object_type_extending(name, &[], fields, operations)
}

/// An object type extending `supertypes`.
fn object_type_extending(
    name: &str,
    supertypes: &[&str],
    fields: Vec<Json>,
    operations: Vec<Json>,
) -> Json {
    let identity = ident(name);
    let supertypes: Vec<String> = supertypes.iter().map(|name| ident(name)).collect();
    json!({
        "identity": identity, "displayName": identity,
        "kind": {"module": PACKAGE, "name": "object_type"}, "roles": [],
        "origin": origin(&identity), "constraints": [], "extensions": [],
        "unknownPolicy": "reject",
        "supertypes": supertypes, "fields": fields, "operations": operations, "relationships": [],
    })
}

/// A field of `owner`: `presence` is `required` or `optional`.
fn field(owner: &str, name: &str, type_ref: &str, presence: &str) -> Json {
    let identity = ident(&format!("{owner}/{name}"));
    json!({
        "identity": identity, "name": name, "typeRef": type_ref, "presence": presence,
        "nullable": false, "defaultKind": "none", "multiplicity": one(),
        "origin": origin(&identity),
    })
}

/// A bounded integer type `0..=upper`.
fn level(name: &str, upper: u64) -> Json {
    let identity = ident(name);
    let constraint = |keyword: &str, value: String| {
        json!({
            "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"), "origin": origin(&identity),
        })
    };
    json!({
        "identity": identity, "displayName": identity,
        "kind": {"module": PACKAGE, "name": "value_type"}, "roles": [],
        "origin": origin(&identity), "extensions": [], "unknownPolicy": "reject",
        "scalar": "integer",
        "constraints": [constraint("min", "0".into()), constraint("max", upper.to_string())],
    })
}

/// An operation of `owner` over `(name, type)` parameters, with `frame`.
fn operation(
    owner: &str,
    name: &str,
    params: &[(&str, &str)],
    returns: Option<&str>,
    frame: &Json,
) -> Json {
    let identity = ident(&format!("{owner}/{name}"));
    let params: Vec<Json> = params
        .iter()
        .map(|(parameter, type_ref)| {
            let parameter_identity = format!("{identity}/{parameter}");
            json!({
                "identity": parameter_identity, "name": parameter, "typeRef": type_ref,
                "presence": "required", "nullable": false, "defaultKind": "none",
                "multiplicity": one(), "origin": origin(&parameter_identity),
            })
        })
        .collect();
    let mut node = json!({
        "identity": identity, "name": name, "params": params, "pre": [], "post": [],
        "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
            "startLine": 1, "startColumn": 1}},
        "frame": frame,
    });
    if let Some(type_ref) = returns {
        node["returns"] = json!({"typeRef": type_ref, "nullable": false, "multiplicity": one()});
    }
    node
}

/// A frame: the type-wide `modifies`, `creates` and `deletes` entries, and
/// the receiver-scoped members (`modifies_receiver`, `deletes_receiver`).
fn frame(members: &Json) -> Json {
    let mut frame = json!({"modifies": [], "creates": [], "deletes": []});
    for (name, value) in members.as_object().expect("frame members") {
        frame[name] = value.clone();
    }
    frame
}

fn document(types: Vec<Json>, populations: &[(&str, &str)]) -> Vec<u8> {
    let constructs: Vec<Json> = [
        ("object_type", meaning::OBJECT_TYPE),
        ("population", meaning::POPULATION),
        ("value_type", meaning::VALUE_TYPE),
    ]
    .into_iter()
    .filter(|(name, _)| {
        *name == "population" || types.iter().any(|node| node["kind"]["name"] == *name)
    })
    .map(|(name, meaning)| {
        json!({"kind": {"module": PACKAGE, "name": name}, "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record", "members": {},
                "meaning": meaning}})
    })
    .collect();
    let populations: Vec<Json> = populations
        .iter()
        .map(|(name, member)| {
            let identity = ident(name);
            json!({
                "identity": identity, "displayName": identity,
                "kind": {"module": PACKAGE, "name": "population"},
                "members": [ident(member)], "extent": "closed", "origin": origin(&identity),
            })
        })
        .collect();
    json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": ident("spec"), "version": "1.0.0", "dialect": "spec-bundle"},
        "package": {"identity": PACKAGE, "version": "1.0.0",
            "mappingVersions": [], "profileVersions": []},
        "occurrences": [], "extensions": [],
        "constructs": constructs, "types": types, "populations": populations,
    })
    .to_string()
    .into_bytes()
}

// ---------------------------------------------------------------------------
// A checked package over a fixture
// ---------------------------------------------------------------------------

struct Subject {
    package: CheckedPackage,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    header: Json,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
}

/// The fixture `document` checked with `clauses` as its unit.
fn subject(document: Vec<u8>, clauses: &[&str]) -> Subject {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let packages = fsl_model_intake::package_input(
        [document.as_slice()],
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\n\
         profile t0 = \"filament.temporal.infinite-trace/v1\";\n\
         model M = \"{PACKAGE}\";\n\
         function Noop using v(): Boolean pure {{ true }}\n{}\n",
        clauses.join("\n"),
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "fr-155"),
        "fr-155.native",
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
            &qsl3309_parser_context,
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
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    Subject {
        package: CheckedPackage::link(graph),
        header: json!({"identity": PACKAGE}),
        packages,
        snapshots: BTreeMap::new(),
    }
}

/// One object of a snapshot: its population, key, type and field values.
struct Obj {
    population: &'static str,
    key: &'static str,
    object_type: &'static str,
    fields: Json,
}

fn integer(value: i64) -> Json {
    json!({"integer": value.to_string()})
}

fn boolean(value: bool) -> Json {
    json!({"boolean": value})
}

fn reference(population: &str, key: &str) -> Json {
    json!({"reference": {"population": ident(population), "key": key}})
}

fn present(value: &Json) -> Json {
    json!({"present": value})
}

fn absent() -> Json {
    json!({"absent": {}})
}

impl Subject {
    /// The initial snapshot `name`, anchored `{initialization, start}`.
    fn start(&mut self, name: &str, populations: &[&str], objects: &[Obj]) -> DocumentRef {
        let listed: Vec<Json> = populations
            .iter()
            .map(|population| {
                let members: Vec<Json> = objects
                    .iter()
                    .filter(|object| object.population == *population)
                    .map(|object| {
                        json!({"key": object.key, "type": ident(object.object_type),
                            "fields": object.fields})
                    })
                    .collect();
                json!({"population": ident(population), "complete": true, "objects": members})
            })
            .collect();
        let document = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": name},
            "observation": "current", "model": self.header,
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": listed,
        });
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

    fn model(&self) -> fsl_semantics::model::state::StateModel {
        fsl_semantics::model::state::StateModel::new(
            self.package.checked().model_selections(),
            self.package
                .checked()
                .scope()
                .types()
                .checked_copy(&route::bounds(), &route::builder(route::STORAGE_BYTES))
                .expect("the route admits the type environment copy"),
            &self.packages,
            ModelNormalizationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("model views")
    }

    /// The reference to `object` of `object_type`, derived from the
    /// package's own universe rule rather than from the simulator.
    fn reference(&self, object_type: &str, object: &str) -> ObjectReference {
        let (effective, universe) = declared_type_universe_for(
            self.package.checked().model_selections(),
            &self.packages,
            ModelNormalizationLimits::default(),
            &key(object_type),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("universe derives")
        .expect("the type is declared");
        crate::object_reference(universe, effective, crate::object_id(object))
    }

    fn system<'s>(
        &'s self,
        initial: DocumentRef,
        universes: &[(&str, &[&str])],
    ) -> ModelSystem<'s> {
        ModelSystem::new(
            ModelSimulationRequest {
                input: fsl_eval::simulation::model::ModelCheckInput::source(&self.package),
                packages: &self.packages,
                snapshots: &self.snapshots,
                initial: vec![initial],
                universes: universes
                    .iter()
                    .map(|(population, keys)| PopulationUniverse {
                        population: key(population),
                        keys: keys.iter().map(|key| (*key).to_owned()).collect(),
                    })
                    .collect(),
                limits: fsl_eval::simulation::model::SubjectRunLimits {
                    normalization: ModelNormalizationLimits::default(),
                    observation: ObservationLimits::default(),
                    expansion: ExpansionLimits {
                        max_candidates: 1_000_000,
                    },
                    emit: fsl_package::EmitLimits::fixture(),
                },
            },
            &mut route::root(&route::bounds()),
        )
        .expect("the system admits")
    }

    /// The symbolic footprint of `operation` on `object_type`, with each
    /// reference parameter bound to an object of its declared type.
    fn symbolic(&self, object_type: &str, operation: &str) -> SymbolicFootprint {
        self.symbolic_for(object_type, operation, &[])
    }

    /// The symbolic footprint of `operation` on `object_type`, with the
    /// reference parameters named in `bound` bound to objects of the given
    /// types and the others bound to objects of their declared types.
    fn symbolic_for(
        &self,
        object_type: &str,
        operation: &str,
        bound: &[(&str, &str)],
    ) -> SymbolicFootprint {
        let graph = self.package.checked();
        let model = self.model();
        let identity = model
            .type_identity(&key(object_type))
            .expect("the type is declared");
        let Ok(OperationLookup::Declared {
            declaring,
            operation,
        }) = graph.scope().operations().resolve(
            graph.scope().types(),
            identity.clone(),
            operation,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        else {
            panic!("{object_type} declares no operation {operation}");
        };
        let arguments: Vec<(String, filament_exact::EffectiveId)> = operation
            .parameters()
            .iter()
            .filter_map(|(name, value_type)| {
                let declared = match value_type {
                    filament_exact::ValueType::Reference(declared) => declared.clone(),
                    _ => return None,
                };
                let actual = bound
                    .iter()
                    .find(|(parameter, _)| parameter == name)
                    .map_or(declared, |(_, type_name)| {
                        model
                            .type_identity(&key(type_name))
                            .expect("the type is declared")
                    });
                Some((name.clone(), actual))
            })
            .collect();
        derive_footprint(
            &self.package,
            &model,
            identity,
            declaring,
            operation,
            &arguments,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("a footprint derives")
    }
}

// ---------------------------------------------------------------------------
// Transitions and their canonical texts
// ---------------------------------------------------------------------------

/// A reference's canonical text, as a transition names a receiver or a
/// reference argument.
fn reference_text(reference: &ObjectReference) -> String {
    format!(
        r#"{{"identity":"{}","object_type":{},"type":"reference","universe":{}}}"#,
        reference.object().as_str(),
        crate::support::ids::effective_json(reference.object_type()),
        crate::support::ids::node_json(reference.universe().root_type()),
    )
}

/// The transition of `object_type`'s `operation` on `receiver` with the
/// canonical texts `arguments`.
fn transition(
    object_type: &str,
    operation: &str,
    receiver: &ObjectReference,
    arguments: Vec<String>,
) -> ModelTransition {
    let operation = format!(
        r#"{{"node":"{}","package":"{PACKAGE}"}}"#,
        ident(&format!("{object_type}/{operation}"))
    );
    ModelTransition::new(
        operation,
        Some(reference_text(receiver)),
        arguments,
        filament_canonical::Limits::new(1 << 20),
    )
    .expect("a transition")
}

// ---------------------------------------------------------------------------
// Comparing footprints
// ---------------------------------------------------------------------------

fn field_of(object: &FootprintObject, name: &str) -> SymbolicLocation {
    SymbolicLocation::Field {
        object: object.clone(),
        field: key(name),
    }
}

fn symbolic(locations: impl IntoIterator<Item = SymbolicLocation>) -> BTreeSet<SymbolicLocation> {
    locations.into_iter().collect()
}

fn any_field(name: &str) -> SymbolicLocation {
    SymbolicLocation::AnyField { field: key(name) }
}

fn membership(population: &str, object: &FootprintObject) -> SymbolicLocation {
    SymbolicLocation::Membership {
        population: key(population),
        object: object.clone(),
    }
}

fn any_membership(population: &str) -> SymbolicLocation {
    SymbolicLocation::AnyMembership {
        population: key(population),
    }
}

fn any_membership_location(population: &str) -> Location {
    Location::AnyMembership {
        population: key(population),
    }
}

fn field_at(object: &ObjectReference, name: &str) -> Location {
    Location::Field {
        object: object.clone(),
        field: key(name),
    }
}

fn member_of(population: &str, object: &ObjectReference) -> Location {
    Location::Membership {
        population: key(population),
        object: object.clone(),
    }
}

fn locations(locations: impl IntoIterator<Item = Location>) -> BTreeSet<Location> {
    locations.into_iter().collect()
}

// ---------------------------------------------------------------------------
// TC-574: the Counter subject
// ---------------------------------------------------------------------------

const COUNTER_CLAUSES: [&str; 6] = [
    "pre BumpLow using v on M::Counter::bump { self.v < 2 }",
    "post BumpUp using v on M::Counter::bump { self.v - pre(self.v) = 1 }",
    "pre BumpAllLow using v on M::Counter::bumpAll { self.v < 2 }",
    "post BumpAllUp using v on M::Counter::bumpAll { self.v - pre(self.v) = 1 }",
    "post CopyPeer using v on M::Counter::copy { self.v = self.peer.v }",
    "pre GiveLow using v on M::Counter::give { dest.v < 2 }",
];

fn counters_subject() -> Subject {
    let counter = ident("Counter");
    let operations = vec![
        operation(
            "Counter",
            "bump",
            &[],
            None,
            &frame(&json!({"modifies_receiver": [ident("Counter/v")]})),
        ),
        operation(
            "Counter",
            "bumpAll",
            &[],
            None,
            &frame(&json!({"modifies": [ident("Counter/v")]})),
        ),
        operation(
            "Counter",
            "copy",
            &[],
            None,
            &frame(&json!({"modifies_receiver": [ident("Counter/v")]})),
        ),
        operation(
            "Counter",
            "give",
            &[("dest", &counter)],
            None,
            &frame(&json!({"modifies_receiver": [ident("Counter/v")]})),
        ),
        operation(
            "Counter",
            "spawn",
            &[],
            None,
            &frame(&json!({"creates": [counter]})),
        ),
    ];
    subject(
        document(
            vec![
                level("Level", 2),
                object_type(
                    "Counter",
                    vec![
                        field("Counter", "v", &ident("Level"), "required"),
                        field("Counter", "peer", &counter, "required"),
                    ],
                    operations,
                ),
            ],
            &[("counters", "Counter")],
        ),
        &COUNTER_CLAUSES,
    )
}

/// Counters `a`, `b` and `c` at zero, each pointing at the next.
fn counters_start(subject: &mut Subject) -> DocumentRef {
    let counter = |key, peer| Obj {
        population: "counters",
        key,
        object_type: "Counter",
        fields: json!({"v": integer(0), "peer": reference("counters", peer)}),
    };
    subject.start(
        "s0",
        &["counters"],
        &[counter("a", "b"), counter("b", "c"), counter("c", "a")],
    )
}

const COUNTER_KEYS: [(&str, &[&str]); 1] = [("counters", &["a", "b", "c", "d"])];

/// Footprints of `operation` on `receiver` with `arguments`, at the initial
/// state of `system`.
fn footprint_of(
    system: &ModelSystem<'_>,
    operation: &str,
    receiver: &ObjectReference,
    arguments: &[&ObjectReference],
) -> Footprint {
    let arguments = arguments
        .iter()
        .map(|argument| reference_text(argument))
        .collect();
    system
        .footprint(
            &transition("Counter", operation, receiver, arguments),
            &route::root(&route::bounds()),
        )
        .expect("a footprint instantiates")
}

/// FR-155-AC-1: `bump` reads and writes only its receiver's `v` and reads the
/// receiver's membership, instantiated per receiver; two receivers are
/// independent and one receiver is not independent of itself.
#[trace("TC-574", "FR-155-AC-1")]
#[test]
fn a_receiver_scoped_bump_touches_only_its_own_counter() {
    let mut subject = counters_subject();
    let start = counters_start(&mut subject);
    let system = subject.system(start, &COUNTER_KEYS);

    let symbolic_bump = subject.symbolic("Counter", "bump");
    let receiver = FootprintObject::Receiver;
    assert_eq!(
        symbolic_bump.reads,
        symbolic([
            field_of(&receiver, "Counter/v"),
            membership("counters", &receiver)
        ])
    );
    assert_eq!(
        symbolic_bump.writes,
        symbolic([field_of(&receiver, "Counter/v")])
    );
    assert_eq!(symbolic_bump.enabling, symbolic_bump.reads);

    let (a, b) = (
        subject.reference("Counter", "a"),
        subject.reference("Counter", "b"),
    );
    let bump_a = footprint_of(&system, "bump", &a, &[]);
    let bump_b = footprint_of(&system, "bump", &b, &[]);
    assert_eq!(
        bump_a.reads,
        locations([field_at(&a, "Counter/v"), member_of("counters", &a)])
    );
    assert_eq!(bump_a.writes, locations([field_at(&a, "Counter/v")]));
    assert_eq!(bump_a.enabling, bump_a.reads);
    assert!(independent(&bump_a, &bump_b));
    assert!(!independent(&bump_a, &bump_a));
}

/// An every-object frame writes the field on any object; a
/// post clause reading a navigated field reads the reference and the field
/// on any object; a reference parameter's field and membership are in the
/// enabling footprint; a creation writes the population's membership. The
/// two quantification clauses of FR-155-AC-2, over `M::counters` (FR-391),
/// are `named_population`'s.
#[trace("TC-574", "FR-155-AC-2")]
#[test]
fn every_object_frames_navigation_parameters_and_creation_widen_the_footprint() {
    let mut subject = counters_subject();
    let start = counters_start(&mut subject);
    let system = subject.system(start, &COUNTER_KEYS);
    let receiver = FootprintObject::Receiver;

    let bump_all = subject.symbolic("Counter", "bumpAll");
    assert_eq!(bump_all.writes, symbolic([any_field("Counter/v")]));

    let copy = subject.symbolic("Counter", "copy");
    assert_eq!(
        copy.reads,
        symbolic([
            field_of(&receiver, "Counter/peer"),
            any_field("Counter/v"),
            membership("counters", &receiver),
        ])
    );

    let target = FootprintObject::Param("dest".to_owned());
    let give = subject.symbolic("Counter", "give");
    assert_eq!(
        give.enabling,
        symbolic([
            field_of(&target, "Counter/v"),
            membership("counters", &receiver),
            membership("counters", &target),
        ])
    );

    let spawn = subject.symbolic("Counter", "spawn");
    assert_eq!(spawn.writes, symbolic([any_membership("counters")]));

    let (a, b, c) = (
        subject.reference("Counter", "a"),
        subject.reference("Counter", "b"),
        subject.reference("Counter", "c"),
    );
    let bump = |receiver| footprint_of(&system, "bump", receiver, &[]);
    let bump_all_a = footprint_of(&system, "bumpAll", &a, &[]);
    let bump_all_b = footprint_of(&system, "bumpAll", &b, &[]);
    assert!(!independent(&bump_all_a, &bump_all_b));

    let copy_a = footprint_of(&system, "copy", &a, &[]);
    for other in [&a, &b, &c] {
        assert!(!independent(&copy_a, &bump(other)));
    }

    let give_ab = footprint_of(&system, "give", &a, &[&b]);
    assert_eq!(
        give_ab.enabling,
        locations([
            field_at(&b, "Counter/v"),
            member_of("counters", &a),
            member_of("counters", &b),
        ])
    );
    assert!(!independent(&give_ab, &bump(&b)));
    assert!(independent(&give_ab, &bump(&c)));

    let spawn_a = footprint_of(&system, "spawn", &a, &[]);
    for other in [&a, &b, &c] {
        assert!(!independent(&spawn_a, &bump(other)));
    }
}

// ---------------------------------------------------------------------------
// TC-575: enforcement
// ---------------------------------------------------------------------------

/// FR-155-AC-3: a step whose clause reads `Field{a, v}`, held to a footprint
/// without it, stops the expansion naming the transition and the location;
/// held to the derived footprint it expands as an unenforced expansion does.
#[trace("TC-575", "FR-155-AC-3")]
#[test]
fn a_read_outside_the_footprint_stops_the_expansion_naming_it() {
    let mut subject = counters_subject();
    let start = counters_start(&mut subject);
    let system = subject.system(start, &COUNTER_KEYS);
    let state = &system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs")[0];
    let a = subject.reference("Counter", "a");
    let bump_a = transition("Counter", "bump", &a, Vec::new());

    let unenforced = system
        .successors(state, &mut route::root(&route::bounds()))
        .expect("the state expands");
    let derived = system
        .successors_within(
            state,
            &|_| BTreeSet::new(),
            &mut route::root(&route::bounds()),
        )
        .expect("the derived footprint admits every read");
    let transitions = |successors: &[(ModelTransition, ModelSimState)]| {
        successors
            .iter()
            .map(|(transition, _)| transition.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(
        transitions(&derived.successors),
        transitions(&unenforced.successors)
    );

    let narrowed = |transition: &ModelTransition| {
        if *transition == bump_a {
            locations([field_at(&a, "Counter/v")])
        } else {
            BTreeSet::new()
        }
    };
    let Err(WithinStop::Violation(violation)) =
        system.successors_within(state, &narrowed, &mut route::root(&route::bounds()))
    else {
        panic!("the narrowed footprint must stop the expansion");
    };
    assert_eq!(violation.transition, bump_a);
    assert_eq!(violation.location, field_at(&a, "Counter/v"));
    assert_eq!(violation.observation, Observation::Pre);
    assert_eq!(violation.cause().code(), "runtime_invariant");
    assert_eq!(violation.cause().cause(), "established-invariant-broken");
}

/// FR-155-AC-3, post clauses: `copy(a)`'s postcondition reads the peer's `v`
/// in the post-state; held to a footprint without the field on any object,
/// the step stops naming that read.
#[trace("TC-575", "FR-155-AC-3")]
#[test]
fn a_post_state_read_outside_the_footprint_stops_the_expansion() {
    let mut subject = counters_subject();
    let start = counters_start(&mut subject);
    let system = subject.system(start, &COUNTER_KEYS);
    let state = &system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs")[0];
    let (a, b) = (
        subject.reference("Counter", "a"),
        subject.reference("Counter", "b"),
    );
    let copy_a = transition("Counter", "copy", &a, Vec::new());
    let narrowed = |transition: &ModelTransition| {
        if *transition == copy_a {
            locations([Location::AnyField {
                field: key("Counter/v"),
            }])
        } else {
            BTreeSet::new()
        }
    };
    let Err(WithinStop::Violation(violation)) =
        system.successors_within(state, &narrowed, &mut route::root(&route::bounds()))
    else {
        panic!("the narrowed footprint must stop the expansion");
    };
    assert_eq!(violation.transition, copy_a);
    assert_eq!(violation.location, field_at(&b, "Counter/v"));
    assert_eq!(violation.observation, Observation::Post);
    assert_eq!(violation.cause().code(), "runtime_invariant");
}

fn frame_objects(objects: &StateObjects) -> Vec<FrameObject<'_, StorageBox<Value>>> {
    objects
        .iter()
        .map(|(key, object)| FrameObject {
            object: key.as_ref(),
            type_identity: object.type_identity.clone(),
            fields: object.fields.clone(),
        })
        .collect()
}

/// FR-155-AC-4: every step the enforced expansion takes from the initial
/// state is admitted by the frame decision with its receiver, and a
/// successor of `bump(a)` that also changes `b.v` is a frame violation.
/// Footprints of one package and transition are equal on every derivation.
#[trace("TC-575", "FR-155-AC-4")]
#[test]
fn enforced_steps_pass_the_frame_decision_and_footprints_are_functions_of_the_package() {
    let mut subject = counters_subject();
    let start = counters_start(&mut subject);
    let system = subject.system(start.clone(), &COUNTER_KEYS);
    let a = subject.reference("Counter", "a");

    let initial = system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs");

    // Every step of every reachable state, with no free key to create under,
    // is admitted by the frame decision and by its footprint.
    let closed = subject.system(start, &[("counters", &["a", "b", "c"])]);
    let state_bytes = |state: &ModelSimState| {
        filament_canonical::to_vec(&closed.key(state), filament_canonical::Limits::new(1 << 20))
            .expect("a state key encodes")
    };
    let mut seen = BTreeSet::new();
    let mut pending = closed
        .try_initial(&mut route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs");
    let mut steps = 0_usize;
    while let Some(state) = pending.pop() {
        if !seen.insert(state_bytes(&state)) {
            continue;
        }
        let expansion = closed
            .successors_within(
                &state,
                &|_| BTreeSet::new(),
                &mut route::root(&route::bounds()),
            )
            .expect("every step is admitted");
        steps += expansion.successors.len();
        pending.extend(expansion.successors.into_iter().map(|(_, state)| state));
    }
    assert_eq!(seen.len(), 27);
    assert!(steps > 0);

    let graph = subject.package.checked();
    let model = subject.model();
    let identity = model
        .type_identity(&key("Counter"))
        .expect("Counter is declared");
    let Ok(OperationLookup::Declared { operation, .. }) = graph.scope().operations().resolve(
        graph.scope().types(),
        identity,
        "bump",
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    ) else {
        panic!("Counter declares bump");
    };
    let before = &initial[0].state().populations[&key("counters")];
    let after = |changed: &[&str]| {
        let mut after = before.clone();
        for object in changed {
            Arc::make_mut(
                Arc::make_mut(&mut after)
                    .get_mut(*object)
                    .expect("an object"),
            )
            .fields
            .insert(
                key("Counter/v"),
                StorageBox::admitted(
                    Value::Integer(filament_exact::Integer::from(1_i64)),
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect("the route admits the field value"),
            );
        }
        after
    };
    let decide = |post: &StateObjects| {
        decide_frame(
            &FrameDecision {
                index: model
                    .population_index(&key("counters"))
                    .expect("the population's index"),
                ancestor_steps: model.ancestor_steps(),
                effect: operation.effect(),
                declared_created: &[],
                declared_deleted: &[],
                receiver: Some("a"),
                arguments: &[],
            },
            &frame_objects(before),
            &frame_objects(post),
            |_, left, right| {
                Ok(
                    match (left.map(|value| &**value), right.map(|value| &**value)) {
                        (Some(Value::Integer(left)), Some(Value::Integer(right))) => left == right,
                        (Some(Value::Reference(left)), Some(Value::Reference(right))) => {
                            left == right
                        }
                        (None, None) => true,
                        _ => false,
                    },
                )
            },
            &mut |_: FrameCharge| Ok::<(), std::convert::Infallible>(()),
        )
        .map(|_| ())
        .map_err(|stop| match stop {
            FrameStop::Refused(refusal) => Box::new(refusal.cause),
            FrameStop::Denied(never) => match never {},
        })
    };
    assert!(decide(&after(&["a"])).is_ok());
    let Err(cause) = decide(&after(&["a", "b"])) else {
        panic!("a change to b.v is outside bump's frame");
    };
    assert_eq!(
        *cause,
        ModelRefusalCause::FrameFieldWriteOutsideGrant {
            object: "b".to_owned(),
            field: key("Counter/v"),
        }
    );

    // Two derivations from independently checked packages agree.
    let mut other = counters_subject();
    let other_start = counters_start(&mut other);
    let other_system = other.system(other_start, &COUNTER_KEYS);
    for operation in ["bump", "bumpAll", "copy", "give", "spawn"] {
        assert_eq!(
            subject.symbolic("Counter", operation),
            other.symbolic("Counter", operation)
        );
    }
    assert_eq!(
        footprint_of(&system, "bump", &a, &[]),
        footprint_of(&other_system, "bump", &other.reference("Counter", "a"), &[])
    );
}

// ---------------------------------------------------------------------------
// TC-589: complete enabling footprints
// ---------------------------------------------------------------------------

const BOOLEAN: &str = "ix://filament/native/Boolean";

/// A gate over cells: a guard written in a postcondition, a navigation
/// through a rewritable reference and a `result` that ranges over the
/// post-state.
fn gates_subject() -> Subject {
    gates_subject_with_spares(object_type_extending(
        "SpareCell",
        &["Cell"],
        vec![],
        vec![],
    ))
}

fn gates_subject_with_spares(spare_type: Json) -> Subject {
    let cell = ident("Cell");
    let gate_frame = |entry: &str| frame(&json!({"modifies_receiver": [ident(entry)]}));
    subject(
        document(
            vec![
                level("Bit", 1),
                object_type(
                    "Cell",
                    vec![field("Cell", "v", &ident("Bit"), "required")],
                    vec![operation(
                        "Cell",
                        "set",
                        &[],
                        None,
                        &frame(&json!({"modifies_receiver": [ident("Cell/v")]})),
                    )],
                ),
                spare_type,
                object_type(
                    "Gate",
                    vec![
                        field("Gate", "armed", BOOLEAN, "required"),
                        field("Gate", "alarm", BOOLEAN, "required"),
                        field("Gate", "cell", &cell, "required"),
                        field("Gate", "alt", &cell, "required"),
                    ],
                    vec![
                        operation("Gate", "disarm", &[], None, &gate_frame("Gate/armed")),
                        operation("Gate", "literal", &[], None, &gate_frame("Gate/alarm")),
                        operation("Gate", "literalFixed", &[], None, &gate_frame("Gate/alarm")),
                        operation("Gate", "boom", &[], None, &gate_frame("Gate/alarm")),
                        operation("Gate", "boomNav", &[], None, &gate_frame("Gate/alarm")),
                        operation("Gate", "point", &[], None, &gate_frame("Gate/cell")),
                        operation("Gate", "pick", &[], Some(&cell), &gate_frame("Gate/alarm")),
                        operation(
                            "Gate",
                            "build",
                            &[],
                            None,
                            &frame(&json!({"creates": [ident("Gate")]})),
                        ),
                    ],
                ),
            ],
            &[
                ("cells", "Cell"),
                ("gates", "Gate"),
                ("spares", "SpareCell"),
            ],
        ),
        &[
            "post Disarmed using v on M::Gate::disarm { not self.armed }",
            "pre LiteralIsCreated using v on M::Gate::literal { self.cell = M::Cell#\"b\" }",
            "pre LiteralIsFixed using v on M::Gate::literalFixed { self.cell = M::Cell#\"a\" }",
            "pre BoomArmed using v on M::Gate::boom { self.armed }",
            "post BoomRaised using v on M::Gate::boom { self.alarm and pre(self.cell.v) = 1 }",
            "pre NavArmed using v on M::Gate::boomNav { self.armed and self.cell.v = 1 }",
            "post NavRaised using v on M::Gate::boomNav { self.alarm }",
            "pre PointMoves using v on M::Gate::point { self.cell != self.alt }",
            "post PointTo using v on M::Gate::point { self.cell = pre(self.alt) }",
            "pre PickArmed using v on M::Gate::pick { self.armed }",
            "post PickRaised using v on M::Gate::pick { self.alarm and result.v = 1 }",
            "pre SetZero using v on M::Cell::set { self.v = 0 }",
            "post SetOne using v on M::Cell::set { self.v = 1 }",
        ],
    )
}

/// FR-1000 literals resolve to fixed or created objects per subject. A
/// created lookup reads every population overlapping its type; a fixed
/// literal is a constant and adds no membership location.
#[trace("TC-589", "FR-155-AC-5", "FSpec-FR-480-AC-5")]
#[test]
fn a_reference_literal_in_a_clause_reads_related_population_membership() {
    let mut subject = gates_subject();
    let cell = Obj {
        population: "cells",
        key: "a",
        object_type: "Cell",
        fields: json!({"v": integer(0)}),
    };
    let start = subject.start(
        "literal-s0",
        &["cells", "gates", "spares"],
        &[
            cell,
            Obj {
                population: "spares",
                key: "c",
                object_type: "SpareCell",
                fields: json!({"v": integer(0)}),
            },
            Obj {
                population: "gates",
                key: "g",
                object_type: "Gate",
                fields: json!({"armed": boolean(true), "alarm": boolean(false),
                    "cell": reference("cells", "a"), "alt": reference("cells", "a")}),
            },
        ],
    );
    let system = subject.system(
        start,
        &[
            ("cells", &["a", "b"]),
            ("gates", &["g"]),
            ("spares", &["b", "c"]),
        ],
    );
    let receiver = subject.reference("Gate", "g");
    let created = footprint_on(&system, "Gate", "literal", &receiver);
    assert!(created.reads.contains(&any_membership_location("cells")));
    assert!(created.reads.contains(&any_membership_location("spares")));
    assert!(created.enabling.contains(&any_membership_location("cells")));
    assert!(created
        .enabling
        .contains(&any_membership_location("spares")));
    let fixed = footprint_on(&system, "Gate", "literalFixed", &receiver);
    assert!(!fixed.reads.contains(&any_membership_location("cells")));
    assert!(!fixed.reads.contains(&any_membership_location("spares")));
    assert!(!fixed.enabling.contains(&any_membership_location("cells")));
    assert!(!fixed.enabling.contains(&any_membership_location("spares")));

    let over = (
        "g".to_owned(),
        ValueType::Reference(receiver.object_type().clone()),
    );
    let graph = subject.package.checked();
    let clause = |name: &str| {
        graph
            .state_clauses()
            .iter()
            .find(|clause| clause.name() == name)
            .expect("the checked literal clause exists")
    };
    let created_reads = system
        .atom_reads(
            &over,
            clause("LiteralIsCreated").body().root(),
            &route::root(&route::bounds()),
        )
        .expect("created literal has an atom footprint");
    assert!(created_reads.contains(&any_membership("cells")));
    assert!(created_reads.contains(&any_membership("spares")));
    let fixed_reads = system
        .atom_reads(
            &over,
            clause("LiteralIsFixed").body().root(),
            &route::root(&route::bounds()),
        )
        .expect("fixed literal has an atom footprint");
    assert!(!fixed_reads.contains(&any_membership("cells")));
    assert!(!fixed_reads.contains(&any_membership("spares")));
}

/// A temporal atom's exact reads include a model field reached transitively
/// through two pure helper calls (FSpec FR-383).
#[trace("FR-156-AC-6", "FSpec-FR-383-AC-16")]
#[test]
fn atom_reads_expand_nested_pure_calls_to_the_symbolic_over_object() {
    let subject = subject(
        document(
            vec![
                level("Value", 3),
                object_type(
                    "Counter",
                    vec![field("Counter", "value", &ident("Value"), "required")],
                    vec![],
                ),
            ],
            &[("counters", "Counter")],
        ),
        &[
            "function at_most using v(c: M::Counter): Boolean pure { c.value <= 2 }",
            "function same_truth using v(c: M::Counter): Boolean pure { at_most(c) }",
            "temporal Reads using t0 over (c: M::Counter) clock \"model-steps\" on origin { always holds(same_truth(c)) }",
        ],
    );
    let graph = subject.package.checked();
    let temporal = graph
        .temporal_clauses()
        .first()
        .expect("the temporal clause checks");
    let atom = temporal
        .clause()
        .formula()
        .nodes()
        .iter()
        .enumerate()
        .find_map(|(index, node)| matches!(node, FormulaNode::Holds).then_some(index))
        .expect("the formula contains its holds atom");
    let (condition, _) = temporal
        .conditions()
        .get(&atom)
        .expect("the holds atom has a checked condition");
    let condition = condition.root();
    let reads = derive_atom_reads(
        &subject.package,
        &subject.model(),
        temporal.clause().over(),
        condition,
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("nested local calls have a derivable atom footprint");
    assert_eq!(
        reads,
        symbolic([field_of(&FootprintObject::Receiver, "Counter/value")])
    );
}

fn gates_start(subject: &mut Subject) -> DocumentRef {
    let cell = |key, v| Obj {
        population: "cells",
        key,
        object_type: "Cell",
        fields: json!({"v": integer(v)}),
    };
    subject.start(
        "s0",
        &["cells", "gates", "spares"],
        &[
            cell("a", 0),
            cell("b", 1),
            Obj {
                population: "spares",
                key: "c",
                object_type: "SpareCell",
                fields: json!({"v": integer(0)}),
            },
            Obj {
                population: "gates",
                key: "g",
                object_type: "Gate",
                fields: json!({"armed": boolean(true), "alarm": boolean(false),
                    "cell": reference("cells", "a"), "alt": reference("cells", "b")}),
            },
        ],
    )
}

/// The footprint of `object_type`'s `operation` on `receiver` at the initial
/// state of `system`.
fn footprint_on(
    system: &ModelSystem<'_>,
    object_type: &str,
    operation: &str,
    receiver: &ObjectReference,
) -> Footprint {
    system
        .footprint(
            &transition(object_type, operation, receiver, Vec::new()),
            &route::root(&route::bounds()),
        )
        .expect("a footprint instantiates")
}

/// FR-155-AC-5, guard-in-postcondition and navigation subjects: `boom`
/// enables on the cell field its postcondition reads in the pre-state, and a
/// navigated read includes the intermediate reference.
#[trace("TC-589", "FR-155-AC-5")]
#[test]
fn a_guard_in_a_postcondition_and_a_navigated_reference_are_in_the_enabling_footprint() {
    let mut subject = gates_subject();
    let start = gates_start(&mut subject);
    let system = subject.system(
        start,
        &[
            ("cells", &["a", "b"]),
            ("gates", &["g"]),
            ("spares", &["c"]),
        ],
    );
    let receiver = FootprintObject::Receiver;

    let boom = subject.symbolic("Gate", "boom");
    assert_eq!(
        boom.enabling,
        symbolic([
            field_of(&receiver, "Gate/armed"),
            field_of(&receiver, "Gate/cell"),
            any_field("Cell/v"),
            membership("gates", &receiver),
        ])
    );
    let navigated = subject.symbolic("Gate", "boomNav");
    assert!(navigated.reads.contains(&field_of(&receiver, "Gate/cell")));

    let (a, g) = (
        subject.reference("Cell", "a"),
        subject.reference("Gate", "g"),
    );
    let set_a = footprint_on(&system, "Cell", "set", &a);
    let boom_g = footprint_on(&system, "Gate", "boom", &g);
    assert!(!independent(&set_a, &boom_g));
    assert!(set_a
        .writes
        .iter()
        .any(|written| boom_g.enabling.iter().any(|read| written.meets(read))));

    let point_g = footprint_on(&system, "Gate", "point", &g);
    let boom_nav_g = footprint_on(&system, "Gate", "boomNav", &g);
    assert!(boom_nav_g.reads.contains(&field_at(&g, "Gate/cell")));
    assert!(point_g.writes.contains(&field_at(&g, "Gate/cell")));
    assert!(!independent(&point_g, &boom_nav_g));
}

/// A postcondition reading through `result` reads the field on any object and
/// the membership of the result's population. This is the footprint half of
/// FR-155-AC-6; its reduced run is `fsl-analyze`'s `partial_order` test, so
/// this test claims no criterion.
#[trace("TC-589")]
#[test]
fn a_postcondition_reading_through_result_reads_the_result_populations() {
    let mut subject = gates_subject_with_spares(object_type(
        "SpareCell",
        vec![field("SpareCell", "v", &ident("Bit"), "required")],
        vec![],
    ));
    let start = gates_start(&mut subject);
    let system = subject.system(
        start,
        &[
            ("cells", &["a", "b"]),
            ("gates", &["g"]),
            ("spares", &["c"]),
        ],
    );
    let receiver = FootprintObject::Receiver;

    let pick = subject.symbolic("Gate", "pick");
    assert_eq!(
        pick.enabling,
        symbolic([
            field_of(&receiver, "Gate/armed"),
            any_field("Cell/v"),
            any_membership("cells"),
            membership("gates", &receiver),
        ])
    );
    let (a, g) = (
        subject.reference("Cell", "a"),
        subject.reference("Gate", "g"),
    );
    let set_a = footprint_on(&system, "Cell", "set", &a);
    let pick_g = footprint_on(&system, "Gate", "pick", &g);
    assert!(!independent(&set_a, &pick_g));
}

/// Jobs that may be cancelled, in a population `jobs`: deleting the receiver,
/// deleting any job, and unlinking the reference that blocks a deletion.
fn jobs_subject() -> Subject {
    let job = ident("Job");
    let own = |entries: &[&str]| -> Json {
        json!(entries.iter().map(|entry| ident(entry)).collect::<Vec<_>>())
    };
    subject(
        document(
            vec![object_type(
                "Job",
                vec![
                    field("Job", "armed", BOOLEAN, "required"),
                    field("Job", "cancellable", BOOLEAN, "required"),
                    field("Job", "bad", BOOLEAN, "required"),
                    field("Job", "peer", &job, "optional"),
                    field("Job", "target", &job, "optional"),
                ],
                vec![
                    operation(
                        "Job",
                        "boom",
                        &[],
                        None,
                        &frame(&json!({"modifies": own(&["Job/bad"])})),
                    ),
                    operation(
                        "Job",
                        "cancelSelf",
                        &[],
                        None,
                        &frame(&json!({"deletes_receiver": true})),
                    ),
                    operation(
                        "Job",
                        "cancelAny",
                        &[],
                        None,
                        &frame(&json!({"deletes": own(&["Job"]),
                            "modifies_receiver": own(&["Job/target"])})),
                    ),
                    operation(
                        "Job",
                        "unlink",
                        &[],
                        None,
                        &frame(&json!({"modifies_receiver": own(&["Job/peer"])})),
                    ),
                ],
            )],
            &[("jobs", "Job")],
        ),
        &[
            "pre BoomArmed using v on M::Job::boom { self.armed }",
            "post BoomBad using v on M::Job::boom { present(self.peer) and value(self.peer).bad }",
            "pre SelfCancellable using v on M::Job::cancelSelf { self.cancellable }",
            "pre AnyCancellable using v on M::Job::cancelAny { self.cancellable and present(self.target) }",
            "pre HasPeer using v on M::Job::unlink { present(self.peer) }",
            "post NoPeer using v on M::Job::unlink { not present(self.peer) }",
        ],
    )
}

/// FR-155-AC-5, the deletion subjects: deleting the receiver writes its
/// membership, a type-wide delete writes any membership, and a delete reads
/// every reference field that could name the deleted object.
#[trace("TC-589", "FR-155-AC-5")]
#[test]
fn deletions_write_membership_and_read_the_references_that_block_them() {
    let mut subject = jobs_subject();
    let objects = |key, peer: Json| Obj {
        population: "jobs",
        key,
        object_type: "Job",
        fields: json!({"armed": boolean(true), "cancellable": boolean(true),
            "bad": boolean(false), "peer": peer, "target": absent()}),
    };
    let start = subject.start(
        "s0",
        &["jobs"],
        &[
            objects("j", present(&reference("jobs", "k"))),
            objects("k", absent()),
            objects("m", absent()),
        ],
    );
    let system = subject.system(start, &[("jobs", &["j", "k", "m"])]);
    let receiver = FootprintObject::Receiver;

    let cancel_self = subject.symbolic("Job", "cancelSelf");
    assert_eq!(
        cancel_self.writes,
        symbolic([membership("jobs", &receiver)])
    );
    assert!(cancel_self.reads.contains(&any_field("Job/peer")));
    assert!(cancel_self.reads.contains(&any_field("Job/target")));
    let cancel_any = subject.symbolic("Job", "cancelAny");
    assert!(cancel_any.writes.contains(&any_membership("jobs")));

    let (j, k, m) = (
        subject.reference("Job", "j"),
        subject.reference("Job", "k"),
        subject.reference("Job", "m"),
    );
    let boom_j = footprint_on(&system, "Job", "boom", &j);
    assert!(boom_j.reads.contains(&member_of("jobs", &j)));
    assert!(!independent(
        &footprint_on(&system, "Job", "cancelSelf", &j),
        &boom_j
    ));
    assert!(!independent(
        &footprint_on(&system, "Job", "cancelAny", &m),
        &boom_j
    ));

    let cancel_k = footprint_on(&system, "Job", "cancelSelf", &k);
    let unlink_j = footprint_on(&system, "Job", "unlink", &j);
    assert!(cancel_k.reads.contains(&Location::AnyField {
        field: key("Job/peer")
    }));
    assert!(unlink_j.writes.contains(&field_at(&j, "Job/peer")));
    assert!(!independent(&cancel_k, &unlink_j));
}

/// FR-383 item 6: a creation reads the membership of its own population and of
/// the population each of its reference fields names, and a write to a
/// reference-valued field reads the membership of the population it names.
#[trace("TC-589")]
#[test]
fn creations_and_reference_writes_read_the_membership_of_their_targets() {
    let subject = gates_subject();
    let build = subject.symbolic("Gate", "build");
    assert!(build.reads.contains(&any_membership("gates")));
    assert!(build.reads.contains(&any_membership("cells")));
    let point = subject.symbolic("Gate", "point");
    assert!(point.reads.contains(&any_membership("cells")));
    let disarm = subject.symbolic("Gate", "disarm");
    assert!(!disarm.reads.contains(&any_membership("cells")));
}

/// FR-383-AC-12 through FR-155-AC-5's deletion rule: a deletion framed on a
/// supertype, applied to a receiver of a subtype, reads the references that
/// could name the subtype and writes the subtype population's membership.
#[trace("TC-589")]
#[test]
fn a_supertype_deletion_applied_to_a_subtype_uses_the_receivers_type() {
    let sub = ident("Sub");
    let mut subject = subject(
        document(
            vec![
                object_type(
                    "Base",
                    vec![],
                    vec![operation(
                        "Base",
                        "cancel",
                        &[],
                        None,
                        &frame(&json!({"deletes_receiver": true})),
                    )],
                ),
                object_type_extending("Sub", &["Base"], vec![], vec![]),
                object_type(
                    "Holder",
                    vec![field("Holder", "r", &sub, "optional")],
                    vec![operation(
                        "Holder",
                        "unlink",
                        &[],
                        None,
                        &frame(&json!({"modifies_receiver": [ident("Holder/r")]})),
                    )],
                ),
            ],
            &[("bases", "Base"), ("subs", "Sub"), ("holders", "Holder")],
        ),
        &[],
    );
    let receiver = FootprintObject::Receiver;
    let cancel = subject.symbolic("Sub", "cancel");
    assert!(cancel.writes.contains(&membership("subs", &receiver)));
    assert!(cancel.reads.contains(&any_field("Holder/r")));

    let objects = [
        Obj {
            population: "bases",
            key: "s",
            object_type: "Sub",
            fields: json!({}),
        },
        Obj {
            population: "holders",
            key: "h",
            object_type: "Holder",
            fields: json!({"r": present(&reference("bases", "s"))}),
        },
    ];
    let start = subject.start("s0", &["bases", "subs", "holders"], &objects);
    let system = subject.system(
        start,
        &[("bases", &["s"]), ("subs", &[]), ("holders", &["h"])],
    );
    let (s, h) = (
        subject.reference("Sub", "s"),
        subject.reference("Holder", "h"),
    );
    let cancel_s = footprint_on(&system, "Base", "cancel", &s);
    let unlink_h = footprint_on(&system, "Holder", "unlink", &h);
    assert!(cancel_s.reads.contains(&Location::AnyField {
        field: key("Holder/r")
    }));
    assert!(!independent(&cancel_s, &unlink_h));
}

/// A transition over an object that does not exist yet has a footprint:
/// `bump(d)` before `spawn` creates `d`, and `spawn` is dependent with it.
#[trace("TC-574")]
#[test]
fn a_transition_over_an_object_not_yet_created_has_a_footprint() {
    let mut subject = counters_subject();
    let start = counters_start(&mut subject);
    let system = subject.system(start, &COUNTER_KEYS);
    let d = subject.reference("Counter", "d");
    let bump_d = footprint_of(&system, "bump", &d, &[]);
    assert_eq!(bump_d.writes, locations([field_at(&d, "Counter/v")]));
    let spawn = footprint_of(&system, "spawn", &subject.reference("Counter", "a"), &[]);
    assert!(!independent(&spawn, &bump_d));
    let a = subject.reference("Counter", "a");
    assert!(independent(
        &bump_d,
        &footprint_of(&system, "bump", &a, &[])
    ));
}

/// FR-162-AC-5: `TransitionSystem::footprint` is called with no state. For
/// `bump(d)`, whose `d` no state holds, and `bump(a)`, whose precondition is
/// false at some state, it returns `Some` with the footprints FR-155 derives.
#[trace("TC-1075", "FR-162-AC-5")]
#[test]
fn the_footprint_hook_takes_no_state_and_covers_absent_objects() {
    let mut subject = counters_subject();
    let start = counters_start(&mut subject);
    let system = subject.system(start, &COUNTER_KEYS);
    let (a, d) = (
        subject.reference("Counter", "a"),
        subject.reference("Counter", "d"),
    );
    let bump = |receiver: &ObjectReference| transition("Counter", "bump", receiver, Vec::new());
    for receiver in [&a, &d] {
        let transition = bump(receiver);
        assert_eq!(
            TransitionSystem::footprint(&system, &transition, &route::root(&route::bounds())),
            Some(Ok(system
                .footprint(&transition, &route::root(&route::bounds()))
                .expect("a footprint"))),
        );
    }
    let Some(Ok(bump_d)) =
        TransitionSystem::footprint(&system, &bump(&d), &route::root(&route::bounds()))
    else {
        panic!("bump(d) has a footprint");
    };
    assert_eq!(
        bump_d.reads,
        locations([field_at(&d, "Counter/v"), member_of("counters", &d)])
    );
    assert_eq!(bump_d.writes, locations([field_at(&d, "Counter/v")]));
}

/// A transition whose arguments do not match the operation's parameters
/// names no footprint.
#[test]
fn a_miscounted_transition_has_no_footprint() {
    let mut subject = counters_subject();
    let start = counters_start(&mut subject);
    let system = subject.system(start, &COUNTER_KEYS);
    let a = subject.reference("Counter", "a");
    let operation = transition("Counter", "bump", &a, Vec::new());

    let j = subject.reference("Counter", "j");
    let canonical = reference_text(&j);
    let with_receiver = |receiver: String, arguments: Vec<String>| {
        ModelTransition::new(
            operation.operation().to_owned(),
            Some(receiver),
            arguments,
            filament_canonical::Limits::new(1 << 20),
        )
        .expect("a transition")
    };
    assert!(system
        .footprint(
            &with_receiver(canonical, Vec::new()),
            &route::root(&route::bounds())
        )
        .is_ok());
    assert_eq!(
        system.footprint(
            &with_receiver(reference_text(&a), vec![reference_text(&a)]),
            &route::root(&route::bounds())
        ),
        Err(fsl_eval::simulation::model::FootprintError::UnknownTransition)
    );
    assert!(system
        .footprint(&operation, &route::root(&route::bounds()))
        .is_ok());
}

/// A receiver whose type has two direct supertypes: `C` extends `A` and `B`,
/// `A` declares `cancel` framed `deletes self`, and populations hold `A`s and
/// `B`s. A deletion of a `C` writes its membership in both populations and
/// reads the fields that name a type `C` conforms to, and no others.
#[trace("TC-589")]
#[test]
fn a_deletion_of_a_receiver_with_two_supertypes_follows_the_identitys_type() {
    let subject = subject(
        document(
            vec![
                object_type(
                    "A",
                    vec![],
                    vec![operation(
                        "A",
                        "cancel",
                        &[],
                        None,
                        &frame(&json!({"deletes_receiver": true})),
                    )],
                ),
                object_type("B", vec![], vec![]),
                object_type("D", vec![], vec![]),
                object_type_extending("C", &["A", "B"], vec![], vec![]),
                object_type(
                    "Holder",
                    vec![
                        field("Holder", "viaA", &ident("A"), "optional"),
                        field("Holder", "viaB", &ident("B"), "optional"),
                        field("Holder", "viaD", &ident("D"), "optional"),
                    ],
                    vec![],
                ),
            ],
            &[("as", "A"), ("bs", "B"), ("holders", "Holder")],
        ),
        &[],
    );
    let receiver = FootprintObject::Receiver;
    let cancel = subject.symbolic("C", "cancel");
    assert_eq!(
        cancel.writes,
        symbolic([membership("as", &receiver), membership("bs", &receiver)])
    );
    assert_eq!(
        cancel.reads,
        symbolic([
            membership("as", &receiver),
            membership("bs", &receiver),
            any_field("Holder/viaA"),
            any_field("Holder/viaB"),
        ])
    );
}

/// A deletion of an argument, and a type-wide deletion, follow FSpec FR-383
/// exactly: `deletes p` is about the type of the object bound to `p`, and
/// `deletes T` about `T` itself.
#[trace("TC-589")]
#[test]
fn argument_and_type_wide_deletions_follow_the_types_fr_383_names() {
    let subject = subject(
        document(
            vec![
                object_type(
                    "Base",
                    vec![],
                    vec![
                        operation(
                            "Base",
                            "kill",
                            &[("victim", &ident("Base"))],
                            None,
                            &frame(&json!({"deletes_parameters": ["victim"]})),
                        ),
                        operation(
                            "Base",
                            "purge",
                            &[],
                            None,
                            &frame(&json!({"deletes": [ident("Base")]})),
                        ),
                    ],
                ),
                object_type_extending("Sub", &["Base"], vec![], vec![]),
                object_type(
                    "Holder",
                    vec![
                        field("Holder", "r", &ident("Sub"), "optional"),
                        field("Holder", "rb", &ident("Base"), "optional"),
                    ],
                    vec![],
                ),
            ],
            &[("bases", "Base"), ("subs", "Sub"), ("holders", "Holder")],
        ),
        &[],
    );
    let victim = FootprintObject::Param("victim".to_owned());
    let receiver = FootprintObject::Receiver;

    // Bound to a `Sub`, `victim` leaves both populations and is named by
    // both reference fields.
    let kill_sub = subject.symbolic_for("Base", "kill", &[("victim", "Sub")]);
    assert_eq!(
        kill_sub.writes,
        symbolic([membership("bases", &victim), membership("subs", &victim)])
    );
    assert!(kill_sub.reads.contains(&any_field("Holder/r")));
    assert!(kill_sub.reads.contains(&any_field("Holder/rb")));
    assert!(kill_sub.reads.contains(&membership("subs", &victim)));

    // Bound to a `Base`, `victim` is in `bases` alone and no `Sub` field
    // names it.
    let kill_base = subject.symbolic_for("Base", "kill", &[("victim", "Base")]);
    assert_eq!(kill_base.writes, symbolic([membership("bases", &victim)]));
    assert!(!kill_base.reads.contains(&any_field("Holder/r")));
    assert!(kill_base.reads.contains(&any_field("Holder/rb")));
    assert!(!kill_base.reads.contains(&membership("subs", &victim)));

    // `deletes Base` writes the membership of every population of a type
    // conforming to `Base`, and reads the fields naming a type `Base`
    // conforms to.
    let purge = subject.symbolic("Base", "purge");
    assert_eq!(
        purge.writes,
        symbolic([any_membership("bases"), any_membership("subs")])
    );
    assert!(purge.reads.contains(&any_field("Holder/rb")));
    assert!(!purge.reads.contains(&any_field("Holder/r")));
    assert!(purge.reads.contains(&membership("bases", &receiver)));
}

/// FR-155-AC-7, the type-dependent half: footprints follow the `object_type`
/// of the identity's reference triples, not the declared types of the
/// operation or its parameters.
#[trace("TC-1075", "FR-155-AC-7")]
#[test]
fn footprints_follow_the_object_types_of_the_identitys_triples() {
    let none = || json!({"modifies": []});
    let mut subject = subject(
        document(
            vec![
                object_type(
                    "Base",
                    vec![],
                    vec![operation(
                        "Base",
                        "cancel",
                        &[],
                        None,
                        &frame(&json!({"deletes_receiver": true})),
                    )],
                ),
                object_type_extending("Sub", &["Base"], vec![], vec![]),
                object_type(
                    "A",
                    vec![],
                    vec![operation(
                        "A",
                        "cancel",
                        &[],
                        None,
                        &frame(&json!({"deletes_receiver": true})),
                    )],
                ),
                object_type("B", vec![], vec![]),
                object_type_extending("C", &["A", "B"], vec![], vec![]),
                object_type(
                    "K",
                    vec![],
                    vec![
                        operation(
                            "K",
                            "drop",
                            &[("p", &ident("A"))],
                            None,
                            &frame(&json!({"deletes_parameters": ["p"]})),
                        ),
                        operation("K", "touch", &[("p", &ident("A"))], None, &frame(&none())),
                    ],
                ),
                object_type(
                    "Holder",
                    vec![
                        field("Holder", "q", &ident("Base"), "optional"),
                        field("Holder", "r", &ident("Sub"), "optional"),
                        field("Holder", "h", &ident("B"), "optional"),
                    ],
                    vec![],
                ),
            ],
            &[
                ("bases", "Base"),
                ("subs", "Sub"),
                ("as", "A"),
                ("bs", "B"),
                ("ks", "K"),
                ("holders", "Holder"),
            ],
        ),
        &[],
    );
    let populations = ["bases", "subs", "as", "bs", "ks", "holders"];
    let start = subject.start("s0", &populations, &[]);
    let universes: Vec<(&str, &[&str])> = populations.iter().map(|name| (*name, &[][..])).collect();
    let system = subject.system(start, &universes);

    let of = |type_name: &str, object: &str| subject.reference(type_name, object);
    let footprint = |owner: &str,
                     operation: &str,
                     receiver: &ObjectReference,
                     arguments: &[&ObjectReference]| {
        let arguments = arguments
            .iter()
            .map(|argument| reference_text(argument))
            .collect();
        system
            .footprint(
                &transition(owner, operation, receiver, arguments),
                &route::root(&route::bounds()),
            )
            .expect("a footprint")
    };
    let (sub_s, base_s, c, k, x) = (
        of("Sub", "s"),
        of("Base", "s"),
        of("C", "c"),
        of("K", "k"),
        of("A", "x"),
    );
    let q = Location::AnyField {
        field: key("Holder/q"),
    };
    let r = Location::AnyField {
        field: key("Holder/r"),
    };
    let h = Location::AnyField {
        field: key("Holder/h"),
    };

    let cancel_sub = footprint("Base", "cancel", &sub_s, &[]);
    let writes = locations([member_of("bases", &sub_s), member_of("subs", &sub_s)]);
    assert_eq!(cancel_sub.writes, writes);
    assert_eq!(
        cancel_sub.reads,
        writes.iter().cloned().chain([q.clone(), r]).collect()
    );

    let cancel_base = footprint("Base", "cancel", &base_s, &[]);
    assert_eq!(cancel_base.writes, locations([member_of("bases", &base_s)]));
    assert_eq!(
        cancel_base.reads,
        locations([member_of("bases", &base_s), q])
    );

    let cancel_c = footprint("A", "cancel", &c, &[]);
    let writes = locations([member_of("as", &c), member_of("bs", &c)]);
    assert_eq!(cancel_c.writes, writes);
    assert_eq!(
        cancel_c.reads,
        writes.iter().cloned().chain([h.clone()]).collect()
    );

    let drop = footprint("K", "drop", &k, &[&c]);
    assert_eq!(drop.writes, writes);
    assert_eq!(
        drop.reads,
        writes
            .iter()
            .cloned()
            .chain([member_of("ks", &k), h])
            .collect()
    );

    let touch_c = footprint("K", "touch", &k, &[&c]);
    assert!(touch_c.writes.is_empty());
    assert_eq!(
        touch_c.reads,
        locations([
            member_of("ks", &k),
            member_of("as", &c),
            member_of("bs", &c)
        ])
    );
    let touch_x = footprint("K", "touch", &k, &[&x]);
    assert_eq!(
        touch_x.reads,
        locations([member_of("ks", &k), member_of("as", &x)])
    );
}
