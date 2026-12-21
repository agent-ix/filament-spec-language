// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-125 Instancing over a model of several populations and a type
//! hierarchy: the `test/things` domain package declares `Thing`, its
//! subtypes `Lamp` and `Switch`, and the unrelated `Other`; each test
//! declares the populations it needs. An instance of `over (x: T)` is one
//! key of a population that admits `T`, derived from the subject's
//! universes, in the canonical order.
//!
//! FR-125-AC-11 and AC-12 read the bound parameter through the production
//! letters of the checked clause (`ModelSystem::clause_letters`).
//!
//! FR-125-AC-9 is covered only for the written binding: its reads and the
//! key-alone instance identity are not asserted here.

use filament_checked::model::temporal::FormulaNode;
use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeMap;

use crate::route::TestRoot;
use filament_checked::model::temporal::FormulaNodeId;
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::catalog::{UndefinedReason, UndefinedRecord};
use filament_semantic_value::checking::CheckingLimits;
use fsl_analyze::model_check::{
    check_model, check_single_existential, check_state_graph, ModelCheckRefusal, ModelCheckRequest,
    SingleExistentialRequest, StateGraphItem, StateGraphRequest,
};
use fsl_eval::context::EvalContext;
use fsl_eval::hyper::{CheckedHyperLetters, HyperLetters, ParameterBinding};
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters, ModelSubject};
use fsl_eval::simulation::model::{
    ClauseOutcome, ExpansionLimits, LettersRefusal, ModelSimState, ModelSimulationRequest,
    ModelSystem, PopulationUniverse,
};
use fsl_eval::simulation::{NotSimulated, RequiresBound};
use fsl_eval::temporal::{AtomReading, UndefinedCause};
use fsl_foundation::bound::DomainKind;
use fsl_foundation::diagnostic::Code;
use fsl_package::CheckedPackage;
use fsl_replay::{check_closure, ClosureCertificate, ClosureRefusal};
use fsl_replay::{settle_existential, ProductClosureRequest, ResultLabel, StateGraphMethod};
use fsl_replay::{CounterexampleKind, ModelCheckItem, ModelCheckLimits};
use fsl_replay::{ModelCheckOutcome, UndecidedCause};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::FixtureCheckedCopy};

use fsl_semantics::family::ClaimExtent;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::meaning;
use fsl_semantics::model::observation::{AdmissionFailure, ObservationLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

use crate::analyze_cli_support::{analyze, label, request_over, Workspace};
use crate::counter::{declarations_in, declarations_with_model_profile, unit_text_in};
use crate::shared_world::ModelDocuments;

#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/model_instances_fixtures.rs"]
mod model_instances_fixtures;
pub(crate) use model_instances_fixtures::{hex_key, ident, key, typed_key, with_identity, PACKAGE};

mod recording_root;

fn origin(identity: &str) -> Json {
    json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
        "inputIdentities": [identity]}})
}

fn object_type(name: &str, supertypes: &[&str]) -> Json {
    let identity = ident(name);
    let fields: Vec<Json> = if name == "Animal" {
        let age = ident("Animal/age");
        let weight = ident("Animal/weight");
        vec![
            json!({
                "identity": age, "name": "age", "typeRef": ident("Level"),
                "presence": "required", "nullable": false, "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": origin(&age),
            }),
            json!({
                "identity": weight, "name": "weight", "typeRef": "ix://filament/native/Float64",
                "presence": "required", "nullable": false, "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": origin(&weight),
            }),
        ]
    } else {
        Vec::new()
    };
    json!({
        "identity": identity, "displayName": identity,
        "kind": {"module": PACKAGE, "name": "object_type"}, "roles": [],
        "origin": origin(&identity), "constraints": [], "extensions": [],
        "unknownPolicy": "reject",
        "supertypes": supertypes.iter().map(|name| ident(name)).collect::<Vec<_>>(),
        "fields": fields, "operations": [], "relationships": [],
    })
}

/// `Int[0, upper]`, the type of `Animal`'s `age`.
fn level(upper: u64) -> Json {
    let identity = ident("Level");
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

/// The domain package with `populations`, each `(name, member types)`.
pub(crate) fn document(populations: &[(&str, &[&str])]) -> Vec<u8> {
    let constructs: Vec<Json> = [
        ("object_type", meaning::OBJECT_TYPE),
        ("population", meaning::POPULATION),
        ("value_type", meaning::VALUE_TYPE),
    ]
    .into_iter()
    .map(|(name, meaning)| {
        json!({"kind": {"module": PACKAGE, "name": name}, "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record", "members": {},
                "meaning": meaning}})
    })
    .collect();
    let populations: Vec<Json> = populations
        .iter()
        .map(|(name, members)| {
            let identity = ident(name);
            json!({
                "identity": identity, "displayName": identity,
                "kind": {"module": PACKAGE, "name": "population"},
                "members": members.iter().map(|name| ident(name)).collect::<Vec<_>>(),
                "extent": "closed", "origin": origin(&identity),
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
        "constructs": constructs,
        "types": [
            object_type("Thing", &[]),
            object_type("Lamp", &["Thing"]),
            object_type("Switch", &["Thing"]),
            object_type("Other", &[]),
            object_type("Animal", &[]),
            object_type("Dog", &["Animal"]),
            object_type("Cat", &["Animal"]),
            level(9),
        ],
        "populations": populations,
    })
    .to_string()
    .into_bytes()
}

/// One population of a snapshot: its name and its objects, each `(key,
/// type)`.
pub(crate) type Held<'a> = (&'a str, &'a [(&'a str, &'a str)]);

/// This file holds nothing next to the shared world; the type names its
/// methods.
pub(crate) struct InstanceExtra;

/// The model, its checked package, and one initial snapshot.
pub(crate) type World = crate::shared_world::World<InstanceExtra>;

pub(crate) fn world(populations: &[(&str, &[&str])], held: &[Held<'_>]) -> World {
    let document = document(populations);
    let graph = declarations_in(PACKAGE, &document, "")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    let package = CheckedPackage::link(graph);
    let populations: Vec<Json> = held
        .iter()
        .map(|(population, objects)| {
            let objects: Vec<Json> = objects
                .iter()
                .map(|(key, type_name)| {
                    let fields = if matches!(*type_name, "Animal" | "Dog" | "Cat") {
                        json!({
                            "age": {"integer": "5"},
                            "weight": {"kind": "float64", "bits": "3ff0000000000000"}
                        })
                    } else {
                        json!({})
                    };
                    json!({"key": key, "type": ident(type_name), "fields": fields})
                })
                .collect();
            json!({"population": ident(population), "complete": true, "objects": objects})
        })
        .collect();
    let mut documents = ModelDocuments::new(document);
    let initial = vec![documents.write("s0", PACKAGE, populations)];
    World {
        package: std::sync::Arc::new(package),
        documents,
        initial,
        extra: InstanceExtra,
    }
}

/// The universes, each `(population, keys)`.
pub(crate) fn universes(universes: &[(&str, &[&str])]) -> Vec<PopulationUniverse> {
    universes
        .iter()
        .map(|(population, keys)| PopulationUniverse {
            population: key(population),
            keys: keys.iter().map(|key| (*key).to_owned()).collect(),
        })
        .collect()
}

impl World {
    pub(crate) fn subject<'w>(
        &'w self,
        package: &'w CheckedPackage,
        universes: Vec<PopulationUniverse>,
    ) -> ModelSubject<'w> {
        ModelSubject {
            simulation: ModelSimulationRequest {
                input: fsl_eval::simulation::model::ModelCheckInput::source(package),
                packages: &self.documents.packages,
                snapshots: &self.documents.snapshots,
                initial: self.initial.clone(),
                universes,
                limits: fsl_eval::simulation::model::SubjectRunLimits {
                    normalization: ModelNormalizationLimits::default(),
                    observation: ObservationLimits::default(),
                    expansion: ExpansionLimits {
                        max_candidates: 1_000_000,
                    },
                    emit: fsl_package::EmitLimits::fixture(),
                },
            },
            proof_bounds: Vec::new(),
        }
    }

    /// The package declaring the TP-1 clause `C`, `always holds(true)` over
    /// `x: M::<over>`.
    fn clause(&self, over: &str) -> CheckedPackage {
        let body = format!(
            "temporal C using t0 over (x: M::{over}) clock \"model-steps\" on origin {{ always holds(true) }}\n"
        );
        let graph = declarations_in(PACKAGE, &self.documents.document, &body)
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}"));
        let [_] = graph.checked().temporal_clauses() else {
            panic!("one declared clause");
        };
        CheckedPackage::link(graph)
    }

    /// The instances `ModelSystem` derives for `over` under `universes`.
    fn instances(
        &self,
        over: &str,
        universes: Vec<PopulationUniverse>,
    ) -> Result<Vec<ModelInstance>, NotSimulated> {
        let package = self.clause(over);
        let clause = package.checked().temporal_clauses()[0].clause();
        ModelSystem::new(
            self.subject(&self.package, universes).simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the subject admits")
        .instances(&clause.over().1, fixture_bounds(), fixture_storage())
    }

    /// EN-1's run of `over`'s clause under `universes`, its atom read as
    /// `holds`.
    fn run(
        &self,
        over: &str,
        universes: Vec<PopulationUniverse>,
        holds: bool,
    ) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
        self.run_within(over, universes, holds, ModelCheckLimits::default())
    }

    /// [`Self::run`] under `limits`.
    fn run_within(
        &self,
        over: &str,
        universes: Vec<PopulationUniverse>,
        holds: bool,
        limits: ModelCheckLimits,
    ) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
        let package = self.clause(over);
        let clause = package.checked().temporal_clauses()[0].clause();
        let letters = Constant(holds);
        check_model(
            ModelCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &[],
                subject: self.subject(&package, universes),
                item: ModelCheckItem::Clause {
                    clause,
                    letters: &letters,
                },
                max_depth: None,
                limits,
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Default::default(),
            },
            &mut TestRoot::new().exec(),
        )
    }

    /// The state-graph run of `possible Reach using v over (x: M::<over>)
    /// { true }` under `universes`: the key of each instance's bound object, in
    /// instance order.
    fn reach(
        &self,
        over: &str,
        universes: Vec<PopulationUniverse>,
    ) -> Result<Vec<String>, ModelCheckRefusal> {
        self.reach_within(over, universes, ModelCheckLimits::default())
    }

    /// [`Self::reach`] under `limits`.
    fn reach_within(
        &self,
        over: &str,
        universes: Vec<PopulationUniverse>,
        limits: ModelCheckLimits,
    ) -> Result<Vec<String>, ModelCheckRefusal> {
        let run = self.reach_run(over, universes, limits)?;
        let [instances] = run.items.as_slice() else {
            panic!("one item");
        };
        if matches!(instances.as_slice(), [instance] if matches!(&instance.outcome, fsl_replay::StateGraphOutcome::NoInstance))
        {
            return Ok(Vec::new());
        }
        Ok(instances
            .iter()
            .map(|instance| {
                let reference = instance.over.as_ref().expect("a bound object");
                reference.object().as_str().to_owned()
            })
            .collect())
    }

    /// The state-graph run of [`Self::reach`]'s claim under `limits`.
    fn reach_run(
        &self,
        over: &str,
        universes: Vec<PopulationUniverse>,
        limits: ModelCheckLimits,
    ) -> Result<fsl_analyze::model_check::StateGraphRun, ModelCheckRefusal> {
        let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut graph_output_owner =
            crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

        let body = format!("possible Reach using v over (x: M::{over}) {{ true }}\n");
        let graph = declarations_in(PACKAGE, &self.documents.document, &body)
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}"));
        let package = CheckedPackage::link(graph);
        let [claim] = package.checked().state_graph_claims() else {
            panic!("one declared claim");
        };
        let root = TestRoot::new();
        let run = check_state_graph(
            StateGraphRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                subject: self.subject(&package, universes),
                temporal_clock_selections: Vec::new(),
                items: vec![StateGraphItem::new(claim)],
                reductions: Default::default(),
                deadlock_freedom: false,
                max_depth: None,
                limits,
                workers: 1,
                seed: None,
                retained: None,
            },
            &mut graph_output_owner,
            &mut root.exec(),
        )?;
        Ok(run)
    }

    /// The core's closure check of `over`'s clause under `universes`, of an
    /// empty certificate.
    fn check(
        &self,
        over: &str,
        universes: Vec<PopulationUniverse>,
    ) -> Result<fsl_replay::TemporalCertificateCheck, ClosureRefusal> {
        let package = self.clause(over);
        let clause = package.checked().temporal_clauses()[0].clause();
        let letters = Constant(true);
        check_closure(
            &crate::model_intake_support::with_model_certificate_provision(
                fsl_analyze::model_check::ModelCheckRequest::certificate_request_over(
                    |subject| {
                        fsl_analyze::analyze::checked_model_subject(
                            subject,
                            &TestRoot::new().exec(),
                        )
                        .expect("the fixture proof bounds fit")
                    },
                    &self.subject(&package, universes),
                    &[],
                    &ModelCheckItem::Clause {
                        clause,
                        letters: &letters,
                    },
                    Some(&fsl_replay::node_occurrence(
                        &package.checked().temporal_clauses()[0],
                    )),
                    fsl_replay::SmtEncodingLimits::default(),
                )
                .expect("the certificate request names the subject's package and clause"),
                &package,
                &[],
            ),
            &ClosureCertificate { states: Vec::new() },
            &ModelCheckLimits::default(),
            &mut TestRoot::new().exec(),
        )
    }
}

/// A letter whose one atom reads the same truth for every instance.
struct Constant(bool);

impl ModelLetters for Constant {
    crate::units::unguarded!();

    fn reads(&self, _atom: FormulaNodeId, _ctx: &EvalContext<'_>) -> crate::units::Reads {
        crate::units::unread()
    }

    fn atom(
        &self,
        _atom: FormulaNodeId,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _exec: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        Ok(if self.0 {
            AtomReading::True
        } else {
            AtomReading::False
        })
    }
}

fn instance(population: &str, key: &str) -> ModelInstance {
    ModelInstance {
        population: self::key(population),
        key: key.to_owned(),
    }
}

/// The requires-bound root of `population`: its declaration node, as FR-120
/// names a population root.
fn population_root(population: &str) -> DomainKey {
    DomainKey::Node {
        node: fsl_replay_base::test_support::fixture_key(
            PACKAGE,
            vec![
                filament_exact::PathSegment::Text("relation".to_owned()),
                filament_exact::PathSegment::Text("population".to_owned()),
                filament_exact::PathSegment::Text(ident(population)),
            ],
            0,
        ),
        path: Vec::new(),
    }
}

/// One declared population: its name and its member types.
type Declared<'a> = (&'a str, &'a [&'a str]);

const P1: (&str, &[&str]) = ("P1", &["Lamp", "Switch"]);
const P2: (&str, &[&str]) = ("P2", &["Thing"]);
const Q: (&str, &[&str]) = ("Q", &["Other"]);

// A checked clause ranges over every population that covers its `over` type, a
// member type that is `T` or a proper supertype of it, and S3 admits several
// (FR-125 Instancing). Admission by the subject is wider: a member type that
// is `T`, a subtype or a supertype of it. `over (x: Thing)` is covered by `P2`
// alone and admitted by both `P1` (by its subtypes) and `P2`.

/// FR-125-AC-8 and FR-125-AC-10: `P1` declares `Lamp` and `Switch`, `P2`
/// declares their supertype `Thing`, `Q` declares the unrelated `Other`.
/// Under universes `P1: [d, c]`, `P2: [b, a]`, `Q: [z]`, `over (x: Thing)`
/// has the instances `P1/d`, `P1/c`, `P2/b`, `P2/a`: one per key, though two
/// of `P1`'s member types are comparable with `Thing`, ordered by population
/// identity text then universe order, not by key. `Q` admits neither, and
/// `over (x: Other)` has `Q/z` alone. `over (x: Lamp)` has each key of `P1`,
/// which declares `Lamp`, and each key of `P2`, which admits `Lamp` by its
/// supertype. A violation names the first instance in that order.
#[trace("TC-520", "FR-125-AC-8", "FR-125-AC-10")]
#[test]
fn instances_are_each_key_of_each_admitting_population_in_canonical_order() {
    let world = world(
        &[P1, P2, Q],
        &[
            ("P1", &[("d", "Lamp"), ("c", "Switch")]),
            ("P2", &[("b", "Lamp"), ("a", "Switch")]),
            ("Q", &[("z", "Other")]),
        ],
    );
    let bounded = || universes(&[("Q", &["z"]), ("P2", &["b", "a"]), ("P1", &["d", "c"])]);
    assert_eq!(
        world.instances("Thing", bounded()).expect("bounded"),
        vec![
            instance("P1", "d"),
            instance("P1", "c"),
            instance("P2", "b"),
            instance("P2", "a"),
        ]
    );
    assert_eq!(
        world.instances("Other", bounded()).expect("bounded"),
        vec![instance("Q", "z")]
    );

    let declared = self::world(
        &[P1, Q],
        &[("P1", &[("d", "Lamp"), ("c", "Switch")]), ("Q", &[])],
    );
    assert_eq!(
        declared
            .instances("Lamp", universes(&[("Q", &["z"]), ("P1", &["d", "c"])]))
            .expect("bounded"),
        vec![instance("P1", "d"), instance("P1", "c")]
    );
    let supertype = self::world(
        &[P2, Q],
        &[("P2", &[("b", "Lamp"), ("a", "Switch")]), ("Q", &[])],
    );
    assert_eq!(
        supertype
            .instances("Lamp", universes(&[("Q", &["z"]), ("P2", &["b", "a"])]))
            .expect("bounded"),
        vec![instance("P2", "b"), instance("P2", "a")]
    );

    let outcome = world.run("Thing", bounded(), false).expect("checked");
    let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("expected Violated, got {outcome:?}");
    };
    assert_eq!(counterexample.kind, CounterexampleKind::Formula);
    assert_eq!(counterexample.over_binding, Some(instance("P1", "d")));
    assert!(matches!(
        world.run("Thing", bounded(), true).expect("checked"),
        ModelCheckOutcome::Holds { .. }
    ));
}

/// A key listed in an overlapping population's universe but
/// absent from every initial record is excluded, including when the key is
/// repeated in another population. Excluded keys retain first population and
/// universe occurrence order; a non-overlapping population does not contribute.
#[trace("TC-520", "FR-125-AC-10")]
#[test]
fn excluded_keys_are_initially_unadmitted_and_deduplicated_in_instance_order() {
    let world = world(
        &[P1, P2, Q],
        &[
            ("P1", &[("d", "Lamp")]),
            ("P2", &[("a", "Lamp")]),
            ("Q", &[("z", "Other")]),
        ],
    );
    let universes = universes(&[
        ("Q", &["z"]),
        ("P2", &["u", "a", "v"]),
        ("P1", &["d", "u", "w"]),
    ]);
    let package = world.formula("Thing", "always holds(true)");
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let system = ModelSystem::new(
        world.subject(&package, universes).simulation,
        &mut exec,
    )
    .expect("the bounded subject admits");
    let [clause] = package.checked().temporal_clauses() else {
        panic!("one temporal clause");
    };
    let bounds_root = crate::route::TestRoot::new();
    let bounds_exec = bounds_root.exec();
    assert_eq!(
        system
            .instances_with_context(
                &clause.clause().over().1,
                &crate::route::TestRoot::new().exec()
            )
            .expect("instances"),
        [instance("P1", "d"), instance("P2", "a")],
    );
    assert_eq!(
        system
            .excluded_keys(
                &clause.clause().over().1,
                bounds_exec.bounds(),
                bounds_exec.builder(),
            )
            .expect("excluded keys"),
        ["u", "w", "v"],
    );
}

/// FR-125-AC-10: `ModelSystem::instances` lists population then universe
/// order across `P1` and `P2`, a key listed by both once at its first
/// occurrence, and no key an initial record does not admit.
#[trace("TC-520", "FR-125-AC-10")]
#[test]
fn instances_cross_populations_in_order_and_take_a_repeated_key_once() {
    let check = |held: &[Held<'_>], listed: &[(&str, &[&str])], expected: &[ModelInstance]| {
        let world = world(&[P1, P2], held);
        let package = world.formula("Thing", "always holds(true)");
        let system = ModelSystem::new(
            world.subject(&package, universes(listed)).simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the bounded subject admits");
        let [clause] = package.checked().temporal_clauses() else {
            panic!("one temporal clause");
        };
        let over = &clause.clause().over().1;
        assert_eq!(
            system
                .instances_with_context(over, &crate::route::TestRoot::new().exec())
                .expect("instances"),
            expected
        );
    };
    check(
        &[
            ("P1", &[("d", "Lamp"), ("c", "Switch")]),
            ("P2", &[("b", "Lamp"), ("a", "Switch")]),
        ],
        &[("P1", &["d", "c"]), ("P2", &["b", "a"])],
        &[
            instance("P1", "d"),
            instance("P1", "c"),
            instance("P2", "b"),
            instance("P2", "a"),
        ],
    );
    check(
        &[
            ("P1", &[("d", "Lamp"), ("c", "Switch")]),
            ("P2", &[("c", "Switch"), ("a", "Switch")]),
        ],
        &[("P1", &["d", "c"]), ("P2", &["c", "a"])],
        &[
            instance("P1", "d"),
            instance("P1", "c"),
            instance("P2", "a"),
        ],
    );
    check(
        &[("P1", &[("d", "Lamp")]), ("P2", &[("a", "Switch")])],
        &[("P1", &["d", "u"]), ("P2", &["u", "a"])],
        &[instance("P1", "d"), instance("P2", "a")],
    );
}

/// FR-125-AC-15: a state-graph claim uses the same ordered instances as a
/// temporal claim over AC-10's populations, and both expose the same excluded
/// universe keys.
#[trace("TC-520", "FR-125-AC-15")]
#[test]
fn state_graph_claims_share_temporal_instance_and_excluded_key_order() {
    let world = world(
        &[P1, P2, Q],
        &[
            ("P1", &[("d", "Lamp")]),
            ("P2", &[("a", "Lamp")]),
            ("Q", &[]),
        ],
    );
    let bounded = universes(&[
        ("Q", &["z"]),
        ("P2", &["u", "a", "v"]),
        ("P1", &["d", "u", "w"]),
    ]);
    let package = world.formula("Thing", "always holds(true)");
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let system = ModelSystem::new(
        world.subject(&package, bounded.clone()).simulation,
        &mut exec,
    )
    .expect("the bounded subject admits");
    let [temporal] = package.checked().temporal_clauses() else {
        panic!("one temporal clause");
    };
    let bounds_root = crate::route::TestRoot::new();
    let bounds_exec = bounds_root.exec();
    let temporal_instances = system
        .instances_with_context(
            &temporal.clause().over().1,
            &crate::route::TestRoot::new().exec(),
        )
        .expect("instances");
    let excluded = system
        .excluded_keys(
            &temporal.clause().over().1,
            bounds_exec.bounds(),
            bounds_exec.builder(),
        )
        .expect("excluded keys");
    let graph_instances = world.reach("Thing", bounded).expect("state graph claim");
    assert_eq!(
        temporal_instances,
        [instance("P1", "d"), instance("P2", "a")]
    );
    assert_eq!(graph_instances, ["d", "a"]);
    assert_eq!(excluded, ["u", "w", "v"]);
}

/// FR-125-AC-15: a `Thing` hyper parameter reads the key `s` as its held
/// `Switch` reference. The narrower `Lamp` parameter reads the same key as an
/// `absent-key` undefined value, with the production checked hyper letters.
#[trace("TC-520", "FR-125-AC-15")]
#[test]
fn hyper_parameters_read_the_held_most_specific_type_or_absent_key() {
    let world = world(&[P1], &[("P1", &[("l", "Lamp"), ("s", "Switch")])]);
    let body = "hyper HThing using t0 over behaviours (v: M::Thing) \
        forall trace a of M { always holds((v = M::Switch#\"s\") @ a) }\n\
        hyper HLamp using t0 over behaviours (v: M::Lamp) \
        forall trace a of M { always holds((v = v) @ a) }\n";
    let graph = declarations_in(PACKAGE, &world.documents.document, body)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("hyper clauses check: {refusals:?}"));
    let package = CheckedPackage::link(graph);
    let universe = universes(&[("P1", &["l", "s"])]);
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let system = ModelSystem::new(
        world.subject(&package, universe).simulation,
        &mut exec,
    )
    .expect("the subject admits");
    let state = &system
        .initial_states(&crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[0];
    let held_references = system
        .invocation_receivers(state, &crate::route::TestRoot::new().exec())
        .expect("the initial state exposes its objects");
    assert!(
        held_references.iter().any(|(_, reference)| {
            reference.object().as_str() == "s"
                && format!("{:?}", reference.object_type()).contains("Switch")
        }),
        "the initial state must hold key s with its most-specific Switch type: {held_references:?}"
    );
    let clauses = package.checked().hyper_clauses();
    assert_eq!(clauses.len(), 2);
    let thing_clause = &clauses[0];
    let thing_index = thing_clause
        .formula()
        .nodes()
        .iter()
        .position(|node| matches!(node, filament_checked::model::temporal::FormulaNode::Holds))
        .expect("Thing has one holds atom");
    let thing_atom = thing_clause
        .formula()
        .node_id(thing_index)
        .expect("Thing atom has an id");
    let binding = [ParameterBinding {
        parameter: "v".to_owned(),
        instance: instance("P1", "s"),
    }];
    let thing_letters = CheckedHyperLetters::new(
        &package,
        thing_clause,
        vec![&system],
        &TestRoot::new().exec(),
    )
    .expect("Thing hyper letters");
    assert_eq!(
        thing_letters
            .atom(thing_atom, &binding, &[state], &mut TestRoot::new().exec())
            .expect("the held Switch reference is read"),
        AtomReading::True,
    );
    let lamp_clause = &clauses[1];
    let lamp_index = lamp_clause
        .formula()
        .nodes()
        .iter()
        .position(|node| matches!(node, filament_checked::model::temporal::FormulaNode::Holds))
        .expect("Lamp has one holds atom");
    let lamp_atom = lamp_clause
        .formula()
        .node_id(lamp_index)
        .expect("Lamp atom has an id");
    let lamp_letters = CheckedHyperLetters::new(
        &package,
        lamp_clause,
        vec![&system],
        &TestRoot::new().exec(),
    )
    .expect("Lamp hyper letters");
    let absent = lamp_letters
        .atom(lamp_atom, &binding, &[state], &mut TestRoot::new().exec())
        .expect("an absent key is undefined, not a refusal");
    assert!(
        matches!(
            absent,
        AtomReading::Undefined(UndefinedCause::Family(ref record))
            if record.reason == UndefinedReason::AbsentKey
        ),
        "{absent:?}"
    );

    // FR-172 "Object parameters": an object type no population overlaps
    // checks, and its parameter holds no population.
    let unrelated = "hyper HUnrelated using t0 over behaviours (v: M::Other) \
        forall trace a of M { always holds((v = v) @ a) }\n";
    let graph = declarations_in(PACKAGE, &world.documents.document, unrelated)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unrelated parameter checks: {refusals:?}"));
    let [unrelated] = graph.checked().hyper_clauses() else {
        panic!("one hyper clause");
    };
    assert!(graph.hyper_clause_facts()[0]
        .parameter_populations(0)
        .is_empty());
}

/// FR-125-AC-8: a population that admits `T` and has no universe is
/// `RequiresBound` naming it, though no initial state holds it and it is not
/// the population the clause names; one that does not admit `T` needs none.
/// When no admitting population has a key, or no population admits `T`, the
/// item is `NoInstance` before any state is explored.
#[trace("TC-520", "FR-125-AC-8")]
#[test]
fn an_unbounded_admitting_population_requires_a_bound_and_no_key_is_no_instance() {
    let world = world(&[P1, P2, Q], &[("P2", &[("b", "Lamp")])]);
    let refusal = world
        .run("Thing", universes(&[("P2", &["b"])]), true)
        .expect_err("P1 admits Thing and has no universe");
    let ModelCheckRefusal::RequiresBound(bound) = &refusal else {
        panic!("expected RequiresBound, got {refusal:?}");
    };
    let roots: Vec<_> = bound
        .domains
        .as_ref()
        .expect("generic unbounded domains")
        .iter()
        .map(|(key, kind)| (key.clone(), kind))
        .collect();
    assert_eq!(roots, [(population_root("P1"), DomainKind::Population)]);

    let world = self::world(&[P1, Q], &[("P1", &[("d", "Lamp")])]);
    assert_eq!(
        world
            .instances("Switch", universes(&[("P1", &["d"])]))
            .expect("Q does not admit Switch, so it needs no universe"),
        vec![instance("P1", "d")]
    );

    let empty: [(&[Declared<'_>], &str); 3] = [
        (&[P1, P2, Q], "Thing"),
        (&[P1, Q], "Lamp"),
        (&[P2, Q], "Lamp"),
    ];
    for (populations, over) in empty {
        let held: Vec<Held<'_>> = populations
            .iter()
            .map(|(name, _)| (*name, &[][..]))
            .collect();
        let world = self::world(populations, &held);
        let keys: Vec<(&str, &[&str])> = populations
            .iter()
            .map(|(name, _)| (*name, if *name == "Q" { &["z"][..] } else { &[][..] }))
            .collect();
        assert!(
            matches!(
                world.run(over, universes(&keys), true).expect("checked"),
                ModelCheckOutcome::Undecided {
                    cause: UndecidedCause::NoInstance,
                    stats,
                } if stats.product_states == 0
            ),
            "over {over} in {populations:?}"
        );
    }
    let world = self::world(&[P1, P2], &[("P1", &[]), ("P2", &[])]);
    let none = universes(&[("P1", &["d"]), ("P2", &["b"])]);
    assert_eq!(world.instances("Other", none.clone()), Ok(Vec::new()));
    assert!(matches!(
        world.run("Other", none, true).expect("checked"),
        ModelCheckOutcome::Undecided {
            cause: UndecidedCause::NoInstance,
            ..
        }
    ));
}

/// FR-125-AC-13: instancing exits before exploration in the specified order.
/// An unbounded overlapping population requires a universe even with no
/// initial state; bounded empty initials report NoInitialState; conflicting
/// same-key types refuse before any instance is formed; equal records for a
/// clock-free agreeing type admit; differing records refuse; and a bounded
/// subject with no admitted key reports NoInstance.
#[trace("TC-520", "FR-125-AC-13")]
#[test]
fn model_instancing_checks_bounds_initials_and_cross_snapshot_identity_first() {
    let mut unbounded = self::world(&[("animals", &["Animal"])], &[]);
    unbounded.initial.clear();
    let refusal = unbounded
        .run("Animal", Vec::new(), true)
        .expect_err("an overlapping unbounded population requires a bound");
    assert!(
        matches!(refusal, ModelCheckRefusal::RequiresBound(_)),
        "{refusal:?}"
    );

    let mut empty = self::world(&[("animals", &["Animal"])], &[("animals", &[])]);
    empty.initial.clear();
    assert!(matches!(
        empty.run("Animal", universes(&[("animals", &["c"])]), true),
        Ok(ModelCheckOutcome::Undecided {
            cause: UndecidedCause::NoInitialState,
            stats,
        }) if stats.product_states == 0
    ));

    let conflict = |split: bool| {
        let mut world = if split {
            self::world(
                &[("animals", &["Animal"]), ("dogs", &["Dog"])],
                &[("animals", &[("c", "Animal")]), ("dogs", &[])],
            )
        } else {
            self::world(
                &[("animals", &["Animal"]), ("dogs", &["Dog"])],
                &[("animals", &[("c", "Animal")]), ("dogs", &[("c", "Dog")])],
            )
        };
        if split {
            let identity = "s1";
            let second = world.documents.write(
                identity,
                PACKAGE,
                vec![
                    serde_json::json!({"population": ident("animals"), "complete": true,
                        "objects": []}),
                    serde_json::json!({"population": ident("dogs"), "complete": true,
                    "objects": [{"key": "c", "type": ident("Dog"),
                        "fields": {
                            "age": {"integer": "5"},
                            "weight": {"kind": "float64", "bits": "3ff0000000000000"}
                        }}]}),
                ],
            );
            world.initial = vec![world.initial[0].clone(), second];
        }
        world.run(
            "Animal",
            universes(&[("animals", &["c"]), ("dogs", &["c"])]),
            true,
        )
    };
    for split in [false, true] {
        let refusal = conflict(split).expect_err("one key cannot have two object types");
        let ModelCheckRefusal::Admission(failure) = refusal else {
            panic!("identity conflict is an admission refusal: {refusal:?}");
        };
        let AdmissionFailure::Refused(record) = *failure else {
            panic!("identity conflict is a typed refusal: {failure:?}");
        };
        assert_eq!(record.catalog.code(), Code::InvalidRuntimeInput.as_str());
        assert_eq!(record.catalog.cause(), "conflicting-identity");
        assert_eq!(record.fields.get("key").map(String::as_str), Some("c"));
        assert_eq!(
            record.fields.get("first_type").map(String::as_str),
            Some(ident("Animal").as_str())
        );
        assert_eq!(
            record.fields.get("second_type").map(String::as_str),
            Some(ident("Dog").as_str())
        );
    }

    let agreeing = self::world(
        &[("animals", &["Animal"]), ("moreAnimals", &["Animal"])],
        &[
            ("animals", &[("c", "Animal")]),
            ("moreAnimals", &[("c", "Animal")]),
        ],
    );
    let agreeing_package = agreeing.clause("Animal");
    assert!(ModelSystem::new(
        agreeing
            .subject(
                &agreeing_package,
                universes(&[("animals", &["c"]), ("moreAnimals", &["c"])]),
            )
            .simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .is_ok());
    assert_eq!(
        agreeing.instances(
            "Animal",
            universes(&[("animals", &["c"]), ("moreAnimals", &["c"])])
        ),
        Ok(vec![instance("animals", "c")])
    );
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let system = ModelSystem::new(
        agreeing
            .subject(
                &agreeing_package,
                universes(&[("animals", &["c"]), ("moreAnimals", &["c"])]),
            )
            .simulation,
        &mut exec,
    )
    .expect("agreeing shared reference admits");
    let initials = fsl_eval::simulation::TransitionSystem::try_initial(&system, &mut exec)
        .expect("the fixture native initial domain constructs");
    let expansion = fsl_eval::simulation::TransitionSystem::successors(
        &system,
        &initials[0],
        &mut exec,
    );
    assert!(expansion.is_ok(), "{expansion:?}");
    assert!(matches!(
        agreeing.run(
            "Animal",
            universes(&[("animals", &["c"]), ("moreAnimals", &["c"])]),
            true,
        ),
        Ok(ModelCheckOutcome::Holds { stats, .. }) if stats.product_states == 1
    ));

    let mut differing = self::world(
        &[("animals", &["Animal"]), ("moreAnimals", &["Animal"])],
        &[
            ("animals", &[("c", "Animal")]),
            ("moreAnimals", &[("c", "Animal")]),
        ],
    );
    let identity = differing.initial[0].clone();
    let mut snapshot: Json = serde_json::from_slice(
        differing
            .documents
            .snapshots
            .get(&identity)
            .expect("initial snapshot"),
    )
    .expect("snapshot JSON");
    snapshot["populations"][1]["objects"][0]["fields"]["age"] = json!({"integer": "6"});
    differing.documents.snapshots.insert(
        identity,
        serde_json::to_vec(&snapshot).expect("snapshot JSON"),
    );
    let differing_package = differing.clause("Animal");
    let refusal = ModelSystem::new(
        differing
            .subject(
                &differing_package,
                universes(&[("animals", &["c"]), ("moreAnimals", &["c"])]),
            )
            .simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .err()
    .expect("same-key records with different values are not coalesced");
    let AdmissionFailure::Refused(record) = refusal else {
        panic!("unequal shared records retain the typed refusal: {refusal:?}");
    };
    assert_eq!(record.catalog.code(), "unknown_required_feature");
    assert_eq!(record.catalog.cause(), "unsupported-feature");
    assert_eq!(
        record.fields.get("reason").map(String::as_str),
        Some("population-qualified-object-identity")
    );

    // `Other` is in no hierarchy with `Animal`, so its `c` is another object
    // universe's object and no conflict.
    let unrelated = self::world(
        &[("animals", &["Animal"]), ("others", &["Other"])],
        &[
            ("animals", &[("c", "Animal")]),
            ("others", &[("c", "Other")]),
        ],
    );
    assert_eq!(
        unrelated.instances(
            "Animal",
            universes(&[("animals", &["c"]), ("others", &["c"])])
        ),
        Ok(vec![instance("animals", "c")])
    );
    let no_key = self::world(&[("animals", &["Animal"])], &[("animals", &[])]);
    let no_key_result = no_key.run("Animal", universes(&[("animals", &["c"])]), true);
    assert!(
        matches!(
            &no_key_result,
            Ok(ModelCheckOutcome::Undecided {
                cause: UndecidedCause::NoInstance,
                stats,
            }) if stats.product_states == 0
        ),
        "{no_key_result:?}"
    );
}

#[trace("TC-520", "FR-125-AC-13")]
#[test]
fn model_instancing_compares_shared_float_fields_by_wire_bits() {
    let populations = &[("left", &["Animal"][..]), ("right", &["Animal"][..])];
    let held = &[
        ("left", &[("c", "Animal")][..]),
        ("right", &[("c", "Animal")][..]),
    ];
    let bounded_universes = || universes(&[("left", &["c"]), ("right", &["c"])]);

    let agreeing = world(populations, held);
    let package = agreeing.clause("Animal");
    assert!(ModelSystem::new(
        agreeing.subject(&package, bounded_universes()).simulation,
        &mut crate::route::TestRoot::new().exec()
    )
    .is_ok());

    let mut differing = world(populations, held);
    let identity = differing.initial[0].clone();
    let mut snapshot: Json = serde_json::from_slice(
        differing
            .documents
            .snapshots
            .get(&identity)
            .expect("initial snapshot"),
    )
    .expect("snapshot JSON");
    snapshot["populations"][1]["objects"][0]["fields"]["weight"]["bits"] =
        json!("3ff0000000000001");
    differing.documents.snapshots.insert(
        identity,
        serde_json::to_vec(&snapshot).expect("snapshot JSON"),
    );
    let package = differing.clause("Animal");
    let refusal = ModelSystem::new(
        differing.subject(&package, bounded_universes()).simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .err()
    .expect("different Float64 bit patterns are not identical records");
    let AdmissionFailure::Refused(record) = refusal else {
        panic!("different Float64 records retain the typed refusal: {refusal:?}");
    };
    assert_eq!(record.catalog.code(), "unknown_required_feature");
    assert_eq!(record.catalog.cause(), "unsupported-feature");
    assert_eq!(
        record.fields.get("reason").map(String::as_str),
        Some("population-qualified-object-identity")
    );
}

/// FR-125's Instancing for a state-graph claim: `possible Reach ... over (x:
/// M::Thing) { true }` is read through the same derivation as a clause, so
/// over the populations of the instance tests a subtype-conforming population
/// yields its objects in canonical order, a population that admits `Thing`
/// and has no universe refuses the run `RequiresBound` naming it, and no
/// admitting key gives the item no instance.
#[trace("TC-520", "FR-125-AC-7")]
#[test]
fn a_state_graph_claim_is_instanced_like_a_clause() {
    let world = world(
        &[P1, P2, Q],
        &[
            ("P1", &[("d", "Lamp"), ("c", "Switch")]),
            ("P2", &[("b", "Lamp"), ("a", "Switch")]),
            ("Q", &[("z", "Other")]),
        ],
    );
    let bounded = || universes(&[("Q", &["z"]), ("P2", &["b", "a"]), ("P1", &["d", "c"])]);
    assert_eq!(
        world.reach("Thing", bounded()).expect("bounded"),
        ["d", "c", "b", "a"]
    );
    assert_eq!(world.reach("Other", bounded()).expect("bounded"), ["z"]);

    let world = self::world(&[P1, P2, Q], &[("P2", &[("b", "Lamp")])]);
    let refusal = world
        .reach("Thing", universes(&[("P2", &["b"])]))
        .expect_err("P1 admits Thing and has no universe");
    let ModelCheckRefusal::RequiresBound(bound) = &refusal else {
        panic!("expected RequiresBound, got {refusal:?}");
    };
    let roots: Vec<_> = bound
        .domains
        .as_ref()
        .expect("generic unbounded domains")
        .iter()
        .map(|(key, kind)| (key.clone(), kind))
        .collect();
    assert_eq!(roots, [(population_root("P1"), DomainKind::Population)]);

    let world = self::world(&[P1, P2], &[("P1", &[]), ("P2", &[])]);
    let none = universes(&[("P1", &["d"]), ("P2", &["b"])]);
    assert!(world.reach("Other", none).expect("bounded").is_empty());
}

/// FR-125 and FR-338: the closure checker derives the same instances as
/// EN-1, so a population that admits `T` and has no universe, held by no
/// initial state and not the population the clause names, refuses the check
/// `NotSimulated(RequiresBound)` naming that population, before any
/// certificate state is read.
#[trace("TC-520", "FR-125-AC-8")]
#[test]
fn the_closure_checker_requires_a_bound_for_an_unbounded_admitting_population() {
    let world = world(&[P1, P2, Q], &[("P2", &[("b", "Lamp")])]);
    let refusal = world
        .check("Thing", universes(&[("P2", &["b"])]))
        .expect_err("P1 admits Thing and has no universe");
    let ClosureRefusal::NotSimulated(refusal) = &refusal else {
        panic!("expected NotSimulated, got {refusal:?}");
    };
    let NotSimulated::RequiresBound(RequiresBound { domains, .. }) = refusal.as_ref() else {
        panic!("expected RequiresBound, got {refusal:?}");
    };
    let roots: Vec<_> = domains
        .as_ref()
        .expect("generic unbounded domains")
        .iter()
        .map(|(key, kind)| (key.clone(), kind))
        .collect();
    assert_eq!(roots, [(population_root("P1"), DomainKind::Population)]);
}

/// A universe key is an object identity, so the empty key is a caller's
/// invalid input: EN-1 and the closure checker both refuse the subject's
/// admission `invalid_runtime_input`/`invalid-value` naming the population
/// and the key, never an internal fault of instancing.
#[trace("TC-520")]
#[test]
fn an_empty_universe_key_is_refused_as_invalid_input_not_a_fault() {
    let world = world(&[P1], &[("P1", &[("d", "Lamp")])]);
    let bad = || universes(&[("P1", &["d", ""])]);
    let invalid = |failure: &AdmissionFailure| match failure {
        AdmissionFailure::Refused(record) => {
            assert_eq!(record.catalog.code(), Code::InvalidRuntimeInput.as_str());
            assert_eq!(record.catalog.cause(), "invalid-value");
            assert_eq!(record.fields.get("key").map(String::as_str), Some(""));
        }
        other => panic!("expected Refused, got {other:?}"),
    };
    match world.run("Lamp", bad(), true) {
        Err(ModelCheckRefusal::Admission(failure)) => invalid(&failure),
        other => panic!("expected an admission refusal, got {other:?}"),
    }
    match world.check("Lamp", bad()) {
        Err(ClosureRefusal::Admission(failure)) => invalid(&failure),
        other => panic!("expected an admission refusal, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// Reading the bound parameter (FR-125-AC-11, AC-12)
// ---------------------------------------------------------------------------

impl World {
    /// The package declaring the clause `C`, `on origin`, over `x: M::<over>`
    /// with `formula`, and its checked node index.
    fn formula(&self, over: &str, formula: &str) -> CheckedPackage {
        self.clause_text(&format!("M::{over}"), "on origin", formula)
    }

    /// The package declaring the clause `C` over `x: <over>` with the
    /// activation `activation` and `formula`.
    fn clause_text(&self, over: &str, activation: &str, formula: &str) -> CheckedPackage {
        // A model subject counts the model's steps (FR-233); a trace subject
        // names a free role (FR-610-AC-3 reserves `model-steps`).
        let clock = if over.starts_with("M::") {
            "model-steps"
        } else {
            "events"
        };
        let body = format!(
            "temporal C using t0 over (x: {over}) clock \"{clock}\" {activation} {{ {formula} }}\n"
        );
        let graph = declarations_in(PACKAGE, &self.documents.document, &body)
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}"));
        CheckedPackage::link(graph)
    }

    /// EN-1's run of `formula` over `x: M::<over>` through the production
    /// letters of its checked clause.
    fn run_formula(
        &self,
        over: &str,
        formula: &str,
        universes: Vec<PopulationUniverse>,
    ) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
        let package = self.formula(over, formula);
        let system = ModelSystem::new(
            self.subject(&package, universes.clone()).simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the subject admits");
        let node = &package.checked().temporal_clauses()[0];
        let letters = system
            .clause_letters(node, &crate::route::TestRoot::new().exec())
            .expect("an unguarded clause");
        check_model(
            ModelCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &[],
                subject: self.subject(&package, universes),
                item: ModelCheckItem::Clause {
                    clause: node.clause(),
                    letters: &letters,
                },
                max_depth: None,
                limits: ModelCheckLimits::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Default::default(),
            },
            &mut TestRoot::new().exec(),
        )
    }

    /// EN-1's run of `formula` over `x: M::<over>` with the activation
    /// `activation`, through the production letters of its checked clause.
    fn run_activation(
        &self,
        over: &str,
        activation: &str,
        formula: &str,
        universes: Vec<PopulationUniverse>,
    ) -> ModelCheckOutcome {
        let package = self.clause_text(&format!("M::{over}"), activation, formula);
        let system = ModelSystem::new(
            self.subject(&package, universes.clone()).simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the subject admits");
        let node = &package.checked().temporal_clauses()[0];
        let letters = system
            .clause_letters(node, &crate::route::TestRoot::new().exec())
            .expect("a clause");
        check_model(
            ModelCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &[],
                subject: self.subject(&package, universes),
                item: ModelCheckItem::Clause {
                    clause: node.clause(),
                    letters: &letters,
                },
                max_depth: None,
                limits: ModelCheckLimits::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Default::default(),
            },
            &mut TestRoot::new().exec(),
        )
        .expect("checked")
    }

    /// The reading of the `when` condition of `activation` over `x: M::<over>`
    /// at the initial state, for each of `instances`.
    fn activation_readings(
        &self,
        over: &str,
        activation: &str,
        universes: Vec<PopulationUniverse>,
        instances: &[ModelInstance],
    ) -> Vec<AtomReading> {
        let package = self.clause_text(&format!("M::{over}"), activation, "always holds(true)");
        let system = ModelSystem::new(
            self.subject(&package, universes).simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the subject admits");
        let node = &package.checked().temporal_clauses()[0];
        let letters = system
            .clause_letters(node, &crate::route::TestRoot::new().exec())
            .expect("a clause");
        let start = system
            .initial_states(&crate::route::TestRoot::new().exec())
            .expect("the fixture native initial domain constructs")[0]
            .clone();
        instances
            .iter()
            .map(|instance| {
                letters
                    .activation(instance, &start, &mut TestRoot::new().exec())
                    .expect("the context is not exhausted")
            })
            .collect()
    }

    /// Each `holds` atom of `formula` over `x: M::<over>`, read at the
    /// initial state for each of `keys`' instances: `readings[atom][key]`.
    fn atom_readings(
        &self,
        over: &str,
        formula: &str,
        universes: Vec<PopulationUniverse>,
        instances: &[ModelInstance],
    ) -> Vec<Vec<AtomReading>> {
        let package = self.formula(over, formula);
        let system = ModelSystem::new(
            self.subject(&package, universes).simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the subject admits");
        let node = &package.checked().temporal_clauses()[0];
        let letters = system
            .clause_letters(node, &crate::route::TestRoot::new().exec())
            .expect("an unguarded clause");
        let start = system
            .initial_states(&crate::route::TestRoot::new().exec())
            .expect("the fixture native initial domain constructs")[0]
            .clone();
        let formula = node.clause().formula();
        (0..formula.nodes().len())
            .filter(|index| matches!(formula.nodes()[*index], FormulaNode::Holds { .. }))
            .map(|index| {
                let atom = FormulaNodeId::from_arena_index(index);
                instances
                    .iter()
                    .map(|instance| {
                        letters
                            .atom(atom, instance, &start, &mut TestRoot::new().exec())
                            .expect("the context is not exhausted")
                    })
                    .collect()
            })
            .collect()
    }
}

/// FR-125-AC-11: the bound parameter reads as the state's own reference to
/// the object under the instance's key, with that object's type, whichever
/// member type the population lists first: `x = r` for `r` the reference
/// `allInstances` yields, and `contains(allInstances<Thing>(P), x)`, are true
/// for a `Switch` and for a `Lamp` under a population listing `Lamp` before
/// `Thing`. The object is found by its key across the populations that
/// overlap `Thing`: with `c` listed by `P1` and `P2` and the object held by
/// `P2` alone, the instance (at `P1`, its first listing) reads
/// `contains(allInstances<Thing>(P2), x)` true, `P1` and `P2` both declaring
/// `Thing`, so that both cover the clause's `over` type.
#[trace("TC-520", "FR-125-AC-11")]
#[test]
fn the_bound_parameter_reads_as_the_reference_of_the_object_held_under_its_key() {
    const PM: Declared<'_> = ("PM", &["Lamp", "Thing"]);
    let world = world(&[PM], &[("PM", &[("l", "Lamp"), ("s", "Switch")])]);
    let bounded = || universes(&[("PM", &["l", "s"])]);
    let instances = [instance("PM", "l"), instance("PM", "s")];
    let readings = world.atom_readings(
        "Thing",
        "always (holds(exists(o in allInstances<M::Thing>(M::PM) : o = x)) \
            and holds(contains(allInstances<M::Thing>(M::PM), x)))",
        bounded(),
        &instances,
    );
    assert_eq!(
        readings,
        vec![vec![AtomReading::True; 2]; 2],
        "x equals the state's reference and is a member, for Lamp l and Switch s"
    );
    assert!(matches!(
        world
            .run_formula(
                "Thing",
                "always holds(contains(allInstances<M::Thing>(M::PM), x))",
                bounded()
            )
            .expect("checked"),
        ModelCheckOutcome::Holds { .. }
    ));

    const COVERING_P1: Declared<'_> = ("P1", &["Thing"]);
    let shared = self::world(
        &[COVERING_P1, P2],
        &[("P1", &[]), ("P2", &[("c", "Switch")])],
    );
    let both = || universes(&[("P1", &["c"]), ("P2", &["c"])]);
    let readings = shared.atom_readings(
        "Thing",
        "always (holds(contains(allInstances<M::Thing>(M::P2), x)) \
            and holds(exists(o in allInstances<M::Thing>(M::P2) : o = x)))",
        both(),
        &[instance("P1", "c")],
    );
    assert_eq!(readings, [[AtomReading::True], [AtomReading::True]]);
}

/// FR-125-AC-12: `dogs` declares `Dog` (universe `[d]`) and `animals`
/// `Animal` (universe `[k, t]`), holding a `Dog` under `k`, a `Cat` under `t`
/// and a `Dog` under `d`. `over (x: Dog)` has the instances `k`, `t`, `d`,
/// the clause is admitted with both populations covering `Dog`, `k` reads as
/// the `Dog` reference, `t`'s `Cat` reads `absent-key` in every read through
/// `x` and so refutes the unguarded `x.age`, while the atom `true` reads
/// normally there. The guard `G` over both populations is false at `t` and true
/// at `k` and `d`, and the guarded property holds; a guard over `animals`
/// alone is false at `d`. A subject whose only population holds only a `Cat`
/// still has its instance.
#[trace("TC-520", "FR-125-AC-12", "FR-940-AC-6")]
#[test]
fn a_key_holding_no_object_of_the_type_reads_absent_key() {
    let world = world(
        &[("animals", &["Animal"]), ("dogs", &["Dog"])],
        &[
            ("animals", &[("k", "Dog"), ("t", "Cat")]),
            ("dogs", &[("d", "Dog")]),
        ],
    );
    let bounded = || universes(&[("animals", &["k", "t"]), ("dogs", &["d"])]);
    // S3 admits the clause with both overlapping populations: it checks, and
    // its requirement record names each population as a domain.
    let package = world.formula("Dog", "always holds(true)");
    assert_eq!(package.checked().temporal_clauses().len(), 1);
    let populations = package
        .checker_record()
        .requirements()
        .values()
        .filter_map(|record| match record.requirements().extent() {
            ClaimExtent::Unbounded(domains) => Some(
                domains
                    .iter()
                    .filter(|(_, kind)| *kind == DomainKind::Population)
                    .count(),
            ),
            ClaimExtent::Bounded => None,
        })
        .sum::<usize>();
    assert_eq!(populations, 2);
    let instances = world.instances("Dog", bounded()).expect("bounded");
    assert_eq!(
        instances,
        vec![
            instance("animals", "k"),
            instance("animals", "t"),
            instance("dogs", "d")
        ]
    );

    let absent_key = AtomReading::Undefined(UndefinedCause::Family(UndefinedRecord {
        reason: UndefinedReason::AbsentKey,
        fields: BTreeMap::new(),
    }));
    // The reading of the one atom of `always holds(<atom>)` at each instance.
    let atom = |atom: &str| {
        let mut readings = world.atom_readings(
            "Dog",
            &format!("always holds({atom})"),
            bounded(),
            &instances,
        );
        assert_eq!(readings.len(), 1);
        readings.remove(0)
    };
    let (t, true_, false_) = (absent_key.clone(), AtomReading::True, AtomReading::False);
    // k reads as the Dog reference the population yields; d, held by `dogs`,
    // is no member of `animals`.
    assert_eq!(
        atom("exists(o in allInstances<M::Dog>(M::animals) : o = x)"),
        [true_.clone(), t.clone(), false_.clone()]
    );
    assert_eq!(
        atom("exists(o in allInstances<M::Dog>(M::dogs) : o = x)"),
        [false_.clone(), t.clone(), true_.clone()]
    );
    assert_eq!(
        atom("x.age >= 0"),
        [true_.clone(), t.clone(), true_.clone()]
    );
    // An atom that does not read x reads normally at the key of the Cat.
    assert_eq!(atom("true"), [true_.clone(), true_.clone(), true_.clone()]);

    let unguarded = world
        .run_formula("Dog", "always holds(x.age >= 0)", bounded())
        .expect("checked");
    let ModelCheckOutcome::Violated { counterexample, .. } = unguarded else {
        panic!("expected Violated, got {unguarded:?}");
    };
    assert_eq!(counterexample.over_binding, Some(instance("animals", "t")));
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
        panic!("expected an undefined evaluation: {counterexample:?}");
    };
    assert_eq!(AtomReading::Undefined(evaluation.cause.clone()), absent_key);
    assert!(matches!(
        world
            .run_formula("Dog", "always holds(true)", bounded())
            .expect("checked"),
        ModelCheckOutcome::Holds { .. }
    ));

    const IN_ANIMALS: &str = "present(lookup<M::Dog>(M::animals, x) absent empty)";
    const IN_DOGS: &str = "present(lookup<M::Dog>(M::dogs, x) absent empty)";
    let guard = format!("{IN_ANIMALS} or {IN_DOGS}");
    // G is false at t and true at k and d.
    assert_eq!(atom(&guard), [true_.clone(), false_.clone(), true_.clone()]);
    // The guarded read evaluates at every instance.
    assert_eq!(
        atom(&format!("({guard}) implies x.age >= 0")),
        vec![true_.clone(); 3]
    );
    // The animals-only guard is false at d, so the property it guards holds
    // there vacuously, though it is false where the guard holds (k).
    assert_eq!(
        atom(IN_ANIMALS),
        [true_.clone(), false_.clone(), false_.clone()]
    );
    assert_eq!(
        atom(&format!("{IN_ANIMALS} implies x.age > 9")),
        [false_.clone(), true_.clone(), true_.clone()]
    );
    assert!(matches!(
        world
            .run_formula(
                "Dog",
                &format!("always holds(({guard}) implies x.age >= 0)"),
                bounded()
            )
            .expect("checked"),
        ModelCheckOutcome::Holds { .. }
    ));

    let cats = self::world(&[("animals", &["Animal"])], &[("animals", &[("t", "Cat")])]);
    let only = || universes(&[("animals", &["t"])]);
    assert_eq!(
        cats.instances("Dog", only()).expect("bounded"),
        vec![instance("animals", "t")]
    );
    // The run settles on the instance's undefined read, never `NoInstance`.
    assert!(matches!(
        cats.run_formula("Dog", "always holds(x.age >= 0)", only())
            .expect("checked"),
        ModelCheckOutcome::Violated { .. }
    ));

    // Read the same Cat-under-Dog instance through authenticated package
    // bytes, including the activation's distinct Over and Trigger slots.
    let parity = |activation: &str, formula: &str, expected: &[AtomReading], guard: bool| {
        use filament_semantic_value::provenance::OccurrenceKey;
        use fsl_eval::simulation::model::PackageModelInput;
        use fsl_package::{BarePackage, BareSupply, EmitLimits, V2ReadLimits};

        let package = world.clause_text("M::Dog", activation, formula);
        let emission = fsl_package::emit(
            &package,
            &fsl_package::EmitRequest::new(EmitLimits::fixture()),
        )
        .expect("emits");
        let admitted = fsl_package::admit_checked_package(
            emission.package().bytes(),
            &world.documents.packages,
            V2ReadLimits::fixture(),
        )
        .expect("the written package admits");
        let identities = fsl_package::identity_rows(
            &emission,
            &admitted,
            &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
        )
        .expect("authentic identity rows");
        let equality = fsl_package::equality_witness(
            &emission,
            &admitted,
            &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
        )
        .expect("authentic equality rows");
        let bare = BarePackage::new(&admitted)
            .with_supply(
                BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
            )
            .expect("the handoff admits");
        let input = PackageModelInput::of_bounded(
            &bare,
            &world.documents.packages,
            ModelNormalizationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the model input rebuilds");
        let source = world.subject(&package, bounded());
        let mut bytes = world.subject(&package, bounded());
        bytes.simulation.input = input.input();
        assert!(bytes.simulation.source_package().is_none());
        let source_system = ModelSystem::new(
            source.simulation.clone(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("source admits");
        let bytes_system = ModelSystem::new(
            bytes.simulation.clone(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("package admits");
        let node = &package.checked().temporal_clauses()[0];
        let key = node.identity();
        let (package_source_clause, _) = input
            .temporal_clause_with_source(
                &OccurrenceKey::new(key.clone(), node.claim().clone()),
                CheckingLimits::default().nodes(),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the package clause rebuilds");
        let source_letters = source_system
            .clause_letters(node, &crate::route::TestRoot::new().exec())
            .expect("source letters");
        let bytes_letters = bytes_system
            .package_clause_letters(
                &package_source_clause,
                &key,
                &crate::route::TestRoot::new().exec(),
            )
            .expect("package letters");
        let read =
            |route: &str,
             letters: &dyn ModelLetters,
             system: &ModelSystem<'_>,
             clause: &filament_checked::model::temporal::CheckedTemporalClause| {
                let atom = clause
                    .formula()
                    .nodes()
                    .iter()
                    .position(|node| {
                        matches!(node, filament_checked::model::temporal::FormulaNode::Holds)
                    })
                    .expect("a holds atom");
                let atom = FormulaNodeId::from_arena_index(atom);
                instances
                .iter()
                .map(|instance| {
                    let root = TestRoot::new();
                    let mut exec = root.exec();
                    let start = &system.initial_states(&crate::route::TestRoot::new().exec()).expect("the fixture native initial domain constructs")[0];
                    if guard {
                        letters.activation(instance, start, &mut exec)
                    } else {
                        letters.atom(atom, instance, start, &mut exec)
                    }
                    .unwrap_or_else(|failure| {
                        let call_failure = bytes_letters.take_call_failure();
                        panic!("{route}: {activation} {formula}, {instance:?}: {failure:?}; call_failure={call_failure:?}")
                    })
                })
                .collect::<Vec<_>>()
            };
        let source_clause = node.clause();
        let from_source = read("source", &source_letters, &source_system, &source_clause);
        let from_bytes = read(
            "package",
            &bytes_letters,
            &bytes_system,
            &package_source_clause,
        );
        assert_eq!(from_bytes, from_source, "readings: {activation} {formula}");
        assert_eq!(from_bytes, expected);
        let run = |subject, clause, letters| {
            check_model(
                ModelCheckRequest {
                    fingerprint: None,
                    spill_memory_ceiling_bytes: None,
                    workers: 1,
                    temporal_clock_selections: &[],
                    subject,
                    item: ModelCheckItem::Clause { clause, letters },
                    max_depth: None,
                    limits: ModelCheckLimits::default(),
                    smt_encoding: Default::default(),
                    smt_run: Default::default(),
                    reductions: Default::default(),
                },
                &mut TestRoot::new().exec(),
            )
            .expect("the model check runs")
        };
        let from_source = run(source, node.clause(), &source_letters);
        let from_bytes = run(bytes, &package_source_clause, &bytes_letters);
        match (&from_bytes, &from_source) {
            (ModelCheckOutcome::Holds { certificate: bytes, stats: bytes_stats },
             ModelCheckOutcome::Holds { certificate: source, stats: source_stats }) => {
                assert_eq!(bytes, source, "certificate: {activation} {formula}");
                assert_eq!(bytes_stats, source_stats, "exploration: {activation} {formula}");
            }
            (ModelCheckOutcome::Violated { counterexample: bytes, stats: bytes_stats },
             ModelCheckOutcome::Violated { counterexample: source, stats: source_stats }) => {
                assert_eq!(bytes, source, "instance, position and cause: {activation} {formula}");
                assert_eq!(bytes_stats, source_stats, "exploration: {activation} {formula}");
            }
            _ => panic!("outcome differs or is not decisive: {activation} {formula}: {from_bytes:?}, {from_source:?}"),
        }
        from_bytes
    };
    let undefined = parity(
        "on origin",
        "always holds(x.age >= 0)",
        &[true_.clone(), t.clone(), true_.clone()],
        false,
    );
    let ModelCheckOutcome::Violated { counterexample, .. } = undefined else {
        panic!("the absent field read must violate");
    };
    assert_eq!(counterexample.over_binding, Some(instance("animals", "t")));
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
        panic!("the field read is undefined");
    };
    assert_eq!(evaluation.site.position, 0);
    assert_eq!(AtomReading::Undefined(evaluation.cause.clone()), absent_key);
    assert!(matches!(
        parity(
            "on origin",
            "always holds(true)",
            &[true_.clone(), true_.clone(), true_.clone()],
            false
        ),
        ModelCheckOutcome::Holds { .. }
    ));
    assert!(matches!(
        parity(
            "on origin",
            &format!("always holds(({guard}) implies x.age >= 0)"),
            &[true_.clone(), true_.clone(), true_.clone()],
            false
        ),
        ModelCheckOutcome::Holds { .. }
    ));
    let activation =
        "on each (y: M::Dog) when (present(lookup<M::Dog>(M::animals, y) absent empty))";
    let guarded = parity(
        activation,
        "always holds(x.age >= 0)",
        &[true_.clone(), false_.clone(), false_.clone()],
        true,
    );
    // FR-125 reads every atom at each claimed position even when the
    // activation guard is false: it controls activation, not definedness.
    let ModelCheckOutcome::Violated { counterexample, .. } = guarded else {
        panic!("the absent field atom must remain undefined under a false activation guard");
    };
    assert_eq!(counterexample.over_binding, Some(instance("animals", "t")));
    assert!(counterexample.prefix.is_empty());
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
        panic!("the absent field atom is undefined");
    };
    assert_eq!(evaluation.site.position, 0);
    assert!(matches!(
        evaluation.site.locus,
        fsl_replay::UndefinedLocus::Atom(atom) if atom.index() == 1
    ));
    assert_eq!(AtomReading::Undefined(evaluation.cause.clone()), absent_key);
    let undefined_guard = parity(
        "on each (y: M::Dog) when (y.age >= 0)",
        "always holds(true)",
        &[true_.clone(), t, true_],
        true,
    );
    assert!(matches!(
        undefined_guard,
        ModelCheckOutcome::Violated { .. }
    ));
}

/// the guard of `on each (y: Dog) when (g)` is read
/// through the production letters at every instance, with `y` bound to the
/// same reference as the clause's `over`. Over `animals` (`k` a `Dog`, `t` a
/// `Cat`) and `dogs` (`d`), the guard `G` reads false at `t` and true at `k`
/// and `d`; `always holds(false)` is then refuted at `k` (the first instance
/// whose guard holds) while a `when (false)` guard makes the same property
/// hold vacuously. A guard that reads a field through the absent `Cat` is
/// undefined there, naming `t`.
#[trace("TC-520")]
#[test]
fn a_guarded_activation_is_read_through_the_production_letters_at_each_instance() {
    let world = world(
        &[("animals", &["Animal"]), ("dogs", &["Dog"])],
        &[
            ("animals", &[("k", "Dog"), ("t", "Cat")]),
            ("dogs", &[("d", "Dog")]),
        ],
    );
    let bounded = || universes(&[("animals", &["k", "t"]), ("dogs", &["d"])]);
    let instances = [
        instance("animals", "k"),
        instance("animals", "t"),
        instance("dogs", "d"),
    ];
    let on_each = |guard: &str| format!("on each (y: M::Dog) when ({guard})");
    let absent_key = AtomReading::Undefined(UndefinedCause::Family(UndefinedRecord {
        reason: UndefinedReason::AbsentKey,
        fields: BTreeMap::new(),
    }));

    // P1: a guard that is false holds the property vacuously.
    assert!(matches!(
        world.run_activation("Dog", &on_each("false"), "always holds(false)", bounded()),
        ModelCheckOutcome::Holds { .. }
    ));

    // G reads false at t and true at k and d.
    let guard = "present(lookup<M::Dog>(M::animals, y) absent empty) \
        or present(lookup<M::Dog>(M::dogs, y) absent empty)";
    assert_eq!(
        world.activation_readings("Dog", &on_each(guard), bounded(), &instances),
        [AtomReading::True, AtomReading::False, AtomReading::True]
    );
    let outcome = world.run_activation("Dog", &on_each(guard), "always holds(false)", bounded());
    let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("expected Violated, got {outcome:?}");
    };
    assert_eq!(counterexample.over_binding, Some(instance("animals", "k")));
    assert_eq!(counterexample.kind, CounterexampleKind::Formula);

    // A guard reading through the absent key is undefined at t.
    assert_eq!(
        world.activation_readings("Dog", &on_each("y.age >= 1"), bounded(), &instances)[1],
        absent_key
    );
    let outcome = world.run_activation(
        "Dog",
        &on_each("y.age >= 1"),
        "always holds(true)",
        bounded(),
    );
    let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("expected Violated, got {outcome:?}");
    };
    assert_eq!(counterexample.over_binding, Some(instance("animals", "t")));
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
        panic!("expected an undefined evaluation: {counterexample:?}");
    };
    assert_eq!(AtomReading::Undefined(evaluation.cause.clone()), absent_key);
}

/// and FR-391: the populations a guard names join the clause's. Over
/// `x: Dog`, covered by `animals` and `dogs`, a body that names no
/// population has those two population domains; a guard that names `lamps`,
/// which does not cover `Dog`, adds `lamps` to the clause's named populations
/// and to its unbounded population domains, as a `holds` atom naming it does;
/// a guard that reads a `Dog` field adds that object to the record's elements.
#[trace("TC-520")]
#[test]
fn the_populations_a_guard_names_join_the_clauses() {
    let world = world(
        &[
            ("animals", &["Animal"]),
            ("dogs", &["Dog"]),
            ("lamps", &["Lamp"]),
        ],
        &[("animals", &[]), ("dogs", &[]), ("lamps", &[])],
    );
    let named = "exists(o in allInstances<M::Lamp>(M::lamps) : true)";
    let domains = |package: &CheckedPackage| {
        package
            .checker_record()
            .requirements()
            .values()
            .filter_map(|record| match record.requirements().extent() {
                ClaimExtent::Unbounded(domains) => Some(
                    domains
                        .iter()
                        .filter(|(_, kind)| *kind == DomainKind::Population)
                        .count(),
                ),
                ClaimExtent::Bounded => None,
            })
            .sum::<usize>()
    };
    let populations = |package: &CheckedPackage| {
        use fsl_semantics::source::NodeWalk;
        let node = &package.checked().temporal_clauses()[0];
        let mut named: Vec<String> = node
            .conditions()
            .values()
            .map(|(body, _)| body)
            .chain(node.guard().map(|(body, _)| body))
            .chain(node.captures().iter().map(|(body, _)| body))
            .flat_map(|body| body.root().descendants())
            .filter_map(|node| match node.kind() {
                filament_checked::node::NodeKind::NamedPopulation { population, .. } => {
                    Some(population.node.clone())
                }
                _ => None,
            })
            .collect();
        named.sort();
        named.dedup();
        named
    };

    let plain = world.clause_text(
        "M::Dog",
        "on each (y: M::Dog) when (true)",
        "always holds(true)",
    );
    assert_eq!(domains(&plain), 2);
    assert!(populations(&plain).is_empty());

    let guarded = world.clause_text(
        "M::Dog",
        &format!("on each (y: M::Dog) when ({named})"),
        "always holds(true)",
    );
    assert_eq!(domains(&guarded), 3);
    assert_eq!(populations(&guarded).len(), 1);
    assert!(
        populations(&guarded)[0].ends_with("lamps"),
        "{:?}",
        populations(&guarded)
    );

    let atom = world.clause_text(
        "M::Dog",
        "on each (y: M::Dog) when (true)",
        &format!("always holds({named})"),
    );
    assert_eq!(domains(&atom), 3);
    assert_eq!(populations(&atom), populations(&guarded));

    let elements = |package: &CheckedPackage| {
        package
            .checker_record()
            .requirements()
            .keys()
            .flat_map(|key| {
                package
                    .checker_record()
                    .item_elements(key, fixture_bounds(), fixture_storage())
                    .expect("bounded item elements")
                    .expect("a record")
                    .expect("resolves")
                    .into_iter()
            })
            .filter(|element| matches!(element, fsl_semantics::check::AbstractionKey::Object(_)))
            .count()
    };
    let reading = world.clause_text(
        "M::Dog",
        "on each (y: M::Dog) when (y.age >= 0)",
        "always holds(true)",
    );
    assert_eq!(elements(&plain), 0);
    assert_eq!(elements(&reading), 1);
}

/// FR-125-AC-17: an absent `x` remains a guard when forwarded through a let
/// alias and unchanged helper returns, while a helper that reads its argument
/// as a field still produces `absent-key`.
#[trace("TC-520", "FR-125-AC-17", "FR-361-AC-16")]
#[test]
fn absent_key_guard_provenance_flows_through_let_aliases_and_helpers() {
    let world = world(
        &[("animals", &["Animal"]), ("dogs", &["Dog"])],
        &[
            ("animals", &[("k", "Dog"), ("t", "Cat")]),
            ("dogs", &[("d", "Dog")]),
        ],
    );
    let bounded = universes(&[("animals", &["k", "t"]), ("dogs", &["d"])]);
    let package_for = |formula: &str| {
        let mut helpers = String::new();
        if formula.contains("same(") {
            helpers.push_str(
                "function same using v(r: Reference<M::Dog>): Reference<M::Dog> pure { r }\n",
            );
        }
        if formula.contains("ageOK") {
            helpers.push_str(
                "function ageOK using v(r: Reference<M::Dog>): Boolean pure { r.age >= 0 }\n",
            );
        }
        let body = format!(
            "{helpers}temporal C using t0 over (x: M::Dog) clock \"model-steps\" on origin {{ {formula} }}\n"
        );
        CheckedPackage::link(
            declarations_with_model_profile(PACKAGE, &world.documents.document, &body)
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &fsl_eval::value::S6aRewardEvaluator,
                )
                .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}")),
        )
    };
    let check = |formula: &str| {
        let package = package_for(formula);
        let subject = world.subject(&package, bounded.clone());
        let system = ModelSystem::new(
            subject.simulation.clone(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the subject admits");
        let node = &package.checked().temporal_clauses()[0];
        let letters = system
            .clause_letters(node, &crate::route::TestRoot::new().exec())
            .expect("an unguarded clause");
        check_model(
            ModelCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                subject,
                temporal_clock_selections: &[],
                item: ModelCheckItem::Clause {
                    clause: node.clause(),
                    letters: &letters,
                },
                max_depth: None,
                limits: ModelCheckLimits::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Default::default(),
            },
            &mut TestRoot::new().exec(),
        )
        .expect("the model check runs")
    };

    assert!(matches!(
        check(
            "always holds(let y = x in \
             ((present(lookup<M::Dog>(M::animals, same(y)) absent empty) or \
             present(lookup<M::Dog>(M::dogs, same(y)) absent empty)) implies ageOK(y)))"
        ),
        ModelCheckOutcome::Holds { .. }
    ));
    let unguarded = check("always holds(let y = x in ageOK(y))");
    let ModelCheckOutcome::Violated { counterexample, .. } = unguarded else {
        panic!("expected Violated, got {unguarded:?}");
    };
    assert_eq!(counterexample.over_binding, Some(instance("animals", "t")));
    let CounterexampleKind::UndefinedEvaluation(evaluation) = counterexample.kind else {
        panic!(
            "expected undefined-evaluation, got {:?}",
            counterexample.kind
        );
    };
    assert_eq!(
        AtomReading::Undefined(evaluation.cause),
        AtomReading::Undefined(UndefinedCause::Family(UndefinedRecord {
            reason: UndefinedReason::AbsentKey,
            fields: BTreeMap::new(),
        }))
    );
}

/// `ModelSystem::clause_letters` refuses a clause whose `over` parameter is
/// no object reference.
#[trace("TC-520")]
#[test]
fn letters_refuse_a_non_reference_over() {
    let world = world(&[P1], &[("P1", &[("l", "Lamp")])]);
    let package = world.clause_text("Integer", "on origin", "always holds(true)");
    let system = ModelSystem::new(
        world
            .subject(&package, universes(&[("P1", &["l"])]))
            .simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let node = &package.checked().temporal_clauses()[0];
    assert_eq!(
        system
            .clause_letters(node, &crate::route::TestRoot::new().exec())
            .err(),
        Some(LettersRefusal::OverNotReference)
    );
}

// ---------------------------------------------------------------------------
// The fault channel and the observation (QSL-1039)
// ---------------------------------------------------------------------------

impl World {
    /// The package declaring `declarations` and then the clause `C`,
    /// `always holds(true)`, over `x: M::Thing`.
    fn always_true_with(&self, declarations: &str) -> CheckedPackage {
        self.always_with(declarations, "true")
    }

    /// [`Self::always_true_with`] with the atom's condition `condition`.
    fn always_with(&self, declarations: &str, condition: &str) -> CheckedPackage {
        let body = format!(
            "{declarations}temporal C using t0 over (x: M::Thing) clock \"model-steps\" on origin {{ always holds({condition}) }}\n"
        );
        CheckedPackage::link(
            declarations_with_model_profile(PACKAGE, &self.documents.document, &body)
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &fsl_eval::value::S6aRewardEvaluator,
                )
                .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}")),
        )
    }
}

/// The `holds(true)` atom of `node`'s formula.
fn holds_atom(
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
) -> FormulaNodeId {
    let formula = node.clause().formula();
    let index = (0..formula.nodes().len())
        .find(|index| matches!(formula.nodes()[*index], FormulaNode::Holds { .. }))
        .expect("a holds atom");
    FormulaNodeId::from_arena_index(index)
}

/// QSL-1039: an atom id that is no `holds` atom of the clause is a typed
/// fault of the letters, not a panic.
#[trace("TC-520")]
#[test]
fn an_atom_that_is_no_holds_atom_of_the_clause_is_a_fault() {
    let world = world(&[P1], &[("P1", &[("l", "Lamp")])]);
    let package = world.always_true_with("");
    let system = ModelSystem::new(
        world
            .subject(&package, universes(&[("P1", &["l"])]))
            .simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let node = &package.checked().temporal_clauses()[0];
    let letters = system
        .clause_letters(node, &crate::route::TestRoot::new().exec())
        .expect("an unguarded clause");
    let formula = node.clause().formula();
    let not_holds = (0..formula.nodes().len())
        .find(|index| !matches!(formula.nodes()[*index], FormulaNode::Holds { .. }))
        .expect("the `always` node");
    let start = system
        .initial_states(&crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let read = letters.atom(
        FormulaNodeId::from_arena_index(not_holds),
        &instance("P1", "l"),
        &start,
        &mut TestRoot::new().exec(),
    );
    assert!(
        matches!(read, Err(AtomStop::Fault(_))),
        "expected a fault, got {read:?}"
    );
}

/// QSL-1039: a `holds` evaluation that is refused (here an authored
/// population bound exceeded, FR-380) is `AtomStop::Refused` at the letters
/// and the refusal `AtomRefused` of the model check, not a panic.
#[trace("TC-520", "FR-380-AC-7")]
#[test]
fn a_refused_holds_evaluation_is_a_refusal_of_the_atom_and_of_the_check() {
    const PM: Declared<'_> = ("PM", &["Lamp", "Thing"]);
    let world = world(&[PM], &[("PM", &[("a", "Lamp"), ("b", "Lamp")])]);
    let package = world.always_with(
        "bound OnePerSet on M::PM [1]\n",
        "contains(allInstances<M::Thing>(M::PM), x)",
    );
    let bounded = || universes(&[("PM", &["a", "b"])]);
    let system = ModelSystem::new(
        world.subject(&package, bounded()).simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let node = &package.checked().temporal_clauses()[0];
    let letters = system
        .clause_letters(node, &crate::route::TestRoot::new().exec())
        .expect("an unguarded clause");
    let start = system
        .initial_states(&crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let read = letters.atom(
        holds_atom(node),
        &instance("PM", "a"),
        &start,
        &mut TestRoot::new().exec(),
    );
    assert!(
        matches!(
            &read,
            Err(AtomStop::Refused(outcome))
                if matches!(outcome.as_ref(), ClauseOutcome::KernelRefused(
                    filament_exact::Refusal::CardinalityOutOfBound { count: 2, .. }
                ))
        ),
        "expected the bound's refusal, got {read:?}"
    );

    let checked = check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: world.subject(&package, bounded()),
            item: ModelCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut TestRoot::new().exec(),
    );
    assert!(
        matches!(
            checked,
            Err(ModelCheckRefusal::AtomRefused(
                ClauseOutcome::KernelRefused(filament_exact::Refusal::CardinalityOutOfBound {
                    count: 2,
                    ..
                })
            ))
        ),
        "expected the atom's refusal, got {checked:?}"
    );
}

/// QSL-1039 / SR-16618 FND-005: a state is observed once however many atoms
/// and instances read it.
#[trace("TC-520")]
#[test]
fn a_state_is_observed_once_for_all_the_reads_of_it() {
    let world = world(&[P1], &[("P1", &[("l", "Lamp"), ("s", "Switch")])]);
    let package = world.always_true_with("");
    let system = ModelSystem::new(
        world
            .subject(&package, universes(&[("P1", &["l", "s"])]))
            .simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let node = &package.checked().temporal_clauses()[0];
    let letters = system
        .clause_letters(node, &crate::route::TestRoot::new().exec())
        .expect("an unguarded clause");
    let start = system
        .initial_states(&crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    assert_eq!(letters.observations(), 0);
    for key in ["l", "s", "l"] {
        letters
            .atom(
                holds_atom(node),
                &instance("P1", key),
                &start,
                &mut TestRoot::new().exec(),
            )
            .expect("the context is not exhausted");
    }
    assert_eq!(letters.observations(), 1);
}

/// A world with two initial states, the first holding `l` and `s`, the
/// second only `l`.
fn two_state_world() -> World {
    let mut first = world(&[P1], &[("P1", &[("l", "Lamp"), ("s", "Switch")])]);
    let second = world(&[P1], &[("P1", &[("l", "Lamp")])]);
    let (_, bytes) = second
        .documents
        .snapshots
        .into_iter()
        .next()
        .expect("one snapshot");
    let bytes = String::from_utf8(bytes)
        .expect("utf8")
        .replace("\"s0\"", "\"s1\"")
        .into_bytes();
    let reference = fsl_semantics::model::observation::document_reference(&bytes)
        .expect("a document names itself");
    first.documents.snapshots.insert(reference.clone(), bytes);
    first.initial.push(reference);
    first
}

/// QSL-1039 / SR-16618 FND-005: a state that differs from the last one
/// observed is observed afresh, so the cache never serves one state's
/// observation for another: read through one set of letters in the order
/// 0, 1, 0, 1, 1, every read equals a read through fresh letters, and four
/// observations are made.
#[trace("TC-520")]
#[test]
fn a_changed_state_is_observed_afresh() {
    let world = two_state_world();
    let package = world.always_with("", "x = x");
    let system = ModelSystem::new(
        world
            .subject(&package, universes(&[("P1", &["l", "s"])]))
            .simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let node = &package.checked().temporal_clauses()[0];
    let atom = holds_atom(node);
    let states = system
        .initial_states(&crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs");
    assert_eq!(states.len(), 2, "two initial states");
    let instance = instance("P1", "s");
    let read = |letters: &dyn ModelLetters, state: &ModelSimState| {
        letters
            .atom(atom, &instance, state, &mut TestRoot::new().exec())
            .expect("a reading")
    };
    let oracle: Vec<_> = states
        .iter()
        .map(|state| {
            read(
                &system
                    .clause_letters(node, &crate::route::TestRoot::new().exec())
                    .expect("letters"),
                state,
            )
        })
        .collect();
    assert_ne!(oracle[0], oracle[1], "the two states read differently");
    let cached = system
        .clause_letters(node, &crate::route::TestRoot::new().exec())
        .expect("letters");
    for index in [0, 1, 0, 1, 1] {
        assert_eq!(
            read(&cached, &states[index]),
            oracle[index],
            "state {index}"
        );
    }
    assert_eq!(cached.observations(), 4);
}

/// `max_states` 0 as the model-check limits.
fn no_states() -> ModelCheckLimits {
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 0;
    limits
}

/// `max_states` 1 as the model-check limits.
fn one_state() -> ModelCheckLimits {
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 1;
    limits
}

/// FR-126-AC-26 (TC-521): `check_model` keys its initial set one state at a
/// time and refuses at `max_states` before keying the rest. Two distinct
/// initial states are both keyed under the default budget, but only the first
/// under `max_states` 0, which stops with `MaxStates` naming 0.
#[trace("TC-521", "FR-126-AC-26")]
#[test]
fn check_model_refuses_at_max_states_before_keying_the_later_initial_states() {
    let world = two_state_world();
    let both = || universes(&[("P1", &["l", "s"])]);
    let before = fsl_analyze::model_check::keyed_initial_states();
    let held = world.run("Thing", both(), true).expect("checked");
    assert!(matches!(held, ModelCheckOutcome::Holds { .. }), "{held:?}");
    assert_eq!(fsl_analyze::model_check::keyed_initial_states() - before, 2);
    let before = fsl_analyze::model_check::keyed_initial_states();
    let stopped = world
        .run_within("Thing", both(), true, no_states())
        .expect("checked");
    assert!(
        matches!(
            stopped,
            ModelCheckOutcome::Stopped {
                cause: fsl_replay::IncompleteCause::ResourceExhausted,
                limit: Some(fsl_replay::ReachedLimit {
                    limit: fsl_replay::ModelCheckLimit::MaxStates,
                    value: 0,
                }),
                ..
            }
        ),
        "{stopped:?}"
    );
    assert_eq!(fsl_analyze::model_check::keyed_initial_states() - before, 0);
    assert_eq!(stopped.stats().generated_model_initial_states, 0);

    let stopped = world
        .run_within("Thing", both(), true, one_state())
        .expect("checked");
    assert!(
        matches!(
            stopped,
            ModelCheckOutcome::Stopped {
                cause: fsl_replay::IncompleteCause::ResourceExhausted,
                limit: Some(fsl_replay::ReachedLimit {
                    limit: fsl_replay::ModelCheckLimit::MaxStates,
                    value: 1,
                }),
                ..
            }
        ),
        "{stopped:?}"
    );
    assert_eq!(stopped.stats().generated_model_initial_states, 1);
}

/// FR-126-AC-26 (TC-521): the state-graph explorer refuses at `max_states`
/// the same way, keying only the first of two initial states under `max_states`
/// 0.
#[trace("TC-521", "FR-126-AC-26")]
#[test]
fn state_graph_refuses_at_max_states_before_keying_the_later_initial_states() {
    let world = two_state_world();
    let before = fsl_analyze::model_check::keyed_initial_states();
    let run = world
        .reach_run("Thing", universes(&[("P1", &["l", "s"])]), no_states())
        .expect("checked");
    assert!(
        matches!(
            run.graph.end,
            fsl_replay::RunEnd::Stopped {
                cause: fsl_replay::IncompleteCause::ResourceExhausted,
                limit: Some(fsl_replay::ReachedLimit {
                    limit: fsl_replay::ModelCheckLimit::MaxStates,
                    value: 0,
                }),
            }
        ),
        "{:?}",
        run.graph.end
    );
    assert_eq!(fsl_analyze::model_check::keyed_initial_states() - before, 0);
    assert_eq!(run.graph.stats.generated_model_initial_states, 0);
}

/// FR-125 "Instancing": the instances of `v: M::Thing` are the admitted keys
/// of the populations that overlap `Thing`. `P1` (through `Lamp`) overlaps
/// it; `spare`, in `P1`'s universe, is admitted by no initial state and is
/// excluded. `Q`, a population of `Dog`'s supertype `Animal`, does not overlap
/// `Thing`: it contributes no instance, and settlement refuses its key as it
/// refuses `spare`.
#[trace("TC-3219", "FR-181-AC-8")]
#[test]
fn hyper_instances_are_the_admitted_keys_of_the_overlapping_populations() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = world(
        &[("P1", &["Dog", "Lamp"]), ("Q", &["Animal"])],
        &[("P1", &[("l", "Lamp")]), ("Q", &[("a", "Animal")])],
    );
    let body = "hyper H using t0 over behaviours (v: M::Thing) \
        exists trace a of M { always holds((v = v) @ a) }\n";
    let graph = declarations_in(PACKAGE, &world.documents.document, body)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the hyper clause checks: {refusals:?}"));
    let package = CheckedPackage::link(graph);
    let [clause] = package.checked().hyper_clauses() else {
        panic!("one hyper clause");
    };
    let both = || universes(&[("P1", &["l", "spare"]), ("Q", &["a", "b"])]);
    let limits = ModelCheckLimits::default();
    let system = ModelSystem::new(
        world.subject(&package, both()).simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let evaluator_clause = clause;
    let letters = CheckedHyperLetters::new(
        &package,
        evaluator_clause,
        vec![&system],
        &TestRoot::new().exec(),
    )
    .expect("the letters build");
    let root = TestRoot::new();
    let run = check_single_existential(
        SingleExistentialRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            clause,
            evaluator_clause: &evaluator_clause,
            subject: world.subject(&package, both()),
            letters: &letters,
            limits,
            max_depth: None,
            seed: None,
        },
        &mut graph_output_owner,
        &mut root.exec(),
    )
    .expect("the HP-5 run is not refused");
    let bound = |key: &str| vec![("v".to_owned(), key.to_owned())];
    let listed: Vec<_> = run
        .instances
        .iter()
        .map(|decided| decided.instance.clone())
        .collect();
    assert_eq!(listed, [bound("l")]);

    let subjects = [world.subject(&package, both())];
    let request = ProductClosureRequest {
        subject: fsl_replay::CheckedProductSubject {
            subjects: subjects
                .iter()
                .map(|subject| {
                    fsl_replay::checked_subject(
                        &subject.simulation,
                        subject
                            .proof_bounds
                            .iter()
                            .map(FixtureCheckedCopy::fixture_copy)
                            .collect(),
                    )
                    .expect("native checked owner")
                })
                .collect(),
            claim: (clause)
                .occurrence()
                .expect("authored claim occurrence")
                .clone(),
            position_limit: u64::MAX,
        },
    };
    let method = StateGraphMethod {
        limits,
        max_depth: None,
        seed: 0,
        state_constraint: false,
    };
    let mut instances = run.instances.into_iter();
    let original = instances.next().expect("one admitted binding");
    assert!(instances.next().is_none());
    let original_binding = original.instance.as_ptr();
    let original_stats = original.stats;
    let original_certificate = original
        .certificate
        .as_ref()
        .expect("the positive product certificate")
        .instance
        .as_ptr();
    let fsl_replay::ExistentialOutcome::Witnessed { lassos } = &original.outcome else {
        panic!("the positive product supplies original witness lassos")
    };
    let original_lassos = lassos.as_ptr();
    let held = settle_existential(
        &request,
        original,
        &method,
        &mut graph_output_owner,
        &mut TestRoot::new().exec(),
    )
    .expect("replay binds the key the engine listed");
    assert_eq!(held.record.label(), ResultLabel::Proved);
    let mut original = held
        .into_source()
        .expect("the same witnessed source returns after settlement");
    assert_eq!(original.instance.as_ptr(), original_binding);
    assert_eq!(original.stats, original_stats);
    assert_eq!(
        original.certificate.as_ref().unwrap().instance.as_ptr(),
        original_certificate
    );
    let fsl_replay::ExistentialOutcome::Witnessed { lassos } = &original.outcome else {
        panic!("positive settlement must restore its original witness variant")
    };
    assert_eq!(lassos.as_ptr(), original_lassos);
    for key in ["a", "spare"] {
        let admitted_binding = std::mem::replace(&mut original.instance, bound(key));
        let foreign_binding = original.instance.as_ptr();
        let refusal = settle_existential(
            &request,
            original,
            &method,
            &mut graph_output_owner,
            &mut TestRoot::new().exec(),
        )
        .err()
        .unwrap_or_else(|| panic!("{key}: the binding must be refused"));
        let fsl_replay::ExistentialSettlementRefusal::InvalidInstance { instance } = refusal else {
            panic!(
                "{key}: expected the typed binding refusal with original source, got {refusal:?}"
            )
        };
        original = *instance;
        assert_eq!(original.instance.as_ptr(), foreign_binding);
        assert_eq!(original.instance, bound(key));
        assert_eq!(original.stats, original_stats);
        assert_eq!(
            original.certificate.as_ref().unwrap().instance.as_ptr(),
            original_certificate
        );
        let fsl_replay::ExistentialOutcome::Witnessed { lassos } = &original.outcome else {
            panic!("{key}: binding refusal must preserve original witness metadata")
        };
        assert_eq!(lassos.as_ptr(), original_lassos);
        original.instance = admitted_binding;
    }
    assert_eq!(original.instance.as_ptr(), original_binding);
}

/// The `native-analyze/1` run of the claim `body` declares over the
/// population `pets`, which declares `Dog`, ordered before `Lamp` and in
/// `Animal`'s universe, and holds a `Lamp` under `l`.
fn analyze_over_pets(name: &str, body: &str, item: Json) -> crate::analyze_cli_support::Run {
    let world = world(&[("pets", &["Dog", "Lamp"])], &[("pets", &[("l", "Lamp")])]);
    let workspace = Workspace::new(name);
    let snapshot = world
        .documents
        .snapshots
        .values()
        .next()
        .expect("one snapshot");
    analyze(&request_over(
        &workspace,
        &unit_text_in(PACKAGE, body),
        &world.documents.document,
        std::slice::from_ref(snapshot),
        json!({"items": [item]}),
    ))
}

/// FR-125 "Instancing"'s written binding of the key `l`: `Thing`'s universe,
/// the admitted type `Lamp` and the key.
pub(crate) fn the_admitted_lamp() -> Json {
    json!({
        "identity": "l",
        "object_type": {
            "original": {"node": "ix://test/things/Lamp", "package": "test/things"},
            "owner_effective_type": null
        },
        "type": "reference",
        "universe": {
            "ordinal": 0,
            "package": "test/things",
            "path": ["model", "object_type", "ix://test/things/Thing"]
        }
    })
}

/// FR-125 "Instancing", FR-181: the HP-5 witness of `v: M::Thing` names the
/// admitted `Lamp`, neither the declared type `Thing` nor the population's
/// least member type `Dog`.
#[trace("TC-520")]
#[test]
fn an_hp5_witness_binds_the_admitted_member_type() {
    let run = analyze_over_pets(
        "instances-hp5-admitted-type",
        "hyper H using t0 over behaviours (v: M::Thing) \
            exists trace a of M { eventually always holds((v = v) @ a) }\n",
        json!({"claim": "H", "temporal": {"witness_samples": 0}}),
    );
    assert_eq!(label(&run.item(0)), "proved", "{}", run.document());
    assert_eq!(
        run.item(0)["record"]["evidence"][0]["instance"],
        json!({"type": "instance", "parameter": "v", "key": typed_key(the_admitted_lamp())}),
        "{}",
        run.document()
    );
}

/// FR-125 "Instancing": the state-graph evidence of `over (x: M::Thing)`
/// names the admitted `Lamp`, not the declared `over` type.
#[trace("TC-520")]
#[test]
fn state_graph_evidence_binds_the_admitted_member_type() {
    let run = analyze_over_pets(
        "instances-state-graph-admitted-type",
        "possible P using v over (x: M::Thing) { true }\n",
        json!({"claim": "P"}),
    );
    assert_eq!(label(&run.item(0)), "proved", "{}", run.document());
    assert_eq!(
        run.item(0)["record"]["evidence"]["instance"],
        json!({"type": "instance", "parameter": "x", "key": typed_key(the_admitted_lamp())}),
        "{}",
        run.document()
    );
}

/// FSpec FR-393: the evidence of a clause with no object parameter carries
/// `parameter` and `key` both `null` and is one `ItemEvidence` entry, which
/// the schema refuses with exactly one of the two `null`.
#[trace("FSpec-FR-393-AC-8")]
#[test]
fn graph_evidence_of_a_clause_with_no_object_parameter_validates() {
    let run = analyze_over_pets(
        "instances-state-graph-no-object-parameter",
        "possible P using v { true }\n",
        json!({"claim": "P", "temporal": {"witness_samples": 0}}),
    );
    assert_eq!(label(&run.item(0)), "proved", "{}", run.document());
    let evidence = run.item(0)["record"]["evidence"].clone();
    let none = json!({"type": "instance", "parameter": null, "key": null});
    assert_eq!(evidence["instance"], none, "{}", run.document());
    let compiled = crate::provider_schema_support::provider_definition("ItemEvidence");
    crate::provider_schema_support::assert_valid(&compiled, &json!([evidence]), "the evidence");
    for (member, value) in [
        ("parameter", json!("x")),
        ("key", typed_key(the_admitted_lamp())),
    ] {
        let mut half = evidence.clone();
        half["instance"][member] = value;
        assert!(
            !compiled.is_valid(&json!([half])),
            "only {member} bound: {half}"
        );
    }
}

/// FR-125 "Instancing": a refuted temporal `over_binding` of
/// `over (x: M::Thing)` names the admitted `Lamp`, not the declared `over`
/// type.
#[trace("TC-520", "FR-125-AC-9")]
#[test]
fn a_refuted_over_binding_names_the_admitted_member_type() {
    let run = analyze_over_pets(
        "instances-temporal-admitted-type",
        "temporal C using t0 over (x: M::Thing) clock \"model-steps\" on origin \
            { always holds(x != x) }\n",
        json!({"claim": "C"}),
    );
    assert_eq!(label(&run.item(0)), "refuted", "{}", run.document());
    assert_eq!(
        run.item(0)["counterexample"]["over_binding"],
        // FSpec FR-181: the UTF-8 byte of the key `l`.
        with_identity(the_admitted_lamp(), "6c"),
        "{}",
        run.document()
    );
}

/// FR-125 "Instancing": a system whose initial states are given to it, as a
/// refinement's mapped abstract system is (FSL FR-630), writes the admitted
/// member type of those states, not the declared `over` type.
#[trace("TC-520", "FR-125-AC-9")]
#[test]
fn given_initial_states_write_the_admitted_member_type() {
    let world = world(&[("P1", &["Dog", "Lamp"])], &[("P1", &[("l", "Lamp")])]);
    let package = world.clause("Thing");
    let clause = package.checked().temporal_clauses()[0].clause();
    let held = || universes(&[("P1", &["l"])]);
    let read = ModelSystem::new(
        world.subject(&package, held()).simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let states: Vec<_> = read
        .initial_states(&crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .iter()
        .map(|state| {
            let anchor = state.required_anchor().expect("a snapshot state").clone();
            (state.state().clone(), anchor)
        })
        .collect();
    let mut request = world.subject(&package, held()).simulation;
    request.initial = Vec::new();
    let given = ModelSystem::new(request, &mut crate::route::TestRoot::new().exec())
        .expect("a subject with no initial snapshot admits")
        .with_initial_states(states, &TestRoot::new().exec())
        .expect("the given states admit");
    let over = &clause.over().1;
    let filament_exact::ValueType::Reference(thing) = over else {
        panic!("a reference `over` type");
    };
    let instances = given
        .instances_with_context(over, &crate::route::TestRoot::new().exec())
        .expect("the instances");
    let [instance] = instances.as_slice() else {
        panic!("one admitted key: {instances:?}");
    };
    let owner = thing
        .checked_owner_effective_type(fixture_bounds(), fixture_storage())
        .expect("the fixture's declared type owner fits");
    let declared = filament_exact::EffectiveId::construct(
        owner.as_ref(),
        thing
            .owner_chain()
            .last()
            .expect("the effective declaration")
            .clone(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the fixture's declared type fits");
    let written = given
        .written_reference(declared, instance, fixture_bounds(), fixture_storage())
        .expect("the fixture reference fits")
        .expect("the binding is written");
    assert_eq!(written.object().as_str(), "l");
    let admitted_type = format!("{:?}", written.object_type());
    assert!(admitted_type.contains("Lamp"), "{admitted_type}");
}
