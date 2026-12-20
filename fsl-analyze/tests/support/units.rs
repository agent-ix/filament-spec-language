// SPDX-License-Identifier: AGPL-3.0-or-later
#![allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
//! Units other than `Counter` for the model-check tests: ADR-018 §6's
//! ConfigVersion example and shipped units over `examples/config-version`'s
//! domain package, and FR-126-AC-4's `Health` unit over a domain package
//! written here. Each is compiled through S1 to S4 as `crate::counter`'s
//! units are, and read through the test's own letters.

use filament_checked::model::temporal::CheckedTemporalClause;
use filament_semantic_value::checking::CheckMode;
use std::ops::Index;
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_exact::Value;
use fsl_eval::context::EvalContext;
use filament_semantic_value::checking::CheckingLimits;
use fsl_eval::automaton::translate;
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters, ModelSubject};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimState, ModelSimulationRequest, PopulationUniverse,
};
use fsl_eval::temporal::AtomReading;
use fsl_package::CheckedPackage;

use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::meaning;
use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
use serde_json::{json, Value as Json};

pub(crate) use crate::letters::{unguarded, unread, Reads};
use crate::shared_world::{self, ModelDocuments, OperationClauses, UnitSource};

/// `examples/config-version`'s domain package and unit text, the datum the
/// example's own fixtures and `fsl-package`'s corpus read.
#[path = "../../../examples/config-version/spine_unit.rs"]
pub(crate) mod config_version;

pub(crate) use config_version::PACKAGE_IDENTITY as CONFIG;

/// A domain package and where its objects live.
pub(crate) struct Domain {
    /// The package identity.
    pub(crate) package: &'static str,
    /// The one population's name.
    pub(crate) population: &'static str,
    /// The one object type's name.
    pub(crate) object: &'static str,
    /// The Semantic IR 2.0.0 document.
    pub(crate) document: Vec<u8>,
}

impl Domain {
    /// `examples/config-version`'s domain package with `attemptUpdate`'s
    /// frame scoped to its receiver (`modifies_receiver`), so an update of
    /// one object leaves the other as it is, as ADR-018 §6's subject
    /// requires: the shipped frame grants the field of every object, and
    /// with two objects over `Int[0, 1000]` that is a million candidates
    /// per step.
    pub(crate) fn config_version() -> Self {
        let mut document: Json = serde_json::from_str(config_version::DOMAIN_PACKAGE)
            .expect("the shipped domain package is JSON");
        let frame = &mut document["types"][1]["operations"][0]["frame"];
        assert_eq!(frame["modifies"].as_array().map(Vec::len), Some(1));
        let field = frame["modifies"][0].clone();
        *frame = json!({"modifies": [], "modifies_receiver": [field],
            "creates": [], "deletes": []});
        Self {
            package: CONFIG,
            population: "config_history",
            object: "ConfigVersion",
            document: document.to_string().into_bytes(),
        }
    }

    /// This domain with `VersionNumber` narrowed from `Int[0, 1000]` to
    /// `Int[0, max]`, for a unit that reaches versions up to `max` only.
    /// Expanding a state tries every value of the field, one candidate each;
    /// a candidate over `max` is rejected by the unit's post clause and never
    /// becomes a state, so the extra candidates cost about a second a state
    /// and add no behaviour.
    pub(crate) fn with_versions_up_to(mut self, max: i64) -> Self {
        let mut document: Json =
            serde_json::from_slice(&self.document).expect("the domain package is JSON");
        let bound = document["types"][0]["constraints"]
            .as_array_mut()
            .and_then(|constraints| {
                constraints
                    .iter_mut()
                    .find(|constraint| constraint["keyword"] == "max")
            })
            .expect("VersionNumber has a max constraint");
        assert_eq!(bound["operands"]["value"], "1000");
        bound["operands"]["value"] = json!(max.to_string());
        self.document = document.to_string().into_bytes();
        self
    }

    fn ident(&self, suffix: &str) -> String {
        format!("ix://{}/{suffix}", self.package)
    }

    pub(crate) fn key(&self, suffix: &str) -> DeclarationKey {
        DeclarationKey {
            package: self.package.to_owned(),
            node: self.ident(suffix),
        }
    }
}

/// The unit text of a model header over `domain`, aliased `alias`, and
/// `body` after it.
pub(crate) fn unit(domain: &Domain, alias: &str, body: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t0 = \"filament.temporal.infinite-trace/v1\";\n\
         model {alias} = \"{}\";\n\
         function Noop using v(): Boolean pure {{ true }}\n{body}",
        domain.package
    )
}

/// A temporal clause `C` over `over`, `on origin`, with `fairness` and
/// `formula`.
pub(crate) fn clause(over: &str, fairness: &str, formula: &str) -> String {
    format!(
        "temporal C using t0 over ({over}) clock \"model-steps\" on origin {{ {fairness} {formula} }}\n"
    )
}

/// The checked package of `text` over `domain`, and its declared clauses.
pub(crate) fn checked(domain: &Domain, text: &str) -> Arc<CheckedPackage> {
    checked_with_mode(domain, text, CheckMode::Linked)
}

/// [`checked`] with an explicit checker mode.
pub(crate) fn checked_with_mode(
    domain: &Domain,
    text: &str,
    mode: CheckMode,
) -> Arc<CheckedPackage> {
    let packages = fsl_eval::simulation::test_route::with_ctx(|ctx| {
        fsl_model_intake::package_input(
            [domain.document.as_slice()],
            ctx.bounds(),
            ctx.builder(),
        )
        .unwrap()
    });
    let declarations = shared_world::declarations(
        text,
        &UnitSource {
            authority: "agent-ix",
            identity: "units",
            path: "units.native",
        },
        "package",
        &packages,
        OperationClauses::Parsed,
        Vec::new(),
    )
    .expect("the unit assembles");
    let graph = declarations
        .check(
            mode,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{text}: the unit checks: {refusals:?}"));
    Arc::new(CheckedPackage::link(graph))
}

/// What this file holds next to the shared world.
pub(crate) struct UnitExtra {
    /// The native unit the package was checked from.
    pub(crate) unit: Vec<u8>,
    pub(crate) domain: Domain,
    pub(crate) clauses: ClauseView,
    pub(crate) keys: Vec<&'static str>,
}

/// Clause references backed by the world’s checked package.
pub(crate) struct ClauseView(Arc<CheckedPackage>);

impl Index<usize> for ClauseView {
    type Output = CheckedTemporalClause;

    fn index(&self, index: usize) -> &Self::Output {
        self.0.checked().temporal_clauses()[index].clause()
    }
}

/// A world: a checked unit, its provisioned snapshots and initial states.
pub(crate) type World = crate::shared_world::World<UnitExtra>;

impl World {
    /// The unit `text` over `domain`, started from the objects `starts`:
    /// each `(key, fields)`, the fields as snapshot values.
    pub(crate) fn new(domain: Domain, text: &str, starts: &[(&'static str, Json)]) -> Self {
        Self::new_with_mode(domain, text, starts, CheckMode::Linked)
    }

    /// [`Self::new`] checked under `mode`, for runtime undefinedness fixtures.
    pub(crate) fn new_with_mode(
        domain: Domain,
        text: &str,
        starts: &[(&'static str, Json)],
        mode: CheckMode,
    ) -> Self {
        let package = checked_with_mode(&domain, text, mode);
        let mut world = Self {
            package: Arc::clone(&package),
            documents: ModelDocuments::new(domain.document.clone()),
            initial: Vec::new(),
            extra: UnitExtra {
                unit: text.as_bytes().to_vec(),
                clauses: ClauseView(package),
                keys: starts.iter().map(|(key, _)| *key).collect(),
                domain,
            },
        };
        let reference = world.start("s0", starts);
        world.initial.push(reference);
        world
    }

    fn start(&mut self, name: &str, objects: &[(&str, Json)]) -> DocumentRef {
        let objects: Vec<Json> = objects
            .iter()
            .map(|(key, fields)| {
                json!({"key": key, "type": self.extra.domain.ident(self.extra.domain.object),
                    "fields": fields})
            })
            .collect();
        let population = json!({"population": self.extra.domain.ident(self.extra.domain.population),
            "complete": true, "objects": objects});
        self.documents
            .write(name, self.extra.domain.package, vec![population])
    }

    pub(crate) fn subject(&self) -> ModelSubject<'_> {
        ModelSubject {
            simulation: ModelSimulationRequest {
                input: fsl_eval::simulation::model::ModelCheckInput::source(&self.package),
                packages: &self.documents.packages,
                snapshots: &self.documents.snapshots,
                initial: self.initial.clone(),
                universes: vec![PopulationUniverse {
                    population: self.extra.domain.key(self.extra.domain.population),
                    keys: self
                        .extra
                        .keys
                        .iter()
                        .map(|key| (*key).to_owned())
                        .collect(),
                }],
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

    pub(crate) fn unlimited(&self) -> ModelSubject<'_> {
        self.subject()
    }

    /// The field `field` of the object `object` at `state`.
    pub(crate) fn field<'s>(
        &self,
        state: &'s ModelSimState,
        object: &str,
        field: &str,
    ) -> &'s Value {
        state.state().populations[&self.extra.domain.key(self.extra.domain.population)][object]
            .fields
            .get(
                &self
                    .extra
                    .domain
                    .key(&format!("{}/{field}", self.extra.domain.object)),
            )
            .unwrap_or_else(|| panic!("{object}.{field} is not set"))
    }

    pub(crate) fn integer(&self, state: &ModelSimState, object: &str, field: &str) -> i64 {
        match self.field(state, object, field) {
            Value::Integer(value) => fsl_eval::simulation::test_route::with_ctx(|ctx| {
                value
                    .to_decimal_text(ctx.bounds(), ctx.builder())
                    .expect("the small value fits")
                    .as_str()
                    .parse()
                    .expect("a small value")
            }),
            other => panic!("{object}.{field} is not an integer: {other:?}"),
        }
    }

    pub(crate) fn boolean(&self, state: &ModelSimState, object: &str, field: &str) -> bool {
        match self.field(state, object, field) {
            Value::Boolean(value) => *value,
            other => panic!("{object}.{field} is not a boolean: {other:?}"),
        }
    }
}

/// How one atom reads a state for a bound object's key.
pub(crate) type Read<'w> = Box<dyn Fn(&ModelSimState, &str) -> bool + 'w>;

/// Letters over a world: atom `i` of the clause (in clause-node order) is
/// read by `reads[i]` from the state and the bound object's key.
pub(crate) struct Atoms<'w> {
    pub(crate) atoms: Vec<filament_checked::model::temporal::FormulaNodeId>,
    pub(crate) reads: Vec<Read<'w>>,
}

impl<'w> Atoms<'w> {
    /// Letters for `world`'s first clause: instances are the universe's.
    pub(crate) fn new(world: &World, reads: Vec<Read<'w>>) -> Self {
        let automaton = translate(
            &world.extra.clauses[0],
            1 << 20,
            filament_exact::Cancel::new(),
        )
            .expect("the clause translates");
        assert_eq!(automaton.atoms().len(), reads.len(), "one read per atom");
        Self {
            atoms: automaton.atoms().to_vec(),
            reads,
        }
    }
}

impl ModelLetters for Atoms<'_> {
    crate::units::unguarded!();

    fn reads(
        &self,
        _atom: filament_checked::model::temporal::FormulaNodeId,
        _ctx: &EvalContext<'_>,
    ) -> crate::units::Reads {
        crate::units::unread()
    }

    fn atom(
        &self,
        atom: filament_checked::model::temporal::FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        let index = self
            .atoms
            .iter()
            .position(|known| *known == atom)
            .expect("the clause's own atom");
        Ok(if (self.reads[index])(state, &instance.key) {
            AtomReading::True
        } else {
            AtomReading::False
        })
    }
}

/// `object`'s snapshot fields for `ConfigVersion`: its version, no parent.
pub(crate) fn config_object(version: i64) -> Json {
    json!({"versionNumber": {"integer": version.to_string()},
        "parent": {"absent": {}}})
}

/// `Health`'s package (FR-126-AC-4): object `Health` (fields `healthy:
/// Bool`, `failures: Int[0, 1]`) in population `systems`, with operations
/// `fail` (modifies both) and `recover` (modifies `healthy`).
pub(crate) fn health() -> Domain {
    const PACKAGE: &str = "test/health";
    let ident = |suffix: &str| format!("ix://{PACKAGE}/{suffix}");
    let origin = |identity: &str| {
        json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
            "inputIdentities": [identity]}})
    };
    let multiplicity = json!({"lower": 1, "upper": 1, "ordered": false, "unique": true});
    let field = |name: &str, type_ref: &str| {
        let identity = ident(&format!("Health/{name}"));
        json!({
            "identity": identity, "name": name, "typeRef": type_ref,
            "presence": "required", "nullable": false, "defaultKind": "none",
            "multiplicity": multiplicity, "origin": origin(&identity),
        })
    };
    let operation = |name: &str, modifies: &[&str]| {
        let identity = ident(&format!("Health/{name}"));
        json!({
            "identity": identity, "name": name, "params": [], "pre": [], "post": [],
            "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
                "startLine": 1, "startColumn": 1}},
            "frame": {"modifies": modifies.iter()
                .map(|field| ident(&format!("Health/{field}"))).collect::<Vec<_>>(),
                "creates": [], "deletes": []},
        })
    };
    let level = {
        let identity = ident("Level");
        let constraint = |keyword: &str, value: &str| {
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
            "constraints": [constraint("min", "0"), constraint("max", "1")],
        })
    };
    let health = ident("Health");
    let population = ident("systems");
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
    let document = json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": ident("spec"), "version": "1.0.0", "dialect": "spec-bundle"},
        "package": {"identity": PACKAGE, "version": "1.0.0",
            "mappingVersions": [], "profileVersions": []},
        "occurrences": [], "extensions": [],
        "constructs": constructs,
        "types": [
            level,
            {
                "identity": health, "displayName": health,
                "kind": {"module": PACKAGE, "name": "object_type"}, "roles": [],
                "origin": origin(&health), "constraints": [], "extensions": [],
                "unknownPolicy": "reject", "supertypes": [],
                "fields": [
                    field("healthy", "ix://filament/native/Boolean"),
                    field("failures", &ident("Level")),
                ],
                "operations": [
                    operation("fail", &["healthy", "failures"]),
                    operation("recover", &["healthy"]),
                ],
                "relationships": [],
            },
        ],
        "populations": [{
            "identity": population, "displayName": population,
            "kind": {"module": PACKAGE, "name": "population"},
            "members": [health], "extent": "closed", "origin": origin(&population),
        }],
    });
    Domain {
        package: PACKAGE,
        population: "systems",
        object: "Health",
        document: document.to_string().into_bytes(),
    }
}
