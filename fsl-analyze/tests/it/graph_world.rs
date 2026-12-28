// SPDX-License-Identifier: AGPL-3.0-or-later
#![allow(
    dead_code,
    reason = "shared analyzer fixture support spans split integration test binaries"
)]
//! The state-graph tests' worlds: a one-type domain package whose fields are
//! bounded integers and whose operations take no parameter, a native unit
//! selecting it with a contract and state-graph claims, and the snapshots,
//! subjects and bindings a run reads.
//!
//! ADR-022 §7's worked examples are built here: §7.1's `ConfigVersion`
//! ([`config_version`]), §7.2's game ([`game`]), §7.3's job ([`job`]) and
//! FR-168-AC-9's `Fork` ([`fork_world`]); FR-168-AC-10's `Ladder`
//! ([`ladder_world`]) and `Detour` ([`detour_world`]).

use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_exact::{ObjectId, ObjectReference, Value};
use filament_semantic_value::checking::CheckingLimits;
use fsl_analyze::model_check::{StateGraphItem, StateGraphRequest};
use fsl_eval::model_subject::{ModelInstance, ModelSubject};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimState, ModelSimulationRequest, PopulationUniverse,
};
use fsl_foundation::BackendId;
use fsl_package::CheckedPackage;
use fsl_replay::{
    GraphEvidence, GraphEvidenceEnvelope, GraphReplayResult, ModelCheckLimits, ModelPath,
    ModelTraceSubject, ReplayLimits, ReplayRefusal, ReplayRequestWire, ReplayResult, ReplaySource,
    RequestTargetWire, StateEnvironment, WitnessPath, WitnessSource,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};

use fsl_semantics::check::admit_integer_division;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::meaning;
use fsl_semantics::model::observation::{
    declared_type_universe_for, DocumentRef, ObservationLimits,
};
use fsl_semantics::value::DefinitionRole;
use serde_json::{json, Value as Json};

use crate::counter::UNLIMITED;
use crate::shared_world::{self, ModelDocuments, OperationClauses, UnitSource};

/// An integer field `name`: `Int[low, high]`, or the unbounded native
/// `Integer` for `None`.
pub(crate) struct Field {
    pub(crate) name: &'static str,
    pub(crate) range: Option<(i64, i64)>,
    pub(crate) boolean: bool,
}

/// One parameterless operation and the fields of its receiver its frame
/// modifies.
pub(crate) struct Operation {
    pub(crate) name: &'static str,
    pub(crate) modifies: &'static [&'static str],
}

/// A one-type domain package.
pub(crate) struct Model {
    /// The package identity.
    pub(crate) package: &'static str,
    /// The model alias the unit selects it as.
    pub(crate) alias: &'static str,
    /// The object type.
    pub(crate) object: &'static str,
    /// The population of the type.
    pub(crate) population: &'static str,
    /// Whether the population is declared symmetric.
    pub(crate) symmetric: bool,
    pub(crate) fields: Vec<Field>,
    pub(crate) operations: Vec<Operation>,
}

impl Model {
    fn ident(&self, suffix: &str) -> String {
        format!("ix://{}/{suffix}", self.package)
    }

    fn key(&self, suffix: &str) -> DeclarationKey {
        DeclarationKey {
            package: self.package.to_owned(),
            node: self.ident(suffix),
        }
    }

    fn origin(identity: &str) -> Json {
        json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
            "inputIdentities": [identity]}})
    }

    fn wire_type(&self, identity: &str, kind: &str, extra: Json) -> Json {
        let mut node = json!({
            "identity": identity, "displayName": identity,
            "kind": {"module": self.package, "name": kind}, "roles": [],
            "origin": Self::origin(identity), "constraints": [], "extensions": [],
            "unknownPolicy": "reject",
        });
        for (name, value) in extra.as_object().expect("extra members") {
            node[name] = value.clone();
        }
        node
    }

    fn range(&self, field: &Field, low: i64, high: i64) -> Json {
        let identity = self.ident(&format!("{}Range", field.name));
        let constraint = |keyword: &str, value: String| {
            json!({
                "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
                "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
                "diagnosticCode": format!("bound.{keyword}"), "origin": Self::origin(&identity),
            })
        };
        self.wire_type(
            &identity,
            "value_type",
            json!({"scalar": "integer", "constraints": [
                constraint("min", low.to_string()),
                constraint("max", high.to_string()),
            ]}),
        )
    }

    fn operation(&self, operation: &Operation) -> Json {
        let identity = self.ident(&format!("{}/{}", self.object, operation.name));
        let modifies: Vec<String> = operation
            .modifies
            .iter()
            .map(|field| self.ident(&format!("{}/{field}", self.object)))
            .collect();
        json!({
            "identity": identity, "name": operation.name, "params": [], "pre": [], "post": [],
            "origin": {"source": {"sourceIdentity": self.ident("spec"), "path": "spec.fspec",
                "startLine": 1, "startColumn": 1}},
            "frame": {"modifies": [], "modifies_receiver": modifies, "creates": [],
                "deletes": []},
        })
    }

    /// The domain package document.
    pub(crate) fn document(&self) -> Vec<u8> {
        // The schema refuses a construct no type is of.
        let ranged = self.fields.iter().any(|field| field.range.is_some());
        let constructs: Vec<Json> = [
            ("object_type", meaning::OBJECT_TYPE),
            ("population", meaning::POPULATION),
            ("value_type", meaning::VALUE_TYPE),
        ]
        .into_iter()
        .filter(|(name, _)| ranged || *name != "value_type")
        .map(|(name, meaning)| {
            json!({"kind": {"module": self.package, "name": name}, "moduleVersion": "1.0.0",
                "construct": {"identity": "none", "shape": "record", "members": {},
                    "meaning": meaning}})
        })
        .collect();
        let object = self.ident(self.object);
        let fields: Vec<Json> = self
            .fields
            .iter()
            .map(|field| {
                let identity = self.ident(&format!("{}/{}", self.object, field.name));
                json!({
                    "identity": identity, "name": field.name,
                    "typeRef": if field.boolean {
                        "ix://filament/native/Boolean".to_owned()
                    } else {
                        match field.range {
                            Some(_) => self.ident(&format!("{}Range", field.name)),
                            None => "ix://filament/native/Integer".to_owned(),
                        }
                    },
                    "presence": "required", "nullable": false, "defaultKind": "none",
                    "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                    "origin": Self::origin(&identity),
                })
            })
            .collect();
        let operations: Vec<Json> = self
            .operations
            .iter()
            .map(|operation| self.operation(operation))
            .collect();
        let mut types: Vec<Json> = self
            .fields
            .iter()
            .filter_map(|field| field.range.map(|(low, high)| self.range(field, low, high)))
            .collect();
        types.push(self.wire_type(
            &object,
            "object_type",
            json!({"supertypes": [], "fields": fields, "operations": operations,
                "relationships": []}),
        ));
        let population = self.ident(self.population);
        json!({
            "contractVersion": "2.0.0",
            "canonicalization": {"algorithm": "rfc8785-v1"},
            "source": {"identity": self.ident("spec"), "version": "1.0.0",
                "dialect": "spec-bundle"},
            "package": {"identity": self.package, "version": "1.0.0",
                "mappingVersions": [], "profileVersions": []},
            "occurrences": [], "extensions": [],
            "constructs": constructs,
            "types": types,
            "populations": [{
                "identity": population, "displayName": population,
                "kind": {"module": self.package, "name": "population"},
                "members": [object], "extent": "closed", "origin": Self::origin(&population),
            "symmetric": self.symmetric,
            }],
        })
        .to_string()
        .into_bytes()
    }
}

/// One object of a snapshot: its key and its `(field, value)` pairs.
pub(crate) type Object<'a> = (&'a str, &'a [(&'a str, i64)]);

/// What this file holds next to the shared world.
pub(crate) struct GraphExtra {
    pub(crate) model: Model,
    cancel: filament_exact::Cancel,
    source: Vec<u8>,
    replay_storage: std::cell::RefCell<Vec<filament_exact::StorageLease>>,
}

/// A checked world: the model, its package with `body`'s contract and
/// claims, and the provisioned documents and initial snapshots.
pub(crate) type World = crate::shared_world::World<GraphExtra>;

/// The original replay limits for one evidence read.
pub(crate) struct GraphReplayControls {
    pub(crate) limits: ReplayLimits,
}

impl World {
    /// The world of `model` with `body` after the unit header, and one
    /// initial snapshot per entry of `starts`, each `(key, [(field,
    /// value)])` per object.
    pub(crate) fn new(model: Model, body: &str, starts: &[&[Object<'_>]]) -> Self {
        Self::with_profiles(model, "", body, starts)
    }

    /// A world for fixtures whose function bodies deliberately retain
    /// runtime definedness or range refusals while clauses remain linked.
    pub(crate) fn kernel(model: Model, body: &str, starts: &[&[Object<'_>]]) -> Self {
        Self::build(model, DIVISION_PROFILE, body, starts, CheckMode::Kernel)
    }

    /// As [`Self::new`], with `profiles` (header `profile` lines) after the
    /// value profile.
    pub(crate) fn with_profiles(
        model: Model,
        profiles: &str,
        body: &str,
        starts: &[&[Object<'_>]],
    ) -> Self {
        Self::build(model, profiles, body, starts, CheckMode::Linked)
    }

    /// Check function bodies under Kernel (FR-495-AC-3), while every
    /// declared clause and state-graph predicate retains Linked checking.
    fn build(
        model: Model,
        profiles: &str,
        body: &str,
        starts: &[&[Object<'_>]],
        mode: CheckMode,
    ) -> Self {
        let document = model.document();
        Self::from_model_document(model, document, profiles, body, starts, mode)
    }

    pub(crate) fn from_model_document(
        model: Model,
        document: Vec<u8>,
        profiles: &str,
        body: &str,
        starts: &[&[Object<'_>]],
        mode: CheckMode,
    ) -> Self {
        let packages = fsl_model_intake::package_input(
            [document.as_slice()],
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap();
        let text = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n{profiles}\
             model {} = \"{}\";\n{body}",
            model.alias, model.package
        );
        let mut declarations = shared_world::declarations(
            &text,
            &UnitSource {
                authority: "agent-ix",
                identity: "graph",
                path: "graph.native",
            },
            "package",
            &packages,
            OperationClauses::Parsed,
            Vec::new(),
        )
        .expect("the unit assembles");
        // `div` reads truncating integer division.
        declarations.integer_division = Some(
            admit_integer_division(
                &[DefinitionRole::IntegerDivisionTruncating.reference()],
                None,
            )
            .expect("the division profile admits"),
        );
        let cancel = filament_exact::Cancel::new();
        let mut owner =
            fsl_package::UseEmissionBudget::new(fsl_package::EmitLimits::fixture(), &cancel);
        let graph = owner
            .check_source(
                declarations,
                mode,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
                false,
            )
            .unwrap_or_else(|refusal| panic!("{body}: the unit checks: {refusal:?}"));
        let package =
            fsl_package::link_prepared(graph, owner).expect("the original source-use owner links");
        let mut world = Self {
            package: std::sync::Arc::new(package),
            documents: ModelDocuments {
                document,
                packages,
                snapshots: BTreeMap::new(),
            },
            initial: Vec::new(),
            extra: GraphExtra {
                model,
                cancel,
                source: text.into_bytes(),
                replay_storage: std::cell::RefCell::new(Vec::new()),
            },
        };
        world.initial = starts
            .iter()
            .enumerate()
            .map(|(index, objects)| world.start(&format!("s{index}"), objects))
            .collect();
        world
    }

    fn start(&mut self, name: &str, objects: &[Object<'_>]) -> DocumentRef {
        let object_type = self.extra.model.ident(self.extra.model.object);
        let objects: Vec<Json> = objects
            .iter()
            .map(|(key, fields)| {
                let fields: serde_json::Map<String, Json> = fields
                    .iter()
                    .map(|(field, value)| {
                        let is_boolean = self
                            .extra
                            .model
                            .fields
                            .iter()
                            .any(|candidate| candidate.name == *field && candidate.boolean);
                        let value = if is_boolean {
                            json!({"boolean": *value != 0})
                        } else {
                            json!({"integer": value.to_string()})
                        };
                        ((*field).to_owned(), value)
                    })
                    .collect();
                json!({"key": key, "type": object_type, "fields": fields})
            })
            .collect();
        let population = json!({"population": self.extra.model.ident(self.extra.model.population),
            "complete": true, "objects": objects});
        self.documents
            .write(name, self.extra.model.package, vec![population])
    }

    /// Add a one-object initial snapshot with already typed field values.
    pub(crate) fn add_typed_start(&mut self, key: &str, fields: Json) {
        let population = json!({
            "population": self.extra.model.ident(self.extra.model.population),
            "complete": true,
            "objects": [{ "key": key, "type": self.extra.model.ident(self.extra.model.object), "fields": fields }],
        });
        self.add_initial_populations(vec![population]);
    }

    /// Add a snapshot whose explicit populations can include empty extents.
    pub(crate) fn add_initial_populations(&mut self, populations: Vec<Json>) {
        let name = format!("s{}", self.initial.len());
        self.initial.push(
            self.documents
                .write(&name, self.extra.model.package, populations),
        );
    }

    /// The binding `analyze` takes over this world's subject, with the
    /// universe `keys` of its population.
    pub(crate) fn binding(&self, keys: &[&str]) -> fsl_analyze::analyze::SubjectBinding<'_> {
        fsl_analyze::analyze::SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &self.documents.packages,
            snapshots: &self.documents.snapshots,
            initial: self.initial.clone(),
            universes: vec![PopulationUniverse {
                population: self.extra.model.key(self.extra.model.population),
                keys: keys.iter().map(|key| (*key).to_owned()).collect(),
            }],
        }
    }

    /// The subject over the world's initial snapshots with universe `keys`.
    pub(crate) fn subject(&self, keys: &[&str]) -> ModelSubject<'_> {
        ModelSubject {
            simulation: ModelSimulationRequest {
                input: fsl_eval::simulation::model::ModelCheckInput::source(&self.package)
                    .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler)),
                packages: &self.documents.packages,
                snapshots: &self.documents.snapshots,
                initial: self.initial.clone(),
                universes: vec![PopulationUniverse {
                    population: self.extra.model.key(self.extra.model.population),
                    keys: keys.iter().map(|key| (*key).to_owned()).collect(),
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

    pub(crate) fn packages(&self) -> &fsl_semantics::model::intake::ModelPackageInput {
        &self.documents.packages
    }

    /// The original unit bytes keyed by the package graph's declared source.
    pub(crate) fn source_provision(&self) -> fsl_analyze::analyze::SourceProvision {
        fsl_analyze::analyze::SourceProvision::single(
            self.package.checker_record().source(),
            &self.extra.source,
        )
    }

    pub(crate) fn source_bytes(&self) -> &[u8] {
        &self.extra.source
    }

    pub(crate) fn document_bytes(&self) -> &[u8] {
        &self.documents.document
    }

    pub(crate) fn snapshot_bytes(
        &self,
    ) -> impl Iterator<Item = (&fsl_semantics::model::observation::DocumentRef, &Vec<u8>)> {
        self.documents.snapshots.iter()
    }

    pub(crate) fn model_trace_subject(&self, keys: &[&str]) -> fsl_replay::ModelTraceSubject {
        fsl_replay::ModelTraceSubject {
            timed: None,
            initial: self.initial.clone(),
            universes: vec![PopulationUniverse {
                population: self.extra.model.key(self.extra.model.population),
                keys: keys.iter().map(|key| (*key).to_owned()).collect(),
            }],
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            stutter_closure: false,
        }
    }

    /// Recompile and replay one state-graph witness through FR-170.
    pub(crate) fn replay_witness(
        &self,
        claim: &CheckedStateGraphClaim,
        over: Option<ModelInstance>,
        path: ModelPath,
        source: WitnessSource,
        keys: &[&str],
    ) -> GraphReplayResult {
        self.replay_evidence(
            claim,
            GraphEvidence::Witness {
                paths: vec![(WitnessPath::Path(path), source)],
                over: over.into_iter().collect(),
            },
            keys,
            ReplayLimits::default(),
        )
        .unwrap_or_else(|refusal| std::panic::panic_any(refusal))
    }

    /// Recompile and replay returned graph evidence, preserving typed refusals
    /// and caller-selected replay limits for adverse evidence cases.
    pub(crate) fn replay_evidence(
        &self,
        claim: &CheckedStateGraphClaim,
        evidence: GraphEvidence,
        keys: &[&str],
        limits: ReplayLimits,
    ) -> Result<GraphReplayResult, ReplayRefusal> {
        let document = crate::fixture_ids::evidence_document(
            &self.package,
            self.subject(keys).simulation,
            claim,
            &evidence,
        );
        self.replay_document(claim, document, keys, limits)
    }

    /// Raw evidence and original source data for checker-owned settlement replay.
    pub(crate) fn replay_data(
        &self,
        claim: &CheckedStateGraphClaim,
        evidence: &GraphEvidence,
        keys: &[&str],
        limits: ReplayLimits,
    ) -> Result<fsl_replay::GraphReplayData<'static>, ReplayRefusal> {
        self.replay_data_for_subject(claim, evidence, &self.subject(keys), limits)
    }

    fn replay_data_for_subject(
        &self,
        claim: &CheckedStateGraphClaim,
        evidence: &GraphEvidence,
        subject: &ModelSubject<'_>,
        limits: ReplayLimits,
    ) -> Result<fsl_replay::GraphReplayData<'static>, ReplayRefusal> {
        let occurrence = claim.occurrence().expect("the original checked claim");
        let document = crate::fixture_ids::evidence_document(
            &self.package,
            subject.simulation.clone(),
            claim,
            evidence,
        );
        let source = self.package.checker_record().source();
        let root = crate::route::TestRoot::new();
        let (mut original_bytes, lease) = fsl_analyze::analyze::copy_replay_documents(
            std::iter::once(self.extra.source.as_slice()),
            &root.exec(),
        )?;
        self.extra.replay_storage.borrow_mut().push(lease);
        let bytes = original_bytes.pop().expect("one original source document");
        Ok(fsl_replay::GraphReplayData {
            expected_over: None,
            envelope: GraphEvidenceEnvelope::new(
                crate::fixture_ids::obligation_identity(),
                fsl_route::deadlock::ItemObligation {
                    subject: fsl_replay::SubjectIdentity::of(
                        subject,
                        fixture_bounds(),
                        fixture_storage(),
                    )
                    .unwrap_or_else(|stop| std::panic::panic_any(stop)),
                    kind: fsl_route::deadlock::ObligationKind::StateGraphAuthored(
                        occurrence.clone(),
                    ),
                    reductions: Default::default(),
                },
                occurrence.clone(),
                occurrence.node().clone(),
                Vec::new(),
                UNLIMITED,
                Vec::new(),
                BackendId::new("fsl-en-1"),
                document,
            ),
            route: fsl_replay::TraceReplayRoute::Source {
                bytes: vec![(
                    source.authority().to_owned(),
                    source.identity().to_owned(),
                    bytes,
                )],
                dependencies: Vec::new(),
                emission_selections: Ok(self.temporal_clock_selections()),
            },
            limits,
            stage_limits: BTreeMap::new(),
        })
    }

    /// Run the native engine and pass only its raw evidence to independent
    /// settlement, retaining the original subject, clocks and resource owner.
    #[expect(
        clippy::result_large_err,
        reason = "FR-169-AC-8 and FSpec-FR-331-AC-87 require the original graph evidence instance and stop to return without allocation on denial; preserve StateGraphPipelineRefusal's inline original-instance transport."
    )]
    pub(crate) fn settle_requested_graph(
        &self,
        request: StateGraphRequest<'_>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
        cancel: &filament_exact::Cancel,
    ) -> Result<
        fsl_analyze::model_check::SettledStateGraphRun,
        fsl_analyze::model_check::StateGraphPipelineRefusal<fsl_replay::ModelCheckSettlementError>,
    > {
        let selected = fsl_replay::checked_subject(
            &request.subject.simulation,
            request
                .subject
                .proof_bounds
                .iter()
                .map(FixtureCheckedCopy::fixture_copy)
                .collect(),
        )
        .expect("the original source owner");
        let simulation = request.subject.simulation.clone();
        let proof_bounds = request
            .subject
            .proof_bounds
            .iter()
            .map(FixtureCheckedCopy::fixture_copy)
            .collect::<Vec<_>>();
        let claims = request
            .items
            .iter()
            .map(|item| item.claim)
            .collect::<Vec<_>>();
        let clocks = request.temporal_clock_selections.to_vec();
        let mut method = fsl_replay::StateGraphMethod {
            limits: request.limits,
            max_depth: request
                .max_depth
                .map(u64::try_from)
                .transpose()
                .map_err(|_| {
                    fsl_analyze::model_check::StateGraphPipelineRefusal::HorizonOutOfRange
                })?,
            seed: fsl_replay::DEFAULT_WITNESS_SEED,
            state_constraint: request.reductions.constraint.is_some(),
        };
        let root = crate::route::TestRoot::with_cancel(cancel);
        let mut exec = root.exec();
        let run = fsl_analyze::model_check::check_state_graph(request, &mut exec)?;
        method.seed = run.seed;
        let mut replay = Vec::new();
        for (claim, instances) in claims.iter().zip(&run.items) {
            let mut rows = Vec::new();
            for instance in instances {
                let over = instance
                    .over
                    .as_ref()
                    .map(|reference| ModelInstance {
                        population: simulation.universes[0].population.clone(),
                        key: reference.object().as_str().to_owned(),
                    })
                    .into_iter()
                    .collect();
                let evidence = match &instance.outcome {
                    fsl_replay::StateGraphOutcome::Witnessed { paths, .. }
                    | fsl_replay::StateGraphOutcome::WitnessedUnchecked { paths, .. }
                    | fsl_replay::StateGraphOutcome::HoldsReduced {
                        witnesses: Some(paths),
                        ..
                    } => Some(GraphEvidence::Witness {
                        paths: paths
                            .iter()
                            .map(|path| {
                                (
                                    WitnessPath::Path(
                                        path.path
                                            .copy_within(fixture_bounds(), fixture_storage())
                                            .unwrap_or_else(|stop| std::panic::panic_any(stop)),
                                    ),
                                    path.source.clone(),
                                )
                            })
                            .collect(),
                        over,
                    }),
                    fsl_replay::StateGraphOutcome::Trapped { stem } => Some(GraphEvidence::Trap {
                        stem: stem
                            .copy_within(fixture_bounds(), fixture_storage())
                            .unwrap_or_else(|stop| std::panic::panic_any(stop)),
                        closure: fsl_replay::TrapClosure::StateGraph,
                        over,
                    }),
                    fsl_replay::StateGraphOutcome::PathPair {
                        stem,
                        first,
                        second,
                    } => Some(GraphEvidence::PathPair {
                        stem: stem
                            .copy_within(fixture_bounds(), fixture_storage())
                            .unwrap_or_else(|stop| std::panic::panic_any(stop)),
                        first: first
                            .iter()
                            .map(|step| {
                                step.copy_within(fixture_bounds(), fixture_storage())
                                    .unwrap_or_else(|stop| std::panic::panic_any(stop))
                            })
                            .collect(),
                        second: second
                            .iter()
                            .map(|step| {
                                step.copy_within(fixture_bounds(), fixture_storage())
                                    .unwrap_or_else(|stop| std::panic::panic_any(stop))
                            })
                            .collect(),
                        over,
                    }),
                    fsl_replay::StateGraphOutcome::Undefined { stem, undefined } => {
                        Some(GraphEvidence::Undefined {
                            stem: stem
                                .copy_within(fixture_bounds(), fixture_storage())
                                .unwrap_or_else(|stop| std::panic::panic_any(stop)),
                            undefined: undefined.clone(),
                            over,
                        })
                    }
                    _ => None,
                };
                rows.push(match evidence {
                    Some(evidence) => self.replay_data_for_subject(
                        claim,
                        &evidence,
                        &ModelSubject {
                            simulation: simulation.clone(),
                            proof_bounds: proof_bounds
                                .iter()
                                .map(FixtureCheckedCopy::fixture_copy)
                                .collect(),
                        },
                        ReplayLimits::default(),
                    ),
                    None => Err(ReplayRefusal::Fault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "test",
                            "no-graph-evidence",
                        ),
                    )),
                });
            }
            replay.push(rows);
        }
        fsl_analyze::model_check::settle_state_graph_run(
            run,
            fsl_analyze::model_check::GraphRunSettlementRequest {
                method,
                subject: selected,
                claims,
                clocks,
                replay,
            },
            owner,
            &mut exec,
            None,
        )
    }

    /// Recompile and replay the evidence document `document` as written, so
    /// a test can hand the reader bytes no writer produced.
    pub(crate) fn replay_document(
        &self,
        claim: &CheckedStateGraphClaim,
        document: Vec<u8>,
        keys: &[&str],
        limits: ReplayLimits,
    ) -> Result<GraphReplayResult, ReplayRefusal> {
        let occurrence = claim
            .occurrence()
            .expect("a checked claim has an occurrence");
        self.replay_envelope(
            occurrence,
            fsl_route::deadlock::ObligationKind::StateGraphAuthored(occurrence.clone()),
            keys,
            document,
            keys,
            GraphReplayControls { limits },
        )
    }

    /// The temporal clock selections the package's emission is read under.
    fn temporal_clock_selections(&self) -> Vec<fsl_package::TemporalClockSelection> {
        let mut selections = crate::fill::tcb_01_event_position_selection(&self.package);
        let graph = self.package.checker_record();
        for (hyper, facts) in graph
            .checked()
            .hyper_clauses()
            .iter()
            .zip(graph.hyper_clause_facts())
        {
            // FR-640: a hyper clause is configured per quantified trace.
            for quantifier in hyper.quantifiers() {
                let mut selection = fsl_package::temporal_clock_selection(
                    self.package.checker_record().source().clone(),
                    facts.span(),
                    fsl_package::ClockConfiguration::EventPosition {
                        sequence_authority: "test-hyper-events".into(),
                    },
                );
                selection.trace = Some(quantifier.variable().into());
                selections.push(selection);
            }
        }
        selections
    }

    /// Recompile and replay `document` in an envelope that names `occurrence`
    /// with the obligation `kind` and the subject over `identity_keys`, while
    /// the replayed subject is over `keys`.
    pub(crate) fn replay_envelope(
        &self,
        occurrence: &filament_semantic_value::provenance::OccurrenceKey,
        kind: fsl_route::deadlock::ObligationKind,
        identity_keys: &[&str],
        document: Vec<u8>,
        keys: &[&str],
        controls: GraphReplayControls,
    ) -> Result<GraphReplayResult, ReplayRefusal> {
        let GraphReplayControls { limits } = controls;
        let original_source = self.package.checker_record().source();
        let root = crate::route::TestRoot::new();
        let (mut source_documents, source_lease) = fsl_analyze::analyze::copy_replay_documents(
            std::iter::once(self.extra.source.as_slice()),
            &root.exec(),
        )?;
        let source_bytes = source_documents
            .pop()
            .expect("one original source document");
        let (documents, document_lease) = fsl_analyze::analyze::copy_replay_documents(
            std::iter::once(self.documents.document.as_slice())
                .chain(self.documents.snapshots.values().map(Vec::as_slice)),
            &root.exec(),
        )?;
        self.extra
            .replay_storage
            .borrow_mut()
            .extend([source_lease, document_lease]);
        let byte_provision = vec![(
            original_source.authority().to_owned(),
            original_source.identity().to_owned(),
            source_bytes,
        )];
        let obligation = crate::fixture_ids::obligation_identity();
        let envelope = GraphEvidenceEnvelope::new(
            obligation.clone(),
            fsl_route::deadlock::ItemObligation {
                subject: fsl_replay::SubjectIdentity::of(
                    &self.subject(identity_keys),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("fixture identity fits"),
                kind,
                reductions: Default::default(),
            },
            occurrence.clone(),
            occurrence.node().clone(),
            Vec::new(),
            UNLIMITED,
            Vec::new(),
            BackendId::new("fsl-en-1"),
            document,
        );
        let temporal_clock_selections = self.temporal_clock_selections();
        let emission = fsl_package::emit(
            &self.package,
            &fsl_package::EmitRequest {
                temporal_selections: Some(&temporal_clock_selections),
                ..fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
            }
            .through_original_operation(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        let package_provision = fsl_package::provide_package(
            &self.package,
            &temporal_clock_selections,
            fsl_package::EmitLimits::fixture(),
            &self.extra.cancel,
        )
        .unwrap_or_else(|refusal| std::panic::panic_any(refusal));
        match &package_provision.emission {
            fsl_package_base::AnalysisEmission::Complete(_) => {}
            fsl_package_base::AnalysisEmission::GraphOnly { refusal, .. }
            | fsl_package_base::AnalysisEmission::Refused(refusal) => {
                panic!("the fixture root package emits completely: {refusal:?}")
            }
        }
        let wire = ReplayRequestWire {
            certificate: None,
            package: fsl_replay::ReplayPackage::read(
                emission.package().bytes(),
                limits.input_bytes,
            )
            .unwrap_or_else(|refusal| std::panic::panic_any(refusal)),
            profile_selections: Vec::new(),
            dependencies: Vec::new(),
            replay_target: RequestTargetWire::default(),
            source: std::sync::Arc::new(ReplaySource::ModelGraph(Box::new(envelope))),
            invocation: None,
            observation: None,
            source_invocation: None,
            obligation_identity: obligation,
            backend: "fsl-en-1".to_owned(),
            state_environment: StateEnvironment::new(Vec::new()),
            value_limits: UNLIMITED,
            stage_limits: BTreeMap::new(),
            supplied_limits: None,
            object_environment: None,
            declared_domains: Vec::new(),
            byte_provision,
            documents,
        };
        let subject = ModelTraceSubject {
            timed: None,
            initial: self.initial.clone(),
            universes: vec![PopulationUniverse {
                population: self.extra.model.key(self.extra.model.population),
                keys: keys.iter().map(|key| (*key).to_owned()).collect(),
            }],
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            stutter_closure: false,
        };
        let packages = fsl_model_intake::package_input_from_documents(
            wire.documents.iter().map(Vec::as_slice),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("model documents admit");
        let native = self.subject(keys);
        let reference_budget = native
            .simulation
            .input
            .reference_budget()
            .map(|(ledger, identity)| (std::sync::Arc::clone(ledger), identity));
        let identity = fsl_replay::ModelCheckLimits::default().identity;
        let ReplayResult::ModelGraph(replayed) =
            fsl_replay::replay_model_graph_with_temporal_selections(
                wire,
                fsl_replay::GraphSourceReplayEvidence {
                    packages: &packages,
                    subject: &subject,
                    provision: &package_provision,
                    expected: None,
                },
                &temporal_clock_selections,
                reference_budget,
                identity,
                limits,
                fixture_bounds().cancel(),
            )?
        else {
            panic!("state-graph replay returns its typed result arm")
        };
        Ok(replayed)
    }

    /// The reference of the object `key` of the world's type.
    pub(crate) fn reference(&self, key: &str) -> ObjectReference {
        let (effective, universe) = declared_type_universe_for(
            self.package.checked().model_selections(),
            &self.documents.packages,
            ModelNormalizationLimits::default(),
            &self.extra.model.key(self.extra.model.object),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the universe derives")
        .expect("the type is declared");
        ObjectReference::construct(
            universe,
            effective,
            ObjectId::construct(key.to_owned(), fixture_bounds(), fixture_storage())
                .expect("an id"),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the reference fits")
    }

    /// The checked claim `name`.
    pub(crate) fn claim(&self, name: &str) -> &CheckedStateGraphClaim {
        self.package
            .checked()
            .state_graph_claims()
            .iter()
            .find(|claim| claim.name() == name)
            .unwrap_or_else(|| panic!("`{name}` checked"))
    }

    /// The item `name`; its instances are the subject's universe keys.
    pub(crate) fn item(&self, name: &str) -> StateGraphItem<'_> {
        StateGraphItem::new(self.claim(name))
    }

    /// A request over universe `keys` for `items`, with no deadlock item, no
    /// horizon, `limits` and no seed.
    pub(crate) fn request<'w>(
        &'w self,
        keys: &[&str],
        items: Vec<StateGraphItem<'w>>,
        limits: ModelCheckLimits,
    ) -> StateGraphRequest<'w> {
        StateGraphRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            subject: self.subject(keys),
            temporal_clock_selections: crate::fill::tcb_01_event_position_selection(&self.package),
            items,
            reductions: Default::default(),
            deadlock_freedom: false,
            max_depth: None,
            limits,
            workers: 1,
            seed: None,
            retained: None,
        }
    }

    /// The value of `field` of the object `key` at `state`.
    pub(crate) fn value(&self, state: &ModelSimState, key: &str, field: &str) -> i64 {
        match state.state().populations[&self.extra.model.key(self.extra.model.population)][key]
            .fields
            .get(
                &self
                    .extra
                    .model
                    .key(&format!("{}/{field}", self.extra.model.object)),
            )
            .map(AsRef::as_ref)
        {
            Some(Value::Integer(value)) => {
                value.fixture_to_string().parse().expect("a small value")
            }
            other => panic!("{key}.{field} is not an integer: {other:?}"),
        }
    }

    /// The Boolean value of `field` on `key` at `state`.
    pub(crate) fn boolean(&self, state: &ModelSimState, key: &str, field: &str) -> bool {
        match state.state().populations[&self.extra.model.key(self.extra.model.population)][key]
            .fields
            .get(
                &self
                    .extra
                    .model
                    .key(&format!("{}/{field}", self.extra.model.object)),
            )
            .map(AsRef::as_ref)
        {
            Some(Value::Boolean(value)) => *value,
            other => panic!("{key}.{field} is not a Boolean: {other:?}"),
        }
    }
}

/// ADR-022 §7.1's `ConfigVersion`: `attemptUpdate` advances `versionNumber`
/// modulo 3. The field's domain is `Int[0, 3]`: the post clause keeps every
/// reachable value in `{0, 1, 2}`, so the reachable graph is §7.1's.
pub(crate) fn config_version() -> Model {
    Model {
        package: "test/config",
        alias: "Config",
        object: "ConfigVersion",
        population: "config_history",
        symmetric: false,
        fields: vec![Field {
            name: "versionNumber",
            range: Some((0, 3)),
            boolean: false,
        }],
        operations: vec![Operation {
            name: "attemptUpdate",
            modifies: &["versionNumber"],
        }],
    }
}

pub(crate) fn symmetric_config_version() -> Model {
    Model {
        symmetric: true,
        ..config_version()
    }
}

/// §7.1's contract.
pub(crate) const CONFIG_CONTRACT: &str =
    "post Advance using v on Config::ConfigVersion::attemptUpdate { \
     (pre(self.versionNumber) < 2 and self.versionNumber = pre(self.versionNumber) + 1) or \
     (pre(self.versionNumber) = 2 and self.versionNumber = 0) }\n";

/// §7.1's claims.
pub(crate) const REACHES_TWO: &str =
    "possible ReachesTwo using v over (c: Config::ConfigVersion) { c.versionNumber = 2 }\n";

/// A state-graph claim and configured temporal clause in the same package.
pub(crate) fn temporal_config_world() -> World {
    let profile = "profile t = \"filament.temporal.event-position.false-extension/v1\";\n";
    let temporal = "temporal TemporalProgress using t over (c: Config::ConfigVersion) \
                    clock \"model-steps\" on origin { eventually[0,2] holds(true) }\n";
    let hyper = "hyper HyperProgress using t over behaviours (c: Config::ConfigVersion) \
                 exists trace a of Config { always [0, 2] holds(true) }\n";
    let body = format!("{CONFIG_CONTRACT}{REACHES_TWO}{temporal}{hyper}");
    let objects: [Object<'_>; 1] = [("a", &[("versionNumber", 0)])];
    World::with_profiles(config_version(), profile, &body, &[&objects])
}

pub(crate) const REACHES_THREE: &str =
    "possible ReachesThree using v over (c: Config::ConfigVersion) { c.versionNumber = 3 }\n";
/// FR-166-AC-5's and FR-168-AC-5's target with no value at `versionNumber`
/// 2. Use [`config_kernel_world`] to check its called division body.
pub(crate) const DIVIDES: &str = "possible Divides using v over (c: Config::ConfigVersion) { \
     quotient(2 - c.versionNumber) = 2 }\n";

/// The runtime division fixture's function body defers its nonzero
/// obligation to the Kernel; its calling predicates remain Linked.
const QUOTIENT: &str =
    "function quotient using v(divisor: Integer): Integer pure { 2 div divisor }\n";

/// As [`config_world`], with [`QUOTIENT`] checked under Kernel.
pub(crate) fn config_kernel_world(claims: &str, starts: &[(i64, i64)]) -> World {
    let starts: Vec<Vec<i64>> = starts.iter().map(|(a, b)| vec![*a, *b]).collect();
    config_kernel_world_over("", claims, &["a", "b"], &starts)
}

/// As [`config_world_over`], with [`QUOTIENT`] checked under Kernel.
pub(crate) fn config_kernel_world_over(
    extra: &str,
    claims: &str,
    keys: &[&str],
    starts: &[Vec<i64>],
) -> World {
    config_world_over_model_mode(
        config_version(),
        "",
        extra,
        &format!("{QUOTIENT}{claims}"),
        keys,
        starts,
        CheckMode::Kernel,
    )
}

/// The header line by which a unit selects the integer-division law itself,
/// so that replay recompiles it from its source.
const DIVISION_PROFILE: &str = "profile d = \"filament.value.integer-division.truncating/v1\";\n";

/// As [`config_kernel_world_over`], in a unit with [`DIVISION_PROFILE`].
pub(crate) fn config_replayable_kernel_world(
    extra: &str,
    claims: &str,
    keys: &[&str],
    starts: &[Vec<i64>],
) -> World {
    config_world_over_model_mode(
        config_version(),
        DIVISION_PROFILE,
        extra,
        &format!("{QUOTIENT}{claims}"),
        keys,
        starts,
        CheckMode::Kernel,
    )
}

/// One counter `c`, initially 0, over `Int[0, 3]` with `inc` below 3,
/// checked under Kernel in a unit with [`DIVISION_PROFILE`]: `aliases` (more
/// `model` lines for the counter), then the functions `remainder`, undefined
/// at 0, and `narrow`, refused at 3, the contract and `body`.
pub(crate) fn counter_kernel_world(aliases: &str, body: &str) -> World {
    let model = Model {
        package: "test/counter",
        alias: "C",
        object: "Counter",
        population: "counters",
        symmetric: false,
        fields: vec![Field {
            name: "value",
            range: Some((0, 3)),
            boolean: false,
        }],
        operations: vec![Operation {
            name: "inc",
            modifies: &["value"],
        }],
    };
    let body = format!(
        "{aliases}function remainder using v(divisor: Integer): Integer pure {{ 6 mod divisor }}\n\
         function narrow using v(n: Integer): Int[0, 2] pure {{ n }}\n\
         pre CanInc using v on C::Counter::inc {{ self.value < 3 }}\n\
         post Inc using v on C::Counter::inc {{ self.value = pre(self.value) + 1 }}\n{body}"
    );
    let counter: [Object<'_>; 1] = [("c", &[("value", 0)])];
    World::build(
        model,
        DIVISION_PROFILE,
        &body,
        &[&counter],
        CheckMode::Kernel,
    )
}

/// §7.1's world: universe `{a, b}`, one snapshot per entry of `starts`, each
/// `(va, vb)`.
pub(crate) fn config_world(claims: &str, starts: &[(i64, i64)]) -> World {
    let starts: Vec<Vec<i64>> = starts.iter().map(|(a, b)| vec![*a, *b]).collect();
    config_world_over("", claims, &["a", "b"], &starts)
}

/// ADR-021 §7.2's three-counter POR instance, with `ReachesTwo` bound to
/// `x = a` and all three counters initially zero.
pub(crate) fn por_reachestwo_world() -> World {
    let model = Model {
        package: "test/por",
        alias: "M",
        object: "Counter",
        population: "counters",
        symmetric: false,
        fields: vec![Field {
            name: "v",
            range: Some((0, 2)),
            boolean: false,
        }],
        operations: vec![Operation {
            name: "bump",
            modifies: &["v"],
        }],
    };
    let source = concat!(
        "pre CanBump using v on M::Counter::bump { self.v < 2 }\n",
        "post Bumped using v on M::Counter::bump { (pre(self.v) = 0 and self.v = 1) or (pre(self.v) = 1 and self.v = 2) }\n",
        "possible ReachesTwo using v over (x: M::Counter) { x.v = 2 }\n",
    );
    let counters: [Object<'_>; 3] = [("a", &[("v", 0)]), ("b", &[("v", 0)]), ("c", &[("v", 0)])];
    World::new(model, source, &[&counters])
}

/// §7.1's world with `extra` added to its contract, universe `keys`, and one
/// snapshot per entry of `starts`, each the version of every key in order.
pub(crate) fn config_world_over(
    extra: &str,
    claims: &str,
    keys: &[&str],
    starts: &[Vec<i64>],
) -> World {
    config_world_over_model(config_version(), extra, claims, keys, starts)
}

pub(crate) fn symmetric_config_world_over(
    extra: &str,
    claims: &str,
    keys: &[&str],
    starts: &[Vec<i64>],
) -> World {
    config_world_over_model(symmetric_config_version(), extra, claims, keys, starts)
}

fn config_world_over_model(
    model: Model,
    extra: &str,
    claims: &str,
    keys: &[&str],
    starts: &[Vec<i64>],
) -> World {
    config_world_over_model_mode(model, "", extra, claims, keys, starts, CheckMode::Linked)
}

fn config_world_over_model_mode(
    model: Model,
    profiles: &str,
    extra: &str,
    claims: &str,
    keys: &[&str],
    starts: &[Vec<i64>],
    mode: CheckMode,
) -> World {
    let fields: Vec<Vec<[(&str, i64); 1]>> = starts
        .iter()
        .map(|values| {
            values
                .iter()
                .map(|value| [("versionNumber", *value)])
                .collect()
        })
        .collect();
    let objects: Vec<Vec<Object<'_>>> = fields
        .iter()
        .map(|values| {
            keys.iter()
                .zip(values)
                .map(|(key, field)| (*key, field.as_slice()))
                .collect()
        })
        .collect();
    let starts: Vec<&[Object<'_>]> = objects.iter().map(Vec::as_slice).collect();
    World::build(
        model,
        profiles,
        &format!("{CONFIG_CONTRACT}{extra}{claims}"),
        &starts,
        mode,
    )
}

/// §7.2's game: `phase` is `Start` 0, `Mid` 1, `Lost` 2 or `Won` 3, so
/// the operation names alone give `lose` before `win`; with `count`, the
/// field `n: Int[0, 50]` and the operation `celebrate` (FR-168-AC-4); with
/// `restart`, the operation `restart`.
pub(crate) fn game(count: bool, restart: bool) -> Model {
    let mut fields = vec![Field {
        name: "phase",
        range: Some((0, 3)),
        boolean: false,
    }];
    let mut operations = vec![
        Operation {
            name: "play",
            modifies: &["phase"],
        },
        Operation {
            name: "win",
            modifies: &["phase"],
        },
        Operation {
            name: "lose",
            modifies: &["phase"],
        },
    ];
    if count {
        fields.push(Field {
            name: "n",
            range: Some((0, 50)),
            boolean: false,
        });
        operations.push(Operation {
            name: "celebrate",
            modifies: &["n"],
        });
    }
    if restart {
        operations.push(Operation {
            name: "restart",
            modifies: &["phase"],
        });
    }
    Model {
        package: "test/game",
        alias: "G",
        object: "Game",
        population: "games",
        symmetric: false,
        fields,
        operations,
    }
}

/// §7.2's contract: `play` `Start -> Mid`, `win` `Mid -> Won`, `lose`
/// `Mid -> Lost`.
pub(crate) const GAME_CONTRACT: &str = "\
    pre CanPlay using v on G::Game::play { self.phase = 0 }\n\
    post Played using v on G::Game::play { self.phase = 1 }\n\
    pre CanWin using v on G::Game::win { self.phase = 1 }\n\
    post Won using v on G::Game::win { self.phase = 3 }\n\
    pre CanLose using v on G::Game::lose { self.phase = 1 }\n\
    post Lost using v on G::Game::lose { self.phase = 2 }\n";

/// FR-168-AC-4's `celebrate`.
pub(crate) const CELEBRATE: &str = "\
    pre CanCelebrate using v on G::Game::celebrate { self.phase = 3 and self.n < 50 }\n\
    post Celebrated using v on G::Game::celebrate { self.n - pre(self.n) = 1 }\n";

/// §7.2's `restart`: `Lost -> Start`.
pub(crate) const RESTART: &str = "\
    pre CanRestart using v on G::Game::restart { self.phase = 2 }\n\
    post Restarted using v on G::Game::restart { self.phase = 0 }\n";

/// §7.2's `CanStillWin`.
pub(crate) const CAN_STILL_WIN: &str =
    "always possible CanStillWin using v over (x: G::Game) { x.phase = 3 }\n";

/// §7.2's game world over `{g}`, initially `Start` (and `n` 0).
pub(crate) fn game_world(count: bool, restart: bool, body: &str) -> World {
    let mut contract = GAME_CONTRACT.to_owned();
    if count {
        contract.push_str(CELEBRATE);
    }
    if restart {
        contract.push_str(RESTART);
    }
    let fields: &[(&str, i64)] = if count {
        &[("phase", 0), ("n", 0)]
    } else {
        &[("phase", 0)]
    };
    World::new(
        game(count, restart),
        &format!("{contract}{body}"),
        &[&[("g", fields)]],
    )
}

/// §7.3's job: `a`, `b` and `done`, each `Int[0, 1]` for `false` and `true`.
pub(crate) fn job(reset: bool) -> Model {
    let mut operations = vec![
        Operation {
            name: "stepA",
            modifies: &["a"],
        },
        Operation {
            name: "stepB",
            modifies: &["b"],
        },
        Operation {
            name: "finish",
            modifies: &["done"],
        },
    ];
    if reset {
        operations.push(Operation {
            name: "reset",
            modifies: &["a"],
        });
    }
    let flag = |name| Field {
        name,
        range: Some((0, 1)),
        boolean: false,
    };
    Model {
        package: "test/job",
        alias: "M",
        object: "Job",
        population: "jobs",
        symmetric: false,
        fields: vec![flag("a"), flag("b"), flag("done")],
        operations,
    }
}

/// §7.3's contract; `sequenced` gives `stepB` the precondition `a and not
/// b`; `reset` adds `reset` (pre `a and not b`, post `not a`).
pub(crate) fn job_contract(sequenced: bool, reset: bool) -> String {
    let step_b = if sequenced {
        "self.a = 1 and self.b = 0"
    } else {
        "self.b = 0"
    };
    let mut contract = format!(
        "pre CanStepA using v on M::Job::stepA {{ self.a = 0 }}\n\
         post SteppedA using v on M::Job::stepA {{ self.a = 1 }}\n\
         pre CanStepB using v on M::Job::stepB {{ {step_b} }}\n\
         post SteppedB using v on M::Job::stepB {{ self.b = 1 }}\n\
         pre CanFinish using v on M::Job::finish {{ self.a = 1 and self.b = 1 and self.done = 0 }}\n\
         post Finished using v on M::Job::finish {{ self.done = 1 }}\n"
    );
    if reset {
        contract.push_str(
            "pre CanReset using v on M::Job::reset { self.a = 1 and self.b = 0 }\n\
             post Reset using v on M::Job::reset { self.a = 0 }\n",
        );
    }
    contract
}

/// §7.3's `InOneWay`.
pub(crate) const IN_ONE_WAY: &str = "unique path InOneWay using v over (j: M::Job) \
     from (j.a = 0 and j.b = 0) to (j.done = 1);\n";

/// §7.3's job world over `{j}`, initially all false.
pub(crate) fn job_world(sequenced: bool, reset: bool) -> World {
    job_world_with_claims(sequenced, reset, "")
}

/// §7.3's job with additional state-graph claims for shared-exploration tests.
pub(crate) fn job_world_with_claims(sequenced: bool, reset: bool, claims: &str) -> World {
    World::new(
        job(reset),
        &format!("{}{IN_ONE_WAY}{claims}", job_contract(sequenced, reset)),
        &[&[("j", &[("a", 0), ("b", 0), ("done", 0)])]],
    )
}

/// FR-168-AC-9's `Fork`: `pos: Int[0, 4]`, initially 0.
pub(crate) fn fork_world(body: &str) -> World {
    fork_world_mode(body, CheckMode::Linked)
}

/// As [`fork_world`], deferring function-body obligations to the Kernel.
pub(crate) fn fork_kernel_world(body: &str) -> World {
    fork_world_mode(body, CheckMode::Kernel)
}

fn fork_world_mode(body: &str, mode: CheckMode) -> World {
    moves_world_mode(
        ["test/fork", "F", "Fork", "forks"],
        4,
        &[
            ("toA", 0, 1),
            ("toB", 0, 2),
            ("fromA", 1, 3),
            ("fromB", 2, 4),
            ("back", 3, 0),
        ],
        body,
        mode,
    )
}

/// FR-168-AC-10's `Ladder`: `pos: Int[0, 3]`, initially 0;
/// `a` (0 to 1), `b` (0 to 2), `c` and `d` (each 1 to 3) and `e` (2 to 3).
pub(crate) fn ladder_world(body: &str) -> World {
    moves_world(
        ["test/ladder", "L", "Ladder", "ladders"],
        3,
        &[
            ("a", 0, 1),
            ("b", 0, 2),
            ("c", 1, 3),
            ("d", 1, 3),
            ("e", 2, 3),
        ],
        body,
    )
}

/// FR-168-AC-10's `Detour`: `pos: Int[0, 5]`, initially 0;
/// `s` (0 to 1), `t` (0 to 2), `u` (1 to 4), `w` (2 to 5), `y` (2 to 4)
/// and `x` (4 to 5).
pub(crate) fn detour_world(body: &str) -> World {
    moves_world(
        ["test/detour", "D", "Detour", "detours"],
        5,
        &[
            ("s", 0, 1),
            ("t", 0, 2),
            ("u", 1, 4),
            ("w", 2, 5),
            ("y", 2, 4),
            ("x", 4, 5),
        ],
        body,
    )
}

/// A world over the one object `f` of `[package, alias, object,
/// population]`, with `pos: Int[0, high]`, initially 0, and one operation
/// per `(name, from, to)`: pre `pos = from`, post `pos = to`, each framed
/// `modifies self.pos`.
fn moves_world(
    identities: [&'static str; 4],
    high: i64,
    moves: &[(&'static str, i64, i64)],
    body: &str,
) -> World {
    moves_world_mode(identities, high, moves, body, CheckMode::Linked)
}

fn moves_world_mode(
    [package, alias, object, population]: [&'static str; 4],
    high: i64,
    moves: &[(&'static str, i64, i64)],
    body: &str,
    mode: CheckMode,
) -> World {
    let model = Model {
        package,
        alias,
        object,
        population,
        symmetric: false,
        fields: vec![Field {
            name: "pos",
            range: Some((0, high)),
            boolean: false,
        }],
        operations: moves
            .iter()
            .map(|&(name, _, _)| Operation {
                name,
                modifies: &["pos"],
            })
            .collect(),
    };
    let contract = moves
        .iter()
        .map(|(name, from, to)| {
            format!(
                "pre Can{name} using v on {alias}::{object}::{name} {{ self.pos = {from} }}\n\
                 post Did{name} using v on {alias}::{object}::{name} {{ self.pos = {to} }}\n"
            )
        })
        .collect::<String>();
    World::build(
        model,
        "",
        &format!("{contract}{body}"),
        &[&[("f", &[("pos", 0)])]],
        mode,
    )
}
