// SPDX-License-Identifier: AGPL-3.0-or-later
//! The subjects of ADR-021's worked examples for the reduction tests
//! (`crate::reduction`): a `test/sym` domain package with object type
//! `Counter` (`v: Int[0, max]`, optionally `link: Counter?`), operation
//! `bump` whose frame is scoped to its receiver (`modifies_receiver v`), and
//! population `counters`, optionally declared `symmetric`. A second
//! population, `spares` of the field-less `Spare`, is declared `symmetric`
//! and never has a universe.
//!
//! Each unit is compiled through S1 to S4 as `crate::units`'s are, and its
//! clauses' `holds` atoms are read through the test's own letters, as
//! `crate::model_world` notes.

use filament_semantic_value::checking::CheckMode;
use std::cell::Cell;
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, Identifier, Meter, NodeKey, ScalarLimits, Value};
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::model_check::{check_model, ModelCheckRefusal, ModelCheckRequest};
use fsl_eval::automaton::translate;
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters, ModelSubject};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimState, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::temporal::{AtomReading, UndefinedCause};
use fsl_foundation::SourceIdentity;
use fsl_package::CheckedPackage;
use fsl_replay::{
    replay_model_trace_with_temporal_selections, settle_model_check, EnvelopeSource,
    ModelCheckItem, ModelCheckLimits, ModelCheckOutcome, ModelTraceSettlement, ModelTraceSubject,
    QualifiedName, ReplayLimits, ReplayRequestWire, ReplaySource, StateEnvironment,
    TemporalCounterexample, Witness, WitnessEnvelope, WitnessPacket,
};
use fsl_route::reductions::Reductions;
use fsl_semantics::check::{CheckedTemporalClause, PackageDeclarations};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{admit_unit, meaning};
use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
use serde_json::{json, Value as Json};

use crate::counter::UNLIMITED;

const PACKAGE: &str = "test/sym";
/// The infinite-trace profile alias every unit declares.
pub(crate) const INFINITE: &str = "t";
/// The bounded event-position false-extension profile alias every unit
/// declares.
pub(crate) const BOUNDED: &str = "b";

fn ident(suffix: &str) -> String {
    format!("ix://{PACKAGE}/{suffix}")
}

/// The declaration key of `suffix` in the package.
pub(crate) fn key(suffix: &str) -> DeclarationKey {
    DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident(suffix),
    }
}

/// The population `counters`.
pub(crate) fn counters() -> DeclarationKey {
    key("counters")
}

/// The population `spares`, which no subject gives a universe.
pub(crate) fn spares() -> DeclarationKey {
    key("spares")
}

fn origin(identity: &str) -> Json {
    json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
        "inputIdentities": [identity]}})
}

/// The shape of the domain package.
#[derive(Clone, Copy)]
pub(crate) struct Shape {
    /// Whether `counters` is declared `symmetric`.
    pub(crate) symmetric: bool,
    /// The greatest value of `v`.
    pub(crate) max: u64,
    /// Whether `Counter` has the optional reference field `link`.
    pub(crate) link: bool,
}

/// The domain package of `shape`.
pub(crate) fn document(shape: Shape) -> Vec<u8> {
    let wire_type = |identity: &str, kind: &str, extra: Json| {
        let mut node = json!({
            "identity": identity, "displayName": identity,
            "kind": {"module": PACKAGE, "name": kind}, "roles": [],
            "origin": origin(identity), "constraints": [], "extensions": [],
            "unknownPolicy": "reject",
        });
        for (name, value) in extra.as_object().expect("extra members") {
            node[name] = value.clone();
        }
        node
    };
    let level = ident("Level");
    let bound = |keyword: &str, value: String| {
        json!({
            "identity": format!("{level}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"), "origin": origin(&level),
        })
    };
    let field = |name: &str, type_ref: &str, presence: &str| {
        let identity = ident(&format!("Counter/{name}"));
        json!({
            "identity": identity, "name": name, "typeRef": type_ref,
            "presence": presence, "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": origin(&identity),
        })
    };
    let counter = ident("Counter");
    let mut fields = vec![field("v", &level, "required")];
    if shape.link {
        fields.push(field("link", &counter, "optional"));
    }
    let bump = ident("Counter/bump");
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
    let population = |name: &str, member: &str, symmetric: bool| {
        let identity = ident(name);
        json!({
            "identity": identity, "displayName": identity,
            "kind": {"module": PACKAGE, "name": "population"},
            "members": [member], "extent": "closed", "origin": origin(&identity),
            "symmetric": symmetric,
        })
    };
    let spare = ident("Spare");
    json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": ident("spec"), "version": "1.0.0", "dialect": "spec-bundle"},
        "package": {"identity": PACKAGE, "version": "1.0.0",
            "mappingVersions": [], "profileVersions": []},
        "occurrences": [], "extensions": [],
        "constructs": constructs,
        "types": [
            wire_type(&level, "value_type", json!({"scalar": "integer",
                "constraints": [bound("min", "0".into()), bound("max", shape.max.to_string())]})),
            wire_type(&counter, "object_type", json!({
                "supertypes": [],
                "fields": fields,
                "operations": [{
                    "identity": bump, "name": "bump", "params": [], "pre": [], "post": [],
                    "origin": {"source": {"sourceIdentity": ident("spec"),
                        "path": "spec.fspec", "startLine": 1, "startColumn": 1}},
                    "frame": {"modifies": [], "modifies_receiver": [ident("Counter/v")],
                        "creates": [], "deletes": []},
                }],
                "relationships": [],
            })),
            wire_type(&spare, "object_type", json!({
                "supertypes": [], "fields": [], "operations": [], "relationships": [],
            })),
        ],
        "populations": [
            population("counters", &counter, shape.symmetric),
            population("spares", &spare, true),
        ],
    })
    .to_string()
    .into_bytes()
}

/// One temporal clause over `x: M::Counter`, `on origin`: its profile
/// alias and formula.
pub(crate) struct Clause<'c> {
    pub(crate) profile: &'c str,
    pub(crate) formula: &'c str,
}

/// A checked unit over a `test/sym` package, with its snapshot provision,
/// its initial states and its universe.
pub(crate) struct World {
    pub(crate) package: CheckedPackage,
    pub(crate) clauses: Vec<CheckedTemporalClause>,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    pub(crate) initial: Vec<DocumentRef>,
    /// The universe of `counters`; `None` gives the subject no universe.
    pub(crate) keys: Option<Vec<String>>,
    /// The subject's evaluation meter.
    pub(crate) meter: ScalarLimits,
    document: Vec<u8>,
    text: String,
}

impl World {
    /// The unit over `shape`'s package with `body` (contracts and state
    /// clauses) and `clauses`, started from each of `starts`, each a list of
    /// `(key, fields)`, over the universe `keys`.
    pub(crate) fn new(
        shape: Shape,
        body: &str,
        clauses: &[Clause<'_>],
        starts: &[Vec<(&str, Json)>],
        keys: &[&str],
    ) -> Self {
        let mode = if clauses
            .iter()
            .any(|clause| clause.formula.contains("6 mod (2 - x.v)"))
        {
            CheckMode::Kernel
        } else {
            CheckMode::Linked
        };
        Self::new_with_mode(shape, body, clauses, starts, keys, mode)
    }

    /// [`Self::new`] checked under `mode`, for runtime undefinedness fixtures.
    pub(crate) fn new_with_mode(
        shape: Shape,
        body: &str,
        clauses: &[Clause<'_>],
        starts: &[Vec<(&str, Json)>],
        keys: &[&str],
        mode: CheckMode,
    ) -> Self {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        let document = document(shape);
        let packages = fsl_model_intake::package_input([document.as_slice()]).unwrap();
        let has_undefined_mod = clauses
            .iter()
            .any(|clause| clause.formula.contains("6 mod (2 - x.v)"));
        let function = if has_undefined_mod && !body.contains("function odd_value") {
            "function odd_value using v(n: Int[0, 3]): Boolean pure { 6 mod (2 - n) >= 0 }\n"
        } else {
            ""
        };
        let declared = clauses
            .iter()
            .enumerate()
            .fold(String::new(), |text, (index, clause)| {
                let formula = clause
                    .formula
                    .replace("6 mod (2 - x.v) >= 0", "odd_value(x.v)");
                text + &format!(
                    "temporal C{index} using {} over (x: M::Counter) clock \"model-steps\" \
                     on origin {{ {} }}\n",
                    clause.profile, formula
                )
            });
        // A unit selects one temporal profile.
        let profile = match clauses.first().map(|clause| clause.profile) {
            Some(BOUNDED) => format!(
                "profile {BOUNDED} = \"filament.temporal.event-position.false-extension/v1\";\n"
            ),
            _ => format!("profile {INFINITE} = \"filament.temporal.infinite-trace/v1\";\n"),
        };
        assert!(
            clauses
                .windows(2)
                .all(|pair| pair[0].profile == pair[1].profile),
            "one temporal profile per unit"
        );
        let text = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n{profile}\
             model M = \"{PACKAGE}\";\n\
             function Noop using v(): Boolean pure {{ true }}\n{body}{function}{declared}"
        );
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            SourceIdentity::new("agent-ix", "reduction"),
            "reduction.native",
            text.as_bytes(),
            fsl_cst::Limits::default(),
        )
        .expect("S1 parses the unit");
        assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
        let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
        let models = admit_unit(
            &built.selections().models,
            &packages,
            ModelNormalizationLimits::default(),
        )
        .expect("the model selection admits")
        .with_parsed_operation_clauses(|text| {
            fsl_forms::parse_clause_text(&qsl3309_parser_context, text, fsl_cst::Limits::default())
        })
        .expect("the operation clauses parse");
        let graph = PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "package".to_owned(),
            built,
            models,
            Vec::new(),
        )
        .expect("the unit assembles")
        .check(
            mode,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{text}: the unit checks: {refusals:?}"));
        let checked: Vec<CheckedTemporalClause> = graph
            .temporal_clauses()
            .iter()
            .map(|node| node.clause().clone())
            .collect();
        assert_eq!(checked.len(), clauses.len(), "{declared}");
        let mut world = Self {
            package: CheckedPackage::link(graph),
            clauses: checked,
            packages,
            snapshots: BTreeMap::new(),
            initial: Vec::new(),
            keys: Some(keys.iter().map(|key| (*key).to_owned()).collect()),
            meter: UNLIMITED,
            document,
            text,
        };
        for (index, objects) in starts.iter().enumerate() {
            let start = world.snapshot(&format!("s{index}"), objects);
            world.initial.push(start);
        }
        world
    }

    /// FR-109's state-clause run for one named clause over the §7.3 initial
    /// snapshot, whose three counters are all zero.
    pub(crate) fn run_state_clause(&self, name: &str) -> fsl_replay::spine::ClauseRunReport {
        use fsl_replay::spine::{
            run_clause, ClauseRunRequest, ClauseRunSelection, ClauseRunSource, SpineLimits,
        };
        use fsl_semantics::model::observation::{
            AnchorKind, ClauseSelection, ClauseSelectionInput, SelectedAnchor, SelectedObject,
        };

        run_clause(ClauseRunRequest {
            clocks: Default::default(),
            source: ClauseRunSource::Program {
                identity: SourceIdentity::new("agent-ix", "reduction"),
                path: "reduction.native".to_owned(),
                bytes: self.text.as_bytes().to_vec(),
            },
            package_name: "package".to_owned(),
            packages: self.packages.clone(),
            dependencies: Default::default(),
            snapshots: self.snapshots.clone(),
            invocations: BTreeMap::new(),
            selection: ClauseRunSelection::Clause(ClauseSelection {
                name: name.to_owned(),
                input: ClauseSelectionInput::Current {
                    snapshot: self.initial[0].clone(),
                    anchor: SelectedAnchor {
                        kind: AnchorKind::Initialization,
                        name: "start".to_owned(),
                    },
                    self_object: Some(SelectedObject {
                        population: ident("counters"),
                        key: "a".to_owned(),
                    }),
                },
            }),
            limits: SpineLimits::default(),
            observation_limits: ObservationLimits::default(),
            accounting: self.meter,
        })
        .expect("the clause run reports")
    }

    fn snapshot(&mut self, name: &str, objects: &[(&str, Json)]) -> DocumentRef {
        let objects: Vec<Json> = objects
            .iter()
            .map(|(key, fields)| json!({"key": key, "type": ident("Counter"), "fields": fields}))
            .collect();
        let header = json!({"identity": PACKAGE});
        let document = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": name},
            "observation": "current", "model": header,
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": [{"population": ident("counters"), "complete": true,
                "objects": objects}],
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

    /// The subject: the initial states and the universe, if any.
    pub(crate) fn subject(&self) -> ModelSubject<'_> {
        ModelSubject {
            simulation: ModelSimulationRequest {
                emit: fsl_package::EmitLimits::fixture(),
                input: fsl_eval::simulation::model::ModelCheckInput::source(&self.package),
                packages: &self.packages,
                normalization: ModelNormalizationLimits::default(),
                snapshots: &self.snapshots,
                initial: self.initial.clone(),
                universes: self
                    .keys
                    .iter()
                    .map(|keys| PopulationUniverse {
                        population: counters(),
                        keys: keys.clone(),
                    })
                    .collect(),
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 1_000_000,
                },
                meter: self.meter,
            },
            proof_bounds: Vec::new(),
        }
    }

    /// The letters of clause `index`, its atoms read by `atoms`, and the
    /// atoms in the order the clause's automaton numbers them.
    pub(crate) fn letters(&self, index: usize, atoms: Vec<Atom>) -> (Letters, Vec<FormulaNodeId>) {
        let nodes = translate(
            &self.clauses[index].evaluator_view(),
            1 << 20,
            filament_exact::Meter::new(fsl_replay::spine::default_accounting(u64::MAX)),
        )
        .expect("the clause translates")
        .atoms()
        .to_vec();
        (Letters::new(self, index, atoms), nodes)
    }

    /// The subject's model system.
    pub(crate) fn system(&self) -> ModelSystem<'_> {
        ModelSystem::new(self.subject().simulation).expect("the subject admits")
    }

    /// The run of clause `clause` (`None`: the deadlock-freedom item), its
    /// atoms read by `atoms`, under `reductions`, `max_depth` and `limits`.
    pub(crate) fn run(
        &self,
        clause: Option<usize>,
        atoms: Vec<Atom>,
        reductions: Reductions,
        max_depth: Option<usize>,
        limits: ModelCheckLimits,
    ) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
        self.run_with_meter(clause, atoms, reductions, max_depth, limits, self.meter)
    }

    /// The run with a caller supplied scalar evaluation meter.
    pub(crate) fn run_with_meter(
        &self,
        clause: Option<usize>,
        atoms: Vec<Atom>,
        reductions: Reductions,
        max_depth: Option<usize>,
        limits: ModelCheckLimits,
        meter: ScalarLimits,
    ) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
        let letters = clause.map(|index| Letters::new(self, index, atoms));
        let item = match (clause, &letters) {
            (Some(index), Some(letters)) => ModelCheckItem::Clause {
                clause: &self.clauses[index],
                letters,
            },
            _ => ModelCheckItem::DeadlockFreedom,
        };
        check_model(
            ModelCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &[],
                subject: {
                    let mut subject = self.subject();
                    subject.simulation.meter = meter;
                    subject
                },
                item,
                max_depth,
                limits,
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions,
            },
            &Cancel::new(),
        )
    }

    /// Runs and settles one clause through EN-1's analyze adapter with the
    /// supplied constraint selection and depth horizon.
    pub(crate) fn analyze_clause(
        &self,
        clause_index: usize,
        atoms: Vec<Atom>,
        reductions: Reductions,
        max_depth: Option<usize>,
    ) -> fsl_analyze::analyze::AnalyzeRecord {
        let letters = Letters::new(self, clause_index, atoms);
        let clause = &self.clauses[clause_index];
        let request_item = ModelCheckItem::Clause {
            clause,
            letters: &letters,
        };
        let certificate_item = ModelCheckItem::Clause {
            clause,
            letters: &letters,
        };
        let request = ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: self.subject(),
            item: request_item,
            max_depth,
            limits: ModelCheckLimits::default(),
            reductions,
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        };
        let claim =
            fsl_analyze::model_check::ModelCheckRequest::clause_claim(&self.subject(), clause)
                .expect("the package lists the clause");
        let certificate = fsl_analyze::model_check::ModelCheckRequest::certificate_request_over(
            &self.subject(),
            &[],
            &certificate_item,
            Some(&claim),
            fsl_replay::SmtEncodingLimits::default(),
        )
        .expect("the certificate request names the subject's package and clause");
        let unit = self.replay_unit();
        let trace_subject = self.trace_subject();
        let identity = clause_identity(&self.package, clause_index);
        let model_item = fsl_analyze::analyze::ModelItem {
            request,
            stutter_closure: false,
            certificate,
            engines: Default::default(),
            replay: Box::new(|counterexample, cancel, _owner| {
                replay_unit_result(
                    &unit,
                    &trace_subject,
                    counterexample.clone(),
                    Some(identity),
                    cancel,
                )
            }),
        };
        let analyze_item =
            fsl_analyze::analyze::model_item(fsl_foundation::RequestIndex::new(0), model_item)
                .expect("the clause creates an analyze item");
        let mut engines = fsl_analyze::analyze::Engines::default();
        engines
            .with(fsl_analyze::analyze::Engine::model_check().expect("EN-1 is registered"))
            .expect("the engine id is unique");
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let mut records = fsl_analyze::analyze::analyze_items(
            &engines,
            vec![analyze_item],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output");
        assert_eq!(records.len(), 1);
        records.remove(0)
    }

    /// The model state at each position of `counterexample`, read by
    /// re-executing its steps from its initial state: each step's
    /// post-state is the successor of its transition identity whose
    /// state key it records.
    pub(crate) fn positions(&self, counterexample: &TemporalCounterexample) -> Vec<ModelSimState> {
        let system = self.system();
        let mut current = system
            .try_initial()
            .expect("the fixture native initial domain constructs")[counterexample.initial_state]
            .clone();
        let mut states = vec![current.clone()];
        for step in &counterexample.prefix {
            let expansion = system.successors(&current).expect("the state expands");
            current = expansion
                .successors
                .into_iter()
                .find(|(transition, state)| {
                    *transition == step.transition
                        && system
                            .state_key(
                                state,
                                filament_semantic_value::identity_limits::IdentityLimits::default(),
                            )
                            .expect("encodes")
                            .0
                            .as_slice()
                            == step.post_state.as_bytes()
                })
                .map(|(_, state)| state)
                .expect("the recorded step is a subject step");
            states.push(current.clone());
        }
        states
    }
}

fn witness_source() -> ReplaySource {
    ReplaySource::Witness(
        Witness::parse("<<<assertion|model_check|deadlock|>>>").expect("a transcript"),
    )
}

fn envelope_witness_source() -> EnvelopeSource {
    EnvelopeSource::Witness(
        Witness::parse("<<<assertion|model_check|deadlock|>>>").expect("a transcript"),
    )
}

fn selected() -> QualifiedName {
    QualifiedName::new(vec![Identifier::new("Noop").expect("an identifier")]).expect("a name")
}

/// A compiled unit as FR-128 recompiles it: its source identity,
/// its text, its one domain package and the snapshots it provisions.
pub(crate) struct ReplayUnit<'u> {
    /// The producer's original checked package, not a reconstructed descriptor.
    pub(crate) checked: &'u CheckedPackage,
    /// Explicit clock selections used by both emission and replay.
    pub(crate) temporal_clock_selections: Vec<fsl_package::TemporalClockSelection>,
    pub(crate) text: &'u [u8],
    pub(crate) document: &'u [u8],
    pub(crate) snapshots: &'u fsl_semantics::model::observation::DocumentProvision,
}

/// The node and occurrence of `package`'s temporal clause `index`, as an
/// envelope carries them.
pub(crate) fn clause_identity(package: &CheckedPackage, index: usize) -> (NodeKey, OccurrenceKey) {
    let node = &package.graph().temporal_clauses()[index];
    let id = node.identity().clone();
    (id.clone(), OccurrenceKey::new(id, node.claim().clone()))
}

/// FR-128: replay `payload` through `replay_model_trace`: `unit` is
/// recompiled from its source bytes, the subject re-admitted from the byte
/// provision, and the item is the clause `clause` names, or the
/// deadlock-freedom item when it names none.
pub(crate) fn replay_unit(
    unit: &ReplayUnit<'_>,
    subject: &ModelTraceSubject,
    payload: TemporalCounterexample,
    clause: Option<(NodeKey, OccurrenceKey)>,
) -> ModelTraceSettlement {
    replay_unit_result(unit, subject, payload, clause, &Cancel::new())
        .expect("the counterexample replays")
        .settlement
}

/// [`replay_unit`]'s whole result, as the replay `settle_model_check` takes.
pub(crate) fn replay_unit_result(
    unit: &ReplayUnit<'_>,
    subject: &ModelTraceSubject,
    payload: TemporalCounterexample,
    clause: Option<(NodeKey, OccurrenceKey)>,
    cancel: &Cancel,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
    let source = unit.checked.graph().source();
    let byte_provision = vec![(
        source.authority().to_owned(),
        source.identity().to_owned(),
        unit.text.to_vec(),
    )];
    let mut documents = vec![unit.document.to_vec()];
    for bytes in unit.snapshots.values() {
        documents.push(bytes.clone());
    }
    let emission = fsl_package::emit_checked(
        unit.checked,
        fsl_package::EmitRequest {
            limits: fsl_package::EmitLimits::fixture(),
            temporal_selections: Some(&unit.temporal_clock_selections),
            cancel: None,
        },
    )
    .expect("the original checked reduction package emits");
    let wire = ReplayRequestWire {
        certificate: None,
        package: fsl_replay::ReplayPackage::read(
            emission.package().bytes(),
            ReplayLimits::default().input_bytes,
        )
        .expect("the emitted package is bounded JSON"),
        profile_selections: Vec::new(),
        dependencies: Vec::new(),
        replay_target: fsl_replay::RequestTargetWire::function(
            selected(),
            fsl_replay::OccurrenceKey::new(
                crate::fixture_ids::node_key([7]),
                fsl_replay::Origin::new(fsl_replay::Role::new("declaration"), 0),
            ),
        ),
        source: witness_source(),
        invocation: Some(filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "test-revisions".to_owned(),
            revision: "test-revision-1".to_owned(),
        }),
        observation: Some(filament_semantic_value::value_path::ObservationIdentity {
            authority: "test".to_owned(),
            identity: "ix://test/observation/reduction-world".to_owned(),
        }),
        source_invocation: Some(filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "test-revisions".to_owned(),
            revision: "test-revision-1".to_owned(),
        }),
        obligation_identity: crate::fixture_ids::obligation_identity(),
        backend: "fsl-en-1".to_owned(),
        state_environment: StateEnvironment::new(Vec::new()),
        accounting_limits: UNLIMITED,
        stage_limits: BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision,
        documents,
    };
    let (node, occurrence) =
        clause.unwrap_or_else(|| crate::model_settle_support::model_anchor(PACKAGE));
    let envelope = WitnessEnvelope::reconstruct(
        WitnessPacket {
            obligation_identity: Some(crate::fixture_ids::obligation_identity()),
            occurrence_key: Some(occurrence),
            clause_node: Some(node),
            replay_target: fsl_replay::ReplayTargetMembers::function(selected()),
            profile_selections: Some(Vec::new()),
            run_limits: Some(UNLIMITED),
            declared_domains: Some(Vec::new()),
            backend: Some("fsl-en-1".to_owned()),
            trace_position: Some(None),
            source: Some(envelope_witness_source()),
            family_payload: Some(payload),
        },
        ReplayLimits::default(),
    )
    .expect("a complete packet reconstructs");
    let packages =
        fsl_model_intake::package_input_from_documents(wire.documents.iter().map(Vec::as_slice))
            .expect("model documents admit");
    fsl_replay::replay_model_trace_with_temporal_selections(
        wire,
        &packages,
        subject,
        &envelope,
        None,
        &unit.temporal_clock_selections,
        ReplayLimits::default(),
        cancel,
    )
}

impl World {
    fn replay_unit(&self) -> ReplayUnit<'_> {
        ReplayUnit {
            checked: &self.package,
            temporal_clock_selections: crate::fill::tcb_01_event_position_selection(&self.package),
            text: self.text.as_bytes(),
            document: &self.document,
            snapshots: &self.snapshots,
        }
    }

    fn trace_subject(&self) -> ModelTraceSubject {
        ModelTraceSubject {
            timed: None,
            initial: self.initial.clone(),
            universes: self
                .keys
                .iter()
                .map(|keys| PopulationUniverse {
                    population: counters(),
                    keys: keys.clone(),
                })
                .collect(),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            stutter_closure: false,
        }
    }

    /// FR-128: replay `payload`, a deadlock-freedom counterexample.
    pub(crate) fn replay(&self, payload: TemporalCounterexample) -> ModelTraceSettlement {
        replay_unit(&self.replay_unit(), &self.trace_subject(), payload, None)
    }

    /// FR-127: settle a clause outcome and expose how many times its replay
    /// callback ran for tests that assert replay is part of settlement.
    pub(crate) fn settle_clause_with_replay_count(
        &self,
        clause: usize,
        atoms: Vec<Atom>,
        outcome: ModelCheckOutcome,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> (fsl_replay::ModelCheckRecord, usize) {
        let letters = Letters::new(self, clause, atoms);
        let unit = self.replay_unit();
        let replay_count = Cell::new(0usize);
        let record = settle_model_check(
            outcome,
            &ModelCheckLimits::default(),
            &fsl_analyze::model_check::ModelCheckRequest::certificate_request_over(
                &self.subject(),
                &[],
                &ModelCheckItem::Clause {
                    clause: &self.clauses[clause],
                    letters: &letters,
                },
                Some(
                    &fsl_analyze::model_check::ModelCheckRequest::clause_claim(
                        &self.subject(),
                        &self.clauses[clause],
                    )
                    .expect("the package lists the clause"),
                ),
                fsl_replay::SmtEncodingLimits::default(),
            )
            .expect("the certificate request names the subject's package and clause"),
            output_owner,
            &Cancel::new(),
            |counterexample, _owner| {
                replay_count.set(replay_count.get().saturating_add(1));
                replay_unit_result(
                    &unit,
                    &self.trace_subject(),
                    counterexample.clone(),
                    Some(clause_identity(&self.package, clause)),
                    &Cancel::new(),
                )
            },
        )
        .expect("the fixture native construction succeeds");
        (record, replay_count.get())
    }

    /// FR-127: `outcome` of clause `clause` (its atoms read by `atoms`)
    /// settled through `settle_model_check`, a refutation by replaying its
    /// counterexample through FR-128.
    pub(crate) fn settle_clause(
        &self,
        clause: usize,
        atoms: Vec<Atom>,
        outcome: ModelCheckOutcome,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> fsl_replay::ModelCheckRecord {
        self.settle_clause_with_replay_count(clause, atoms, outcome, output_owner)
            .0
    }

    /// FR-128: replay `payload` under the checked clause's own atoms.
    pub(crate) fn replay_clause(
        &self,
        clause: usize,
        payload: TemporalCounterexample,
    ) -> ModelTraceSettlement {
        replay_unit(
            &self.replay_unit(),
            &self.trace_subject(),
            payload,
            Some(clause_identity(&self.package, clause)),
        )
    }
}

/// `{"v": value}`, with `link` absent when the shape has one.
pub(crate) fn counter(value: i64) -> Json {
    json!({"v": {"integer": value.to_string()}})
}

/// `{"v": value, "link": ...}`: `link` names `target`, or is absent.
pub(crate) fn linked(value: i64, target: Option<&str>) -> Json {
    let link = match target {
        Some(key) => json!({"present": {"reference": {"population": ident("counters"),
            "key": key}}}),
        None => json!({"absent": {}}),
    };
    json!({"v": {"integer": value.to_string()}, "link": link})
}

/// One initial state over `a`, `b` and `c` with the values `values`.
pub(crate) fn start(values: [i64; 3]) -> Vec<(&'static str, Json)> {
    ["a", "b", "c"]
        .into_iter()
        .zip(values)
        .map(|(key, value)| (key, counter(value)))
        .collect()
}

/// `v` of `object` at `state`.
pub(crate) fn value(state: &ModelSimState, object: &str) -> i64 {
    match state.state().populations[&counters()][object]
        .fields
        .get(&key("Counter/v"))
    {
        Some(Value::Integer(value)) => value.to_string().parse().expect("a small value"),
        other => panic!("{object}.v is not an integer: {other:?}"),
    }
}

/// `(v(a), v(b), v(c))` at `state`.
pub(crate) fn values(state: &ModelSimState) -> (i64, i64, i64) {
    (value(state, "a"), value(state, "b"), value(state, "c"))
}

/// One `holds` atom's reading of the bound object `x` at a state:
/// `Some(truth)`, or `None` for an undefined division by zero.
pub(crate) type Atom = Box<dyn Fn(&ModelSimState, &str) -> Option<bool>>;

/// `x.v` read by `test`.
pub(crate) fn atom(test: fn(i64) -> Option<bool>) -> Atom {
    Box::new(move |state, object| test(value(state, object)))
}

/// The letters of one clause: each `holds` atom, in the formula's node
/// order, read by its own predicate.
pub(crate) struct Letters {
    holds: Vec<FormulaNodeId>,
    atoms: Vec<Atom>,
    /// What each atom reads, derived from its checked condition (FR-156).
    reads: Vec<crate::units::Reads>,
    /// The guard of a guarded `on each` clause, and what it reads.
    guard: Option<(Atom, crate::units::Reads)>,
}

impl Letters {
    /// The letters of clause `index` of `world`, its atoms read by `atoms`
    /// and their footprints derived from the checked conditions.
    fn new(world: &World, index: usize, atoms: Vec<Atom>) -> Self {
        let clause = &world.clauses[index];
        let holds = translate(
            &clause.evaluator_view(),
            1 << 20,
            filament_exact::Meter::new(fsl_replay::spine::default_accounting(u64::MAX)),
        )
        .expect("the clause translates")
        .atoms()
        .to_vec();
        assert_eq!(holds.len(), atoms.len(), "one predicate per `holds` atom");
        let system = world.system();
        let node = &world.package.graph().temporal_clauses()[index];
        let reads = holds
            .iter()
            .map(|atom| {
                let source_atom =
                    fsl_semantics::check::FormulaNodeId::from_arena_index(atom.index());
                let (condition, _) = node.condition(source_atom).expect("a `holds` atom");
                system.atom_reads(clause.over(), condition)
            })
            .collect();
        Self {
            holds,
            atoms,
            reads,
            guard: None,
        }
    }

    /// These letters with a guard `guard` that reads `reads`.
    pub(crate) fn guarded(self, guard: Atom, reads: crate::units::Reads) -> Self {
        Self {
            guard: Some((guard, reads)),
            ..self
        }
    }
}

impl ModelLetters for Letters {
    fn activation(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        _meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        let (guard, _) = self
            .guard
            .as_ref()
            .expect("the engine reads only a guarded clause's condition");
        Ok(match guard(state, &instance.key) {
            Some(true) => AtomReading::True,
            Some(false) => AtomReading::False,
            None => AtomReading::Undefined(UndefinedCause::Kernel(
                filament_exact::Undefined::DivisionByZero,
            )),
        })
    }

    fn activation_reads(&self) -> crate::units::Reads {
        let (_, reads) = self
            .guard
            .as_ref()
            .expect("the engine reads only a guarded clause's footprint");
        reads.clone()
    }

    fn reads(&self, atom: FormulaNodeId) -> crate::units::Reads {
        let index = self
            .holds
            .iter()
            .position(|node| *node == atom)
            .expect("the engine reads only the clause's atoms");
        self.reads[index].clone()
    }

    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        let index = self
            .holds
            .iter()
            .position(|node| *node == atom)
            .expect("the engine reads only the clause's atoms");
        Ok(match (self.atoms[index])(state, &instance.key) {
            Some(true) => AtomReading::True,
            Some(false) => AtomReading::False,
            None => AtomReading::Undefined(UndefinedCause::Kernel(
                filament_exact::Undefined::DivisionByZero,
            )),
        })
    }
}
