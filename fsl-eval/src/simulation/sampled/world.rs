// SPDX-License-Identifier: AGPL-3.0-or-later
//! The probabilistic models of FR-187's and FR-188's tests (TC-622,
//! TC-623): each a `test/<name>` domain package with one object type in one
//! population over the universe `{<key>}`, a unit selecting it as `M` that
//! writes its contracts and FR-185 declarations, and one initial snapshot.
//!
//! `Service` is ADR-024 §7.2's model as FR-187-AC-1 declares it, since
//! FR-120 has no encoding for an enumeration or quantity value: `phase` is
//! `Phase = Int[0, 2]` (`0` Idle, `1` Busy, `2` Done), `d` is
//! `Millis = Int[1, 12]`, and `outcome` is `ok: Boolean` (`Ok` is `true`).

use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeMap;

use filament_checked::model::task::Workload;
use filament_semantic_value::checking::CheckingLimits;
use fsl_package_base::CheckedPackage;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{admit_unit, meaning};
use fsl_semantics::model::observation::{AdmissionFailure, DocumentRef, ObservationLimits};
use fsl_semantics::PackageDeclarations;
use serde_json::{json, Value as Json};

use crate::simulation::model::{
    ExpansionLimits, ModelSimState, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use crate::simulation::TransitionSystem;

/// The native Boolean type reference.
pub(crate) const BOOLEAN: &str = "ix://filament/native/Boolean";

/// One operation: its name, its parameters as `(name, type reference)` and
/// the fields its frame lets it write.
#[derive(Clone)]
pub(crate) struct Operation {
    pub(crate) name: &'static str,
    pub(crate) parameters: Vec<(&'static str, String)>,
    pub(crate) modifies: Vec<&'static str>,
}

/// One fixture model.
pub(crate) struct Model {
    /// The domain package's identity, `test/<name>`.
    pub(crate) package: &'static str,
    /// The object type's name.
    pub(crate) object: &'static str,
    /// The population's name.
    pub(crate) population: &'static str,
    /// The one object's key.
    pub(crate) key: &'static str,
    /// Bounded integer types: name, lower, upper.
    pub(crate) integers: Vec<(&'static str, i64, i64)>,
    /// The object type's fields: name and type reference.
    pub(crate) fields: Vec<(&'static str, String)>,
    /// The object type's operations.
    pub(crate) operations: Vec<Operation>,
    /// The unit's declarations after the model selection.
    pub(crate) body: String,
    /// The initial object's field values, as snapshot JSON.
    pub(crate) initial: Json,
}

impl Model {
    /// The identity of `suffix` in this package.
    pub(crate) fn ident(&self, suffix: &str) -> String {
        format!("ix://{}/{suffix}", self.package)
    }

    fn origin(identity: &str) -> Json {
        json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
            "inputIdentities": [identity]}})
    }

    fn definition(&self, name: &str, kind: &str, members: Json) -> Json {
        let identity = self.ident(name);
        let mut node = json!({
            "identity": identity, "displayName": identity,
            "kind": {"module": self.package, "name": kind}, "roles": [],
            "origin": Self::origin(&identity), "constraints": [], "extensions": [],
            "unknownPolicy": "reject",
        });
        for (key, value) in members.as_object().expect("members") {
            node[key] = value.clone();
        }
        node
    }

    fn integer_type(&self, name: &str, lower: i64, upper: i64) -> Json {
        let identity = self.ident(name);
        let constraint = |keyword: &str, value: i64| {
            json!({
                "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
                "operands": {"value": value.to_string()}, "appliesTo": "ix://filament/native/Integer",
                "diagnosticCode": format!("bound.{keyword}"), "origin": Self::origin(&identity),
            })
        };
        self.definition(
            name,
            "value_type",
            json!({"scalar": "integer",
                "constraints": [constraint("min", lower), constraint("max", upper)]}),
        )
    }

    fn typed(identity: String, name: &str, type_ref: &str) -> Json {
        json!({
            "identity": identity.clone(), "name": name, "typeRef": type_ref,
            "presence": "required", "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": Self::origin(&identity),
        })
    }

    fn operation(&self, operation: &Operation) -> Json {
        let identity = self.ident(&format!("{}/{}", self.object, operation.name));
        let parameters: Vec<Json> = operation
            .parameters
            .iter()
            .map(|(name, type_ref)| Self::typed(format!("{identity}/{name}"), name, type_ref))
            .collect();
        let modifies: Vec<String> = operation
            .modifies
            .iter()
            .map(|field| self.ident(&format!("{}/{field}", self.object)))
            .collect();
        json!({
            "identity": identity, "name": operation.name, "params": parameters,
            "pre": [], "post": [],
            "origin": {"source": {"sourceIdentity": self.ident("spec"), "path": "spec.fspec",
                "startLine": 1, "startColumn": 1}},
            "frame": {"modifies": modifies, "creates": [], "deletes": []},
        })
    }

    /// The domain package document, each operation `queries` names returning
    /// its type.
    fn document_with(&self, queries: &[(&str, &str)]) -> Json {
        let mut kinds = vec![
            ("object_type", meaning::OBJECT_TYPE),
            ("population", meaning::POPULATION),
        ];
        if !self.integers.is_empty() {
            kinds.push(("value_type", meaning::VALUE_TYPE));
        }
        let constructs: Vec<Json> = kinds
            .into_iter()
            .map(|(name, meaning)| {
                json!({"kind": {"module": self.package, "name": name}, "moduleVersion": "1.0.0",
                "construct": {"identity": "none", "shape": "record", "members": {},
                    "meaning": meaning}})
            })
            .collect();
        let fields: Vec<Json> = self
            .fields
            .iter()
            .map(|(name, type_ref)| {
                Self::typed(
                    self.ident(&format!("{}/{name}", self.object)),
                    name,
                    type_ref,
                )
            })
            .collect();
        let mut types: Vec<Json> = self
            .integers
            .iter()
            .map(|(name, lower, upper)| self.integer_type(name, *lower, *upper))
            .collect();
        types.push(self.definition(
            self.object,
            "object_type",
            json!({
                "supertypes": [], "fields": fields,
                "operations": self.operations.iter().map(|operation| {
                    let mut node = self.operation(operation);
                    if let Some((_, type_ref)) =
                        queries.iter().find(|(name, _)| *name == operation.name)
                    {
                        node["returns"] = json!({"typeRef": type_ref,
                            "multiplicity": {"lower": 1, "upper": 1, "ordered": false,
                                "unique": true},
                            "nullable": false});
                    }
                    node
                }).collect::<Vec<_>>(),
                "relationships": [],
            }),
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
                "members": [self.ident(self.object)], "extent": "closed",
                "origin": Self::origin(&population),
            }],
        })
    }
}

/// A checked fixture model with its initial snapshot.
pub(crate) struct World {
    pub(crate) package: CheckedPackage,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    initial: DocumentRef,
    universe: PopulationUniverse,
}

impl World {
    /// `model`, checked.
    pub(crate) fn new(model: &Model) -> Self {
        Self::with_profiles(model, &[])
    }

    /// Add checked fixture profiles in the unit's declaration header.
    pub(crate) fn with_profiles(model: &Model, profiles: &[(&str, &str)]) -> Self {
        Self::checked(model, profiles, &[], &crate::value::S6aRewardEvaluator)
    }

    /// `model` checked in a selected mode with the declared profiles.
    pub(crate) fn with_check_mode(
        model: &Model,
        profiles: &[(&str, &str)],
        check_mode: CheckMode,
    ) -> Self {
        Self::check_documents(
            model,
            profiles,
            model.document_with(&[]),
            &[],
            &crate::value::S6aRewardEvaluator,
            check_mode,
        )
    }

    /// Give the model population the supplied finite identity universe. The
    /// initial snapshot remains the one declared by `model`.
    pub(crate) fn with_universe_keys(mut self, keys: &[&str]) -> Self {
        self.universe.keys = keys.iter().map(|key| (*key).to_owned()).collect();
        self
    }

    /// `model` whose operations `queries` names, as (operation, result type
    /// reference), each return that type: a query when its frame is empty.
    pub(crate) fn with_queries(model: &Model, queries: &[(&str, &str)]) -> Self {
        Self::checked(model, &[], queries, &crate::value::S6aRewardEvaluator)
    }

    /// `model` checked with S3's reward-sign check answered by a zero
    /// evaluator (FR-185), so a negative finite reward reaches model
    /// admission, where FR-187 refuses it. S3's own refusal is covered in
    /// fsl-semantics and fsl-analyze.
    pub(crate) fn with_s3_reward_signs_unchecked(model: &Model) -> Self {
        Self::checked(
            model,
            &[],
            &[],
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
    }

    fn checked(
        model: &Model,
        profiles: &[(&str, &str)],
        queries: &[(&str, &str)],
        evaluator: &dyn fsl_semantics::model::reward::RewardEvaluator,
    ) -> Self {
        Self::check_documents(
            model,
            profiles,
            model.document_with(queries),
            &[],
            evaluator,
            CheckMode::Linked,
        )
    }

    /// Build a fixture with model document edits and extra members in the same population.
    pub(crate) fn with_population(
        model: &Model,
        extra: &[(&str, Json)],
        edit: impl FnOnce(&mut Json),
    ) -> Self {
        let mut document = model.document_with(&[]);
        edit(&mut document);
        Self::check_documents(
            model,
            &[],
            document,
            extra,
            &crate::value::S6aRewardEvaluator,
            CheckMode::Linked,
        )
    }

    fn check_documents(
        model: &Model,
        profiles: &[(&str, &str)],
        document: Json,
        extra: &[(&str, Json)],
        evaluator: &dyn fsl_semantics::model::reward::RewardEvaluator,
        check_mode: CheckMode,
    ) -> Self {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        let bounds = crate::simulation::test_route::bounds();
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 30);
        let profiles = profiles
            .iter()
            .map(|(name, identity)| format!("profile {name} = \"{identity}\";\n"))
            .collect::<String>();
        let document = document.to_string();
        let packages = fsl_model_intake::package_input([document.as_bytes()], &bounds, &storage)
            .expect("one model");
        let unit = format!(
            "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\n{profiles}\
             model M = \"{}\";\n{}\n",
            model.package, model.body
        );
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("test", "fr-188"),
            "fr-188.native",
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
            &bounds,
            &storage,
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
        let mut declarations = PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "fixture".to_owned(),
            built,
            models,
            Vec::new(),
            &bounds,
            &storage,
        )
        .expect("the unit assembles");
        // FR-302: link the dispatch table of each family a call may name.
        declarations
            .link_dispatch(ModelNormalizationLimits::default(), &bounds, &storage)
            .unwrap_or_else(|refusals| panic!("the dispatch links: {refusals:#?}"));
        let graph = declarations
            .check(check_mode, CheckingLimits::default(), evaluator)
            .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:#?}"));

        let header = json!({"identity": model.package});
        let members: Vec<_> = std::iter::once((model.key, &model.initial))
            .chain(extra.iter().map(|(key, fields)| (*key, fields)))
            .map(|(key, fields)| json!({"key": key, "type": model.ident(model.object), "fields": fields}))
            .collect();
        let snapshot = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "s0"},
            "observation": "current", "model": header,
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": [{"population": model.ident(model.population), "complete": true,
                "objects": members}],
        })
        .to_string()
        .into_bytes();
        let population = filament_checked::key::DeclarationKey {
            package: model.package.to_owned(),
            node: model.ident(model.population),
        };
        let initial = DocumentRef {
            authority: "test".to_owned(),
            identity: "s0".to_owned(),
        };
        Self {
            package: CheckedPackage::link(graph),
            packages,
            snapshots: BTreeMap::from([(initial.clone(), snapshot)]),
            initial,
            universe: PopulationUniverse {
                population,
                keys: std::iter::once(model.key)
                    .chain(extra.iter().map(|(key, _)| *key))
                    .map(str::to_owned)
                    .collect(),
            },
        }
    }

    /// The system over this world, or its admission failure.
    pub(crate) fn admit(&self) -> Result<ModelSystem<'_>, AdmissionFailure> {
        self.admit_within(1_000_000)
    }

    /// The system over this world with an expansion budget of
    /// `max_candidates`.
    pub(crate) fn system_within(&self, max_candidates: u64) -> ModelSystem<'_> {
        self.admit_within(max_candidates)
            .expect("the system admits")
    }

    fn admit_within(&self, max_candidates: u64) -> Result<ModelSystem<'_>, AdmissionFailure> {
        self.admit_input(
            crate::simulation::model::ModelCheckInput::source(&self.package),
            max_candidates,
        )
    }

    /// The system over this world's states read through `input`, with an
    /// expansion budget of `max_candidates`.
    pub(crate) fn admit_input<'a>(
        &'a self,
        input: crate::simulation::model::ModelCheckInput<'a>,
        max_candidates: u64,
    ) -> Result<ModelSystem<'a>, AdmissionFailure> {
        crate::simulation::test_route::with_ctx(|ctx| {
            ModelSystem::new(self.request_input(input, max_candidates), ctx)
        })
    }

    /// The real source or package request, before constructor admission.
    pub(crate) fn request_input<'a>(
        &'a self,
        input: crate::simulation::model::ModelCheckInput<'a>,
        max_candidates: u64,
    ) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input,
            packages: &self.packages,
            snapshots: &self.snapshots,
            initial: vec![self.initial.clone()],
            universes: vec![self.universe.clone()],
            limits: crate::simulation::model::SubjectRunLimits {
                normalization: ModelNormalizationLimits::default(),
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits { max_candidates },
                emit: fsl_package_base::EmitLimits::fixture(),
            },
        }
    }

    /// The system over this world.
    pub(crate) fn system(&self) -> ModelSystem<'_> {
        self.admit().expect("the system admits")
    }

    /// Exercise the same fixture through emitted, strictly admitted package bytes.
    pub(crate) fn with_package_system<T>(&self, exercise: impl FnOnce(ModelSystem<'_>) -> T) -> T {
        let limits = fsl_package::V2ReadLimits::fixture();
        let read = fsl_package::read_evaluation_package(
            &self.package,
            fsl_semantics::library::LibraryName::new("fixture").expect("library name"),
            self.packages(),
            limits,
            fsl_package::EmitLimits::fixture(),
        )
        .expect("strict package admission");
        let (bounds, storage) = limits.execution_resources(&filament_exact::Cancel::new());
        let admitted = read.admitted();
        let identities = fsl_package::identity_rows(read.emission(), admitted, &bounds, &storage)
            .expect("the emitted identity rows");
        let equality = fsl_package::equality_witness(read.emission(), admitted, &bounds, &storage)
            .expect("the emitted equality witness");
        let bare = fsl_package::BarePackage::new(admitted)
            .with_supply(
                fsl_package::BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &bounds,
                &storage,
            )
            .expect("package supplies admit");
        let input = crate::simulation::model::PackageModelInput::of_bounded(
            &bare,
            self.packages(),
            ModelNormalizationLimits::default(),
            &bounds,
            &storage,
        )
        .expect("package model input");
        exercise(
            self.admit_input(input.input(), 1_000_000)
                .expect("package model system"),
        )
    }

    /// The workload declared `name`.
    /// The domain packages the world's unit selects.
    pub(crate) fn packages(&self) -> &fsl_semantics::model::intake::ModelPackageInput {
        &self.packages
    }

    pub(crate) fn workload(&self, name: &str) -> &Workload {
        self.package
            .checked()
            .probabilistic_model()
            .workload(name)
            .expect("the workload is declared")
    }
}

/// `system`'s one initial state.
pub(crate) fn initial(system: &ModelSystem<'_>) -> ModelSimState {
    let [state] = <[_; 1]>::try_from(
        crate::simulation::test_route::with_ctx(|ctx| system.try_initial(ctx))
            .expect("one initial state is admitted"),
    )
    .expect("one initial state");
    state
}

/// The value of the one object's field `field` at `state`.
pub(crate) fn field(state: &ModelSimState, field: &str) -> filament_exact::Value {
    let suffix = format!("/{field}");
    state
        .state()
        .populations
        .values()
        .flat_map(|objects| objects.values())
        .flat_map(|object| object.fields.iter())
        .find(|(key, _)| key.node.ends_with(&suffix))
        .map(|(_, value)| crate::test_support::copy(value))
        .unwrap_or_else(|| panic!("no field {field}"))
}

fn int(package: &'static str, name: &str) -> String {
    format!("ix://{package}/{name}")
}

/// ADR-024 §7.2's `Service` (see the module doc for its types), with
/// `extra` appended to its declarations.
pub(crate) fn service(extra: &str) -> Model {
    const PACKAGE: &str = "test/service";
    Model {
        package: PACKAGE,
        object: "Server",
        population: "servers",
        key: "s",
        integers: vec![("Phase", 0, 2), ("Attempts", 0, 2), ("Millis", 1, 12)],
        fields: vec![
            ("phase", int(PACKAGE, "Phase")),
            ("attempts", int(PACKAGE, "Attempts")),
        ],
        operations: vec![
            Operation {
                name: "request",
                parameters: vec![],
                modifies: vec!["phase", "attempts"],
            },
            Operation {
                name: "attempt",
                parameters: vec![("d", int(PACKAGE, "Millis")), ("ok", BOOLEAN.to_owned())],
                modifies: vec!["phase", "attempts"],
            },
            Operation {
                name: "reset",
                parameters: vec![],
                modifies: vec!["phase"],
            },
        ],
        body: format!(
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
                weight Server::reset = 1; }}\n{extra}"
        ),
        initial: json!({"phase": {"integer": "0"}, "attempts": {"integer": "0"}}),
    }
}

/// FR-187-AC-2's `Link`.
pub(crate) fn link() -> Model {
    const PACKAGE: &str = "test/link";
    let send = |name| Operation {
        name,
        parameters: vec![("lost", BOOLEAN.to_owned())],
        modifies: vec!["delivered", "attempts"],
    };
    let contract = |name: &str| {
        format!(
            "pre Ready_{name} using v on M::Msg::{name} {{ not self.delivered and self.attempts < 2 }}\n\
             post Sent_{name} using v on M::Msg::{name} {{ \
                self.attempts - pre(self.attempts) = 1 and self.delivered = (not lost) }}\n"
        )
    };
    Model {
        package: PACKAGE,
        object: "Msg",
        population: "msgs",
        key: "m",
        integers: vec![("Attempts", 0, 2)],
        fields: vec![
            ("delivered", BOOLEAN.to_owned()),
            ("attempts", int(PACKAGE, "Attempts")),
        ],
        operations: vec![send("send_a"), send("send_b")],
        body: format!(
            "{}{}random Msg::send_a(lost) ~ {{ true: 1, false: 9 }};\n\
             random Msg::send_b(lost) ~ {{ true: 1, false: 4 }};\n\
             terminal Stop using v on M when {{ self.delivered or self.attempts = 2 }};\n\
             workload Even on M {{ weight Msg::send_a = 1; weight Msg::send_b = 1; }}\n",
            contract("send_a"),
            contract("send_b")
        ),
        initial: json!({"delivered": {"boolean": false}, "attempts": {"integer": "0"}}),
    }
}

/// A variant of ADR-024 §7.1's `Health`: `tick(fault)` writes `healthy` and
/// a second Boolean `spare` under the postcondition `post`, with `fault`'s
/// weights `weights`.
pub(crate) fn health(post: &str, weights: &str) -> Model {
    Model {
        package: "test/health",
        object: "Node",
        population: "nodes",
        key: "n",
        integers: vec![],
        fields: vec![
            ("healthy", BOOLEAN.to_owned()),
            ("spare", BOOLEAN.to_owned()),
        ],
        operations: vec![Operation {
            name: "tick",
            parameters: vec![("fault", BOOLEAN.to_owned())],
            modifies: vec!["healthy", "spare"],
        }],
        body: format!(
            "post Tick using v on M::Node::tick {{ {post} }}\n\
             random Node::tick(fault) ~ {{ {weights} }};\n\
             workload Steady on M {{ weight Node::tick = 1; }}\n"
        ),
        initial: json!({"healthy": {"boolean": true}, "spare": {"boolean": false}}),
    }
}

/// `Health` whose `tick` leaves `spare` unconstrained: two post-states per
/// drawn `fault`.
pub(crate) fn loose_health() -> Model {
    health(
        "self.healthy = (pre(self.healthy) and not fault)",
        "true: 1, false: 9999999",
    )
}

/// `Health` whose `tick` has no post-state for `fault = true`.
pub(crate) fn blocked_health() -> Model {
    health(
        "not fault and self.healthy = pre(self.healthy) and self.spare = pre(self.spare)",
        "true: 1, false: 1",
    )
}

/// One object, one operation `name` with one Boolean parameter `x` whose
/// distribution is `support`, writing the field `up` to `x`, under a unit
/// workload.
fn one_flag(
    package: &'static str,
    object: &'static str,
    name: &'static str,
    support: &str,
) -> Model {
    Model {
        package,
        object,
        population: "items",
        key: "c",
        integers: vec![],
        fields: vec![("up", BOOLEAN.to_owned())],
        operations: vec![Operation {
            name,
            parameters: vec![("x", BOOLEAN.to_owned())],
            modifies: vec!["up"],
        }],
        body: format!(
            "post Writes using v on M::{object}::{name} {{ self.up = x }}\n\
             random {object}::{name}(x) ~ {{ {support} }};\n\
             workload Unit on M {{ weight {object}::{name} = 1; }}\n"
        ),
        initial: json!({"up": {"boolean": false}}),
    }
}

/// FR-188-AC-4's `Coin`: `flip(x)` with weights `true: 1, false: 3`.
pub(crate) fn coin() -> Model {
    one_flag("test/coin", "Coin", "flip", "true: 1, false: 3")
}

/// FR-188-AC-5's `Wide`: `spin(x)` with weights `true: 1, false: 2^256`.
pub(crate) fn wide() -> Model {
    one_flag(
        "test/wide",
        "Wide",
        "spin",
        "true: 1, false: \
         115792089237316195423570985008687907853269984665640564039457584007913129639936",
    )
}

/// FR-188-AC-4's `Lone`: one operation `ping` with no parameter.
pub(crate) fn lone() -> Model {
    Model {
        package: "test/lone",
        object: "Pinger",
        population: "pingers",
        key: "m",
        integers: vec![],
        fields: vec![("up", BOOLEAN.to_owned())],
        operations: vec![Operation {
            name: "ping",
            parameters: vec![],
            modifies: vec![],
        }],
        body: "workload Unit on M { weight Pinger::ping = 1; }\n".to_owned(),
        initial: json!({"up": {"boolean": false}}),
    }
}

/// The `scored` model: `pay(n: Int[0, 5], m: Int[0, 2])` with the reward
/// `score = 10 * n + m`, which reads both parameters, in slot order.
pub(crate) fn scored() -> Model {
    const PACKAGE: &str = "test/scored";
    Model {
        package: PACKAGE,
        object: "Account",
        population: "accounts",
        key: "a",
        integers: vec![("Amount", 0, 5), ("Small", 0, 2)],
        fields: vec![("up", BOOLEAN.to_owned())],
        operations: vec![Operation {
            name: "pay",
            parameters: vec![("n", int(PACKAGE, "Amount")), ("m", int(PACKAGE, "Small"))],
            modifies: vec![],
        }],
        body: "reward score on Account::pay = 10 * n + m;\n\
               workload Unit on M { weight Account::pay = 1; }\n"
            .to_owned(),
        initial: json!({"up": {"boolean": false}}),
    }
}

/// FR-187-AC-4's `refund` model: `pay(n: Int[0, 5])` with the reward
/// `refund = n - 3`.
pub(crate) fn refund() -> Model {
    const PACKAGE: &str = "test/refund";
    Model {
        package: PACKAGE,
        object: "Account",
        population: "accounts",
        key: "a",
        integers: vec![("Amount", 0, 5)],
        fields: vec![("up", BOOLEAN.to_owned())],
        operations: vec![Operation {
            name: "pay",
            parameters: vec![("n", int(PACKAGE, "Amount"))],
            modifies: vec![],
        }],
        body: "reward refund on Account::pay = n - 3;\n\
               workload Unit on M { weight Account::pay = 1; }\n"
            .to_owned(),
        initial: json!({"up": {"boolean": false}}),
    }
}

/// One object `g: Gate { up: Boolean }`, initially `up = false`, with one operation `step(x: Boolean)` writing `up`
/// under the precondition `pre` (none when empty) and the postcondition
/// `post`, `x ~ { true: 1, false: 1 }`, the workload `Unit`, and `extra`
/// appended to its declarations.
pub(crate) fn gate(pre: &str, post: &str, extra: &str) -> Model {
    let pre = if pre.is_empty() {
        String::new()
    } else {
        format!("pre Ready using v on M::Gate::step {{ {pre} }}\n")
    };
    Model {
        package: "test/gate",
        object: "Gate",
        population: "gates",
        key: "g",
        integers: vec![],
        fields: vec![("up", BOOLEAN.to_owned())],
        operations: vec![Operation {
            name: "step",
            parameters: vec![("x", BOOLEAN.to_owned())],
            modifies: vec!["up"],
        }],
        body: format!(
            "{pre}post Moved using v on M::Gate::step {{ {post} }}\n\
             random Gate::step(x) ~ {{ true: 1, false: 1 }};\n\
             workload Unit on M {{ weight Gate::step = 1; }}\n{extra}"
        ),
        initial: json!({"up": {"boolean": false}}),
    }
}
