// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-093-AC-19 (TC-416 step 11): the emission-to-admission corpus. Every
//! node family of IR's closed checked-package/v2 vocabulary
//! (`CheckedNodeKind::all()`) is classified exactly once: as a family the
//! emitter or typed timed-model writer writes and IR admits (one or more
//! rows), or as a kind FSL does not write ([`NOT_EMITTED_BY_QSL`], each with
//! its reason).
//!
//! Every fixture is emitted and read back through FSL's I2 read
//! (`read_checked_package_v2`, which runs IR's checked-package/v2 reader).
//! An admitted row asserts IR admits a node of its family in the emitted
//! package. The families each fixture hands the emitter, decoded
//! through IR's `CheckedNodeKind`, must all be row families, so a fixture
//! that starts emitting an unclassified or not-emitted kind fails. A new IR
//! kind fails until it is classified.
//!
//! Any refusal, and any omission, fails the test: it is a bug, not a row.

use filament_contract_model::{
    BoundedDomainForm, CheckedNodeKind, ClaimForm, CompositeTypeForm, CorrespondenceForm,
    ExpressionForm, FunctionForm, HybridForm, ModelForm, ProbabilisticForm, ProtocolForm,
    RelationForm, ScalarTypeForm, StateForm, TemporalForm,
};
use filament_semantic_value::checking::CheckMode;
use fsl_forms::TypeFormHead;

use super::super::extent_agreement::{package_declaring, records};
use super::variant_types::fixture as variant_fixture;
use super::*;
use crate::checked_v2::{read_checked_package_v2, V2Read, V2ReadRefusal};
use fsl_foundation::diagnostic::{StageFailure, Staged};

/// FR-108's ConfigVersion unit text and domain package (TC-469), the datum
/// `examples/config-version/spine.rs` writes its spine files from.
#[path = "../../../../examples/config-version/spine_unit.rs"]
pub(super) mod config_version_unit;
mod fr400_move_parity;
mod fr400_parity;

/// An emit fixture the corpus emits. Each reuses an emit-test fixture or
/// helper; [`FORMS_UNIT`], [`CYCLIC_EQUALITY`] and the systems-interface
/// document are the only new units, for families no other fixture writes.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Fixture {
    /// TC-416 step 1: `both`, `nb`, `h`, `f` and `t`.
    Tc416Functions,
    /// TC-416 step 5: the recursive `f` of FR-092's G4 to G6.
    RecursiveF,
    /// TC-416 step 6: `record Tree { kids: Sequence<Tree>[0, 3]; }`.
    Tree,
    /// FR-092's D1 and D5: `record Point` and `tuple Pair`.
    DeclaredTypes,
    /// TC-435: `tests/fixtures/spine-compile.native`.
    SpineCompile,
    /// TC-442: `tests/fixtures/spine-model.native` against its domain package.
    SpineModel,
    /// TC-442's spine-model unit with a `Population<M::Gadget>[3]`
    /// parameter, the form FR-093-AC-8 lowers (source text spells no
    /// `Population` type, so the function is built as a form).
    ModelPopulation,
    /// A model selection whose domain package declares an inline relationship.
    RelationshipModel,
    /// FSpec FR-375's legal row-empty model refinement.
    RefinementV2Empty,
    /// A `Reference` to the systems interface `S::Sensor` of
    /// `tests/fixtures/systems-interface.semantic-ir.json`.
    SystemsInterface,
    /// TC-469: FR-108's ConfigVersion unit against its domain package.
    ConfigVersion,
    /// TC-440: the extent-agreement records.
    ExtentRecords,
    /// TC-416 step 10: the ordered enum compared with `<`.
    OrderedEnum,
    /// TC-416 step 7: one package per application identity the golden
    /// conformance test emits.
    GoldenCases,
    /// The golden conformance test's `fadd` over `Float32[nearest-even]`.
    Float32Add,
    /// A `q(a: Length)` function beside `t`, over a `metre` unit the fixture
    /// unit's own source declares; `a * a`'s `metre^2` compound unit names the
    /// `metre` unit node, which is typed by the `Length` dimension node.
    QuantityAndT,
    /// [`FORMS_UNIT`].
    FormsUnit,
    /// [`CYCLIC_EQUALITY`].
    CyclicEquality,
    /// A function over a model variant type, FR-360 item 12.
    VariantType,
    /// TC-1021: a function whose body refers to a declared protocol, under a
    /// selected protocol profile.
    ProtocolReference,
    /// TC-1061: a protocol with two roles and a channel, whose queue the
    /// emitter generates.
    ProtocolChannels,
    /// TC-1028: `=` and `!=` over native `String`, `UUID` and `Timestamp`
    /// parameters.
    NativeScalars,
    /// TC-827: [`UNION_NODES`], a union, a construction and a `case`.
    UnionNodes,
    /// TC-524: ADR-018 §6's [`TEMPORAL_CLAUSE`] over the ConfigVersion
    /// domain package.
    TemporalClause,
    /// TC-1266: [`HYPER_CLAUSE`] over the ConfigVersion domain package.
    HyperClause,
    /// TC-1140: [`STATE_GRAPH_CLAIMS`] over the ConfigVersion domain package.
    StateGraphClaim,
    /// TC-1142: [`TERMINAL_DECLARATION`] over the ConfigVersion domain
    /// package.
    Terminal,
    /// TC-1187, TC-1220: [`HYBRID_UNIT`], hybrid models and their claims.
    Hybrid,
    /// FR-180 / FR-477: an HP-1 relation over two ConfigVersion executions.
    StepRelation,
    /// TC-1202: [`SCHEDULABILITY_UNIT`], a task set with a schedulability and a
    /// response claim.
    Schedulability,
    /// TC-1021: a record with `Map<Text, T>` fields, built as the checker
    /// declares it because source text spells no map.
    MapRecord,
    /// TC-2062: a random parameter over the abstraction fixture's domain
    /// package.
    RandomParameter,
    /// TC-2062: a workload over the ConfigVersion domain package.
    Workload,
    /// TC-2062: a `discrete` delay on a `time dense` ConfigVersion unit.
    Delay,
    /// TC-2062: a reward over the ConfigVersion domain package.
    Reward,
    /// FR-093-AC-19: a function over a domain-package object type with
    /// `Bytes` and `JsonObject` fields, the native scalars no FSL source type
    /// spells ([`opaque_scalar_unit`]).
    OpaqueScalars,
}

impl Fixture {
    /// Every fixture; each must back at least one row.
    const ALL: [Self; 36] = [
        Self::Tc416Functions,
        Self::RecursiveF,
        Self::Tree,
        Self::DeclaredTypes,
        Self::SpineCompile,
        Self::SpineModel,
        Self::ModelPopulation,
        Self::RelationshipModel,
        Self::RefinementV2Empty,
        Self::SystemsInterface,
        Self::ConfigVersion,
        Self::ExtentRecords,
        Self::OrderedEnum,
        Self::GoldenCases,
        Self::Float32Add,
        Self::QuantityAndT,
        Self::FormsUnit,
        Self::CyclicEquality,
        Self::VariantType,
        Self::ProtocolReference,
        Self::ProtocolChannels,
        Self::NativeScalars,
        Self::UnionNodes,
        Self::TemporalClause,
        Self::HyperClause,
        Self::StateGraphClaim,
        Self::Terminal,
        Self::Hybrid,
        Self::StepRelation,
        Self::Schedulability,
        Self::MapRecord,
        Self::RandomParameter,
        Self::Workload,
        Self::Delay,
        Self::Reward,
        Self::OpaqueScalars,
    ];
}

/// Quantifiers over a set, a bag and an ordered set, a predicate, a decimal
/// comparison, and record and tuple values: families no other emit fixture
/// writes.
const FORMS_UNIT: &str =
    "function qs using v(s: Set<Int[0, 9]>[0, 5]): Boolean pure { forall(x in s: x < 5) }\n\
     function qb using v(s: Bag<Int[0, 9]>[0, 5]): Boolean pure { exists(x in s: x < 5) }\n\
     function qo using v(s: OrderedSet<Int[0, 9]>[0, 5]): Boolean pure { exists(x in s: x < 5) }\n\
     predicate Positive using v(x: Int[0, 9]): Boolean { x > 0 }\n\
     function d using v(x: Decimal[-100, 100; 0, 2; nearest-even], \
     y: Decimal[-100, 100; 0, 2; nearest-even]): Boolean pure { x < y }\n\
     record P { x: Int[0, 9]; }\n\
     tuple T(Int[0, 9], Int[0, 9]);\n\
     function mk using v(a: Int[0, 9]): P pure { P { x: a } }\n\
     function mt using v(a: Int[0, 9]): T pure { T(a, a) }\n";

/// TC-1028: native `String`, `UUID` and `Timestamp` equality, the families
/// IR-800 admits.
const NATIVE_SCALARS: &str = "function eqs using v(a: String, b: String): Boolean pure { a = b }\n\
     function neu using v(a: UUID, b: UUID): Boolean pure { a != b }\n\
     function eqt using v(a: Timestamp, b: Timestamp): Boolean pure { a = b }\n";

/// TC-827: a union, a construction of one of its members and a `case` over
/// it, the families FR-320 emits.
const UNION_NODES: &str = "union Shape { Empty, Circle(Integer), Rect(Integer, Integer) }\n\
     function area using v(s: Shape): Integer pure { case s { Empty: 0; Circle(r): r; Rect(w, h): w * h; } }\n\
     function rect using v(): Shape pure { Shape::Rect(2, 3) }\n";

/// TC-524: ADR-018 §6's liveness clause under weak fairness, after the
/// infinite-trace profile `t` and the ConfigVersion model selection: the
/// `temporal`/`temporal_clause`, `temporal`/`formula` and
/// `temporal`/`fairness` families FR-337 emits.
const TEMPORAL_CLAUSE: &str = "profile t = \"filament.temporal.infinite-trace/v1\";\n\
     model Config = \"example/config-version\";\n\
     temporal ReachesTwo using t over (c: Config::ConfigVersion) clock \"model-steps\" on origin {\n\
     fair weak each Config::ConfigVersion::attemptUpdate;\n\
     always eventually holds(c.versionNumber = 2)\n\
     }\n";

/// FR-488: a hyper clause over `behaviours`, with a fairness constraint, a
/// `match` conjunct and a `holds` atom, emitting the `claim`/`hyperproperty`
/// family and its `temporal`/`temporal_clause` body wrapper.
const HYPER_CLAUSE: &str = "profile t = \"filament.temporal.infinite-trace/v1\";\n\
     model Config = \"example/config-version\";\n\
     hyper Same using t over behaviours (c: Config::ConfigVersion) \
     forall trace a of Config fair weak each Config::ConfigVersion::attemptUpdate; \
     forall trace b of Config \
     match { a.step.op = b.step.op } \
     { always holds(c.versionNumber @ a = c.versionNumber @ b) }\n";

/// FR-410: ADR-022 section 7's three forms over the ConfigVersion domain
/// package, a claim with no `over`, and an `always possible` claim written
/// with and without `from`, emitting the `claim`/`state_graph` family.
const STATE_GRAPH_CLAIMS: &str = "model Config = \"example/config-version\";\n\
     possible ReachesTwo using v over (c: Config::ConfigVersion) { c.versionNumber = 2 }\n\
     always possible CanStillWin using v over (c: Config::ConfigVersion) \
     from (c.versionNumber != 0) { c.versionNumber = 2 }\n\
     always possible Open using v over (c: Config::ConfigVersion) { c.versionNumber = 2 }\n\
     unique path InOneWay using v over (c: Config::ConfigVersion) \
     from (c.versionNumber = 0) to (c.versionNumber = 2);\n\
     possible Anything using v { true }\n";

/// A model `terminal when` declaration over the ConfigVersion domain
/// package, emitting the `temporal`/`terminal` family.
const TERMINAL_DECLARATION: &str = "model Config = \"example/config-version\";\n\
     terminal Done using v on Config when { self.versionNumber = 3 };\n";

/// Structural equality over TC-416's recursive `Tree`, the STD-129 case: a
/// recursive compared type that reaches no `Text`, so it has no leaves
/// (FR-093-AC-11).
const CYCLIC_EQUALITY: &str = "record Tree { kids: Sequence<Tree>[0, 3]; }\n\
    function same using v(a: Tree, b: Tree): Boolean pure { a = b }\n";

/// The FR-360 domain package, whose variant types the `VariantType` fixture
/// names, with the process `Fulfilment` declaring the operation `start`: its
/// FR-496 row names the process's node, so the package emits it (FR-094).
static VARIANT_DOCUMENT: std::sync::LazyLock<Vec<u8>> = std::sync::LazyLock::new(|| {
    let mut document = variant_fixture::document();
    let fulfilment = document["types"]
        .as_array_mut()
        .expect("the fixture declares types")
        .iter_mut()
        .find(|declaration| declaration["displayName"] == "Fulfilment")
        .expect("the fixture declares the process Fulfilment");
    let start = variant_fixture::id("Fulfilment/start");
    fulfilment["operations"] = json!([{
        "identity": start, "name": "start", "params": [], "pre": [], "post": [],
        "frame": {"modifies": [], "creates": [], "deletes": []},
        "origin": {"generated": {
            "generatorIdentity": start,
            "generatorVersion": "1.0.0",
            "inputIdentities": [start],
        }},
    }]);
    crate::emit::tests::wire_bytes(&document).expect("the fixture serializes")
});

/// The domain package declaring the systems interface `Sensor`.
const SYSTEMS_DOCUMENT: &[u8] =
    include_bytes!("../../../../tests/fixtures/systems-interface.semantic-ir.json");

/// The domain package used to prove relationship model nodes are emitted and
/// admitted through IR's checked-package/v2 reader.
const RELATIONSHIP_MODEL_DOCUMENT: &[u8] =
    include_bytes!("../../../../tests/fixtures/spine-model-relationship.semantic-ir.json");

/// The complete-V1 header shared by every model source unit below.
const COMPLETE_V1_HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.model.complete/v1\";\n";

/// ADR-026 section 12's `Ctl` task set with a schedulability claim and a
/// response claim, after the complete-V1 header.
const SCHEDULABILITY_UNIT: &str = "profile t = \"filament.temporal.complete/v1\";\n\
     dimension Time;\n\
     unit ms : Time = rational(1, 1);\n\
     taskset Ctl {\n\
     task a periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo;\n\
     task b periodic 6 ms deadline 6 ms wcet 2 ms priority 2 lo;\n\
     }\n\
     schedulable CtlFp on Ctl under fixed_priority;\n\
     response R on Ctl.b <= 6 ms under fixed_priority;\n";

/// FR-447's use case: `Braking2` with its two initial entries, and the
/// `Slows` and `Recent` claims over it, after [`COMPLETE_V1_HEADER`].
const HYBRID_UNIT: &str = "profile p = \"filament.temporal.infinite-trace/v1\";\n\
     profile t = \"filament.temporal.timed/v1\";\n\
     dimension Time;\n\
     unit s : Time = rational(1, 1);\n\
     unit ms : Time = rational(1, 1000) * s;\n\
     hybrid Braking2 using p {\n\
       initial {\n\
         mode Moving when { v = 20 and a >= 1 and a <= 2 and t = 0 };\n\
         mode Stopped when { v = 0 and t = 0 };\n\
       }\n\
       mode Moving invariant { v >= 0 and v <= 20 and a >= 1 and a <= 2 }\n\
         flow { v' = -a; a' = 0; t' = 1; }\n\
         transition to Stopped when { v = 0 } reset { v = 0 and a >= 1 };\n\
       mode Stopped invariant { v = 0 }\n\
         flow { v' = 0; a' = 0; t' = 1; }\n\
     }\n\
     temporal Slows using t over (h: Braking2) clock \"model-time\"\n\
         on each (q: Braking2) when (q.v > 10) {\n\
       fair Moving::Stopped;\n\
       capture v0: Rational[0, 20; 1, 1] = q.v;\n\
         eventually [0 s, 10500 ms] holds(h.v < v0 and h.v <= 10)\n\
     }\n\
     temporal Recent using p over (h: Braking2) clock \"model-steps\" on origin {\n\
       once [0, 2] holds(h.v = 20)\n\
     }\n";

/// The relationship model source after [`COMPLETE_V1_HEADER`].
const RELATIONSHIP_MODEL_UNIT: &str = "model M = \"acme/orders\";\n\
     function keep using v(g: M::Widget): M::Widget pure { g }\n";

/// The systems-interface model source after [`COMPLETE_V1_HEADER`].
const SYSTEMS_INTERFACE_UNIT: &str = "model S = \"acme/systems\";\n\
     function keep using v(s: S::Sensor): S::Sensor pure { s }\n";

/// One package of a fixture, checked, linked and emitted, with the domain
/// package documents its read needs as evidence.
struct Emitted {
    package: CheckedPackage,
    emission: Emission,
    documents: Vec<Vec<u8>>,
}

impl Emitted {
    /// `package` emitted placing each occurrence at its form span.
    fn placed(package: CheckedPackage, documents: Vec<&'static [u8]>) -> Self {
        Self::placed_owned(package, documents.into_iter().map(<[u8]>::to_vec).collect())
    }

    /// `package` emitted against dynamically assembled model documents.
    fn placed_owned(package: CheckedPackage, documents: Vec<Vec<u8>>) -> Self {
        Self {
            emission: emit_checked(&package).expect("the fixture emits"),
            package,
            documents,
        }
    }

    /// `package` emitted placing every occurrence at the whole fixture
    /// unit, for packages built from forms without spans.
    fn whole(package: CheckedPackage, documents: Vec<&'static [u8]>) -> Self {
        Self {
            emission: emit(&package),
            package,
            documents: documents.into_iter().map(<[u8]>::to_vec).collect(),
        }
    }
}

impl Fixture {
    /// The fixture's packages, each checked, linked and emitted.
    fn emit(self) -> Vec<Emitted> {
        let whole = |package| Emitted::whole(package, Vec::new());
        let text =
            |declarations| Emitted::placed(package_from_text_prepared(declarations).1, Vec::new());
        let one = match self {
            Self::GoldenCases => {
                return golden::cases()
                    .into_iter()
                    .map(|case| whole(case.package))
                    .collect();
            }
            Self::Tc416Functions => whole(package(vec![both(), nb(), h(), f(), t()])),
            Self::RecursiveF => whole(recursive_f()),
            Self::Tree => whole(tree()),
            Self::MapRecord => whole(super::source_tuple_rows::map_record_package()),
            Self::DeclaredTypes => whole(declared_types(Vec::new(), Vec::new())),
            Self::SpineCompile => Emitted::placed(spine_compile_package(), Vec::new()),
            Self::SpineModel => Emitted::placed(
                modelled(&spine_model_without(&[]), SPINE_MODEL_DOCUMENT, Vec::new()),
                vec![SPINE_MODEL_DOCUMENT],
            ),
            Self::ModelPopulation => {
                let population = TypeForm::new(TypeFormHead::Population, SPAN)
                    .with_arguments(vec![TypeForm::name("M::Gadget", SPAN)])
                    .with_bounds(vec!["3".to_owned()]);
                let pop = FunctionDeclaration::new(
                    "pop",
                    vec![("p".to_owned(), population)],
                    boolean(),
                    None,
                    Expression::boolean(true),
                );
                Emitted::whole(
                    modelled(&spine_model_without(&[]), SPINE_MODEL_DOCUMENT, vec![pop]),
                    vec![SPINE_MODEL_DOCUMENT],
                )
            }
            Self::RelationshipModel => {
                let document = RELATIONSHIP_MODEL_DOCUMENT;
                let unit = format!("{}{}", COMPLETE_V1_HEADER, RELATIONSHIP_MODEL_UNIT,);
                Emitted::placed(modelled(&unit, document, Vec::new()), vec![document])
            }
            Self::RefinementV2Empty => {
                let abstract_document = state_machine_document("example/refinement-abstract");
                let concrete_document = state_machine_document("example/refinement-concrete");
                let unit = format!(
                    "{COMPLETE_V1_HEADER}profile inf = \"filament.temporal.infinite-trace/v1\";\n\
                     model A = \"example/refinement-abstract\";\n\
                     model C = \"example/refinement-concrete\";\n\
                     refinement R using inf abstract A concrete C {{}}\n"
                );
                let documents = vec![abstract_document, concrete_document];
                Emitted::placed_owned(
                    modelled_with_documents(&unit, &documents, Vec::new()),
                    documents,
                )
            }
            Self::SystemsInterface => {
                let unit = format!("{}{}", COMPLETE_V1_HEADER, SYSTEMS_INTERFACE_UNIT,);
                Emitted::placed(
                    modelled(&unit, SYSTEMS_DOCUMENT, Vec::new()),
                    vec![SYSTEMS_DOCUMENT],
                )
            }
            Self::TemporalClause => {
                let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
                let unit = format!("{COMPLETE_V1_HEADER}{}", TEMPORAL_CLAUSE);
                Emitted::placed(modelled(&unit, document, Vec::new()), vec![document])
            }
            Self::HyperClause => {
                let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
                let unit = format!("{COMPLETE_V1_HEADER}{}", HYPER_CLAUSE);
                Emitted::placed(modelled(&unit, document, Vec::new()), vec![document])
            }
            Self::StateGraphClaim => {
                let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
                let unit = format!("{COMPLETE_V1_HEADER}{}", STATE_GRAPH_CLAIMS);
                Emitted::placed(modelled(&unit, document, Vec::new()), vec![document])
            }
            Self::Terminal => {
                let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
                let unit = format!("{COMPLETE_V1_HEADER}{}", TERMINAL_DECLARATION);
                Emitted::placed(modelled(&unit, document, Vec::new()), vec![document])
            }
            Self::Hybrid => text(HYBRID_UNIT),
            Self::Schedulability => text(SCHEDULABILITY_UNIT),
            Self::StepRelation => Emitted::placed_owned(
                CheckedPackage::link(super::step_relation::checked_graph()),
                vec![super::step_relation::document().to_vec()],
            ),
            Self::ConfigVersion => {
                let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
                let unit = config_version_unit::unit_text();
                Emitted::placed(modelled(&unit, document, Vec::new()), vec![document])
            }
            Self::RandomParameter => {
                let (document, package) = super::probabilistic::random_parameter_package();
                Emitted::placed_owned(package, vec![document])
            }
            Self::Workload => Emitted::placed(
                super::probabilistic::workload_package("weight ConfigVersion::attemptUpdate = 1;"),
                vec![config_version_unit::DOMAIN_PACKAGE.as_bytes()],
            ),
            Self::Delay => {
                let (document, package) = super::probabilistic::delay_package(
                    "delay ConfigVersion::attemptUpdate ~ discrete { 1 ms: 9, 3 ms: 1 };",
                );
                Emitted::placed_owned(package, vec![document])
            }
            Self::Reward => Emitted::placed(
                super::probabilistic::reward_package(
                    "reward cost on ConfigVersion::attemptUpdate = 1;",
                ),
                vec![config_version_unit::DOMAIN_PACKAGE.as_bytes()],
            ),
            Self::ExtentRecords => whole(package_declaring(
                TypeEnvironment::new(records(), []).expect("FR-143 admits the records"),
            )),
            Self::OrderedEnum => text(ORDERED_COMPARISON),
            Self::Float32Add => whole(golden::float_add_of(BuiltinType::Float32, "nearest-even")),
            Self::QuantityAndT => {
                let (units, metre) = source_metre_units();
                whole(q_and_t_package_over(units, metre))
            }
            Self::FormsUnit => text(FORMS_UNIT),
            Self::CyclicEquality => text(CYCLIC_EQUALITY),
            Self::NativeScalars => text(NATIVE_SCALARS),
            Self::UnionNodes => text(UNION_NODES),
            Self::OpaqueScalars => {
                let (unit, document) = opaque_scalar_unit();
                Emitted::placed_owned(
                    modelled_with_documents(&unit, std::slice::from_ref(&document), Vec::new()),
                    vec![document],
                )
            }
            Self::VariantType => {
                let document = VARIANT_DOCUMENT.as_slice();
                let unit = format!(
                    "{COMPLETE_V1_HEADER}model M = {package:?};\n\
                     function keep using v(t: M::Tier): M::Tier pure {{ t }}\n",
                    package = variant_fixture::PACKAGE,
                );
                Emitted::placed(modelled(&unit, document, Vec::new()), vec![document])
            }
            Self::ProtocolChannels => Emitted::placed(
                modelled(
                    &super::protocol_reference::channel_unit(),
                    SPINE_MODEL_DOCUMENT,
                    Vec::new(),
                ),
                vec![SPINE_MODEL_DOCUMENT],
            ),
            Self::ProtocolReference => Emitted::placed(
                modelled(
                    &super::protocol_reference::reference_unit(),
                    SPINE_MODEL_DOCUMENT,
                    Vec::new(),
                ),
                vec![SPINE_MODEL_DOCUMENT],
            ),
        };
        vec![one]
    }
}

/// The spine fixture's object package with one minimal, independent state
/// machine added, under `package`'s identity.
fn state_machine_document(package: &str) -> Vec<u8> {
    with_state_machine(SPINE_MODEL_DOCUMENT, "acme/orders", package)
}

/// The document `base`, its identity `from` renamed `package`, with one
/// minimal, independent state machine added.
fn with_state_machine(base: &[u8], from: &str, package: &str) -> Vec<u8> {
    let base = String::from_utf8(base.to_vec()).expect("fixture UTF-8");
    let base = base.replace(from, package);
    let mut document: serde_json::Value =
        serde_json::from_str(&base).expect("the spine model document is JSON");
    let identity = format!("ix://{package}/Lifecycle");
    let state_identity = format!("ix://{package}/Lifecycle/Idle");
    let operation_identity = format!("ix://{package}/Lifecycle/tick");
    let transition_identity = format!("ix://{package}/Lifecycle/tick_transition");
    let origin = |identity: &str| {
        json!({"generated": {
            "generatorIdentity": identity,
            "generatorVersion": "1.0.0",
            "inputIdentities": [identity]
        }})
    };
    document["constructs"]
        .as_array_mut()
        .expect("constructs")
        .push(json!({
            "kind": {"module": package, "name": "state_machine"},
            "moduleVersion": "1.0.0",
            "construct": {
                "identity": "none", "shape": "record",
                "members": {"states": "required", "transitions": "required"},
                "meaning": fsl_semantics::model::intake::meaning::STATE_MACHINE
            }
        }));
    document["types"]
        .as_array_mut()
        .expect("types")
        .push(json!({
            "identity": identity,
            "displayName": "Lifecycle",
            "kind": {"module": package, "name": "state_machine"},
            "roles": [],
            "origin": origin(&identity),
            "constraints": [],
            "extensions": [],
            "unknownPolicy": "reject",
            "supertypes": [],
            "fields": [],
            "clauses": [],
            "operations": [{
                "identity": operation_identity,
                "name": "tick",
                "params": [], "pre": [], "post": [],
                "frame": {"modifies": [], "creates": [], "deletes": []},
                "origin": origin(&operation_identity)
            }],
            "states": [{"identity": state_identity, "name": "Idle", "origin": origin(&state_identity)}],
            "transitions": [{
                "identity": transition_identity,
                "from": state_identity,
                "to": state_identity,
                "trigger": operation_identity,
                "emits": [],
                "origin": origin(&transition_identity)
            }]
        }));
    crate::emit::tests::wire_bytes(&document).expect("the state-machine model serializes")
}

/// FR-093-AC-19: no FSL source type spells `Bytes` or `JsonObject`, but a
/// domain package's object type may declare fields of them. A model
/// declaration node carries no field types, but an expression that reads such
/// a field has its type, which lowering writes as its bare scalar node. The
/// spine fixture's object package under `acme/opaque`, its first type given
/// a `Bytes` and a `JsonObject` field, with a unit whose function binds both
/// fields.
fn opaque_scalar_unit() -> (String, Vec<u8>) {
    let package = "acme/opaque";
    let base = String::from_utf8(SPINE_MODEL_DOCUMENT.to_vec()).expect("fixture UTF-8");
    let mut document: serde_json::Value =
        serde_json::from_str(&base.replace("acme/orders", package))
            .expect("the spine model document is JSON");
    let owner = document["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|declared| {
            declared["fields"]
                .as_array()
                .is_some_and(|fields| !fields.is_empty())
        })
        .expect("a type with a field");
    let name = owner["displayName"]
        .as_str()
        .expect("a display name")
        .to_owned();
    let fields = owner["fields"].as_array_mut().expect("fields");
    let template = fields[0].clone();
    for (field, native) in [("payload", "Bytes"), ("metadata", "JsonObject")] {
        let mut declared = template.clone();
        let identity = format!("ix://{package}/{name}/{field}");
        declared["identity"] = json!(identity);
        declared["name"] = json!(field);
        declared["typeRef"] = json!(format!("ix://filament/native/{native}"));
        declared["origin"]["generated"]["inputIdentities"] = json!([identity]);
        fields.push(declared);
    }
    let unit = format!(
        "{COMPLETE_V1_HEADER}model M = {package:?};\n\
         function opaque using v(o: M::{name}): Boolean pure {{ let p = deref(o).payload in let m = deref(o).metadata in true }}\n"
    );
    let document =
        crate::emit::tests::wire_bytes(&document).expect("the opaque-scalar model serializes");
    (unit, document)
}

/// `unit` assembled against `document`, with `functions` added, checked
/// and linked.
fn modelled(
    unit: &str,
    document: &'static [u8],
    functions: Vec<FunctionDeclaration>,
) -> CheckedPackage {
    let packages = fsl_model_intake::package_input([document]).unwrap();
    let mut declarations =
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles");
    declarations.functions.extend(functions);
    let (graph, owner) = check_prepared(declarations, CheckMode::Linked, CheckingLimits::default())
        .expect("the package checks");
    CheckedPackage::link_prepared(graph, owner).expect("the original source owner links")
}

fn modelled_with_documents(
    unit: &str,
    documents: &[Vec<u8>],
    functions: Vec<FunctionDeclaration>,
) -> CheckedPackage {
    let packages = fsl_model_intake::package_input(documents.iter().map(Vec::as_slice)).unwrap();
    let mut declarations =
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles");
    declarations.functions.extend(functions);
    let (graph, owner) = check_prepared(declarations, CheckMode::Linked, CheckingLimits::default())
        .expect("the package checks");
    CheckedPackage::link_prepared(graph, owner).expect("the original source owner links")
}

/// One family and the fixture that emits it: IR's reader admits the
/// fixture with a node of the family, and
/// when `operation` is named, a node of the family that applies it.
#[derive(Clone, Copy, Debug)]
struct Row {
    family: CheckedNodeKind,
    fixture: Fixture,
    operation: Option<&'static str>,
}

/// Every node family the emitter writes, one row each. The cyclic compared
/// type is a second row for `expression`/`binary`: an admitted case of that
/// family, not a family of its own.
fn rows() -> Vec<Row> {
    use BoundedDomainForm as B;
    use CheckedNodeKind as K;
    use CompositeTypeForm as C;
    use ExpressionForm as E;
    use Fixture as F;
    use ScalarTypeForm as S;
    let row = |family, fixture| Row {
        family,
        fixture,
        operation: None,
    };
    vec![
        row(K::ScalarType(S::Boolean), F::Tc416Functions),
        row(K::ScalarType(S::Integer), F::Tc416Functions),
        row(K::ScalarType(S::Rational), F::GoldenCases),
        row(K::ScalarType(S::Decimal), F::FormsUnit),
        row(K::ScalarType(S::Float32), F::Float32Add),
        row(K::ScalarType(S::Float64), F::GoldenCases),
        row(K::ScalarType(S::Text), F::Tc416Functions),
        row(K::ScalarType(S::String), F::NativeScalars),
        row(K::ScalarType(S::Uuid), F::NativeScalars),
        row(K::ScalarType(S::Timestamp), F::NativeScalars),
        row(K::ScalarType(S::Bytes), F::OpaqueScalars),
        row(K::ScalarType(S::JsonObject), F::OpaqueScalars),
        row(K::ScalarType(S::Enum), F::OrderedEnum),
        row(K::ScalarType(S::Dimension), F::QuantityAndT),
        row(K::ScalarType(S::Unit), F::QuantityAndT),
        row(K::ScalarType(S::CompoundUnit), F::QuantityAndT),
        row(K::CompositeType(C::Option), F::ConfigVersion),
        row(K::CompositeType(C::Sequence), F::Tree),
        row(K::CompositeType(C::Map), F::MapRecord),
        row(K::CompositeType(C::Set), F::FormsUnit),
        row(K::CompositeType(C::Bag), F::FormsUnit),
        row(K::CompositeType(C::OrderedSet), F::FormsUnit),
        row(K::CompositeType(C::Record), F::Tree),
        row(K::CompositeType(C::Tuple), F::DeclaredTypes),
        row(K::CompositeType(C::Union), F::UnionNodes),
        row(K::CompositeType(C::Reference), F::SpineModel),
        row(K::BoundedDomain(B::IntegerRange), F::RecursiveF),
        row(K::BoundedDomain(B::RationalRange), F::GoldenCases),
        row(K::BoundedDomain(B::DecimalRange), F::FormsUnit),
        row(K::BoundedDomain(B::FloatRounding), F::GoldenCases),
        row(K::BoundedDomain(B::TextBounds), F::GoldenCases),
        row(K::BoundedDomain(B::CollectionBounds), F::ExtentRecords),
        row(K::BoundedDomain(B::ModelPopulation), F::ModelPopulation),
        row(K::Value(ValueForm::Literal), F::Tc416Functions),
        row(K::Value(ValueForm::EnumValue), F::OrderedEnum),
        row(K::Value(ValueForm::RecordValue), F::FormsUnit),
        row(K::Value(ValueForm::TupleValue), F::FormsUnit),
        row(K::Value(ValueForm::UnionValue), F::UnionNodes),
        row(K::Value(ValueForm::Parameter), F::Tc416Functions),
        row(K::Expression(E::Call), F::Tc416Functions),
        row(K::Expression(E::Unary), F::ConfigVersion),
        row(K::Expression(E::Binary), F::Tc416Functions),
        row(K::Expression(E::Case), F::UnionNodes),
        Row {
            family: K::Expression(E::Binary),
            fixture: F::CyclicEquality,
            operation: Some("filament.op.structural.eq"),
        },
        row(K::Expression(E::Conditional), F::Tc416Functions),
        row(K::Expression(E::Let), F::Tc416Functions),
        row(K::Expression(E::Quantify), F::FormsUnit),
        row(K::Expression(E::Collection), F::GoldenCases),
        row(K::Expression(E::Conversion), F::RecursiveF),
        row(K::Expression(E::Query), F::SpineCompile),
        row(K::Expression(E::PreRead), F::ConfigVersion),
        row(K::Expression(E::PresenceRead), F::ConfigVersion),
        row(K::Expression(E::ValueRead), F::ConfigVersion),
        row(K::Expression(E::Deref), F::SpineModel),
        row(K::Expression(E::Reachability), F::ConfigVersion),
        row(K::Function(FunctionForm::PureFunction), F::Tc416Functions),
        row(K::Function(FunctionForm::Predicate), F::FormsUnit),
        row(K::Function(FunctionForm::RecursiveFunction), F::RecursiveF),
        row(K::Model(ModelForm::ObjectType), F::SpineModel),
        row(K::Model(ModelForm::ModelRoot), F::SpineModel),
        row(K::Model(ModelForm::StateMachine), F::RefinementV2Empty),
        row(K::Model(ModelForm::Process), F::VariantType),
        row(K::Model(ModelForm::SystemsInterface), F::SystemsInterface),
        row(K::Model(ModelForm::VariantType), F::VariantType),
        row(K::Model(ModelForm::RecordValueType), F::VariantType),
        row(
            K::Relation(RelationForm::Relationship),
            F::RelationshipModel,
        ),
        row(K::Relation(RelationForm::Refinement), F::RefinementV2Empty),
        row(K::State(StateForm::StateClause), F::ConfigVersion),
        row(K::Claim(ClaimForm::OperationContract), F::ConfigVersion),
        row(K::State(StateForm::Frame), F::ConfigVersion),
        row(K::State(StateForm::OperationAnchor), F::ConfigVersion),
        row(
            K::Protocol(ProtocolForm::ProtocolClause),
            F::ProtocolReference,
        ),
        row(
            K::Protocol(ProtocolForm::ProtocolReference),
            F::ProtocolReference,
        ),
        row(K::Protocol(ProtocolForm::Role), F::ProtocolReference),
        row(K::Protocol(ProtocolForm::Channel), F::ProtocolChannels),
        row(K::Protocol(ProtocolForm::Queue), F::ProtocolChannels),
        row(K::Protocol(ProtocolForm::Control), F::ProtocolReference),
        row(K::Protocol(ProtocolForm::Obligation), F::ProtocolReference),
        row(K::Temporal(TemporalForm::TemporalClause), F::TemporalClause),
        row(K::Temporal(TemporalForm::Formula), F::TemporalClause),
        row(K::Temporal(TemporalForm::Fairness), F::TemporalClause),
        row(K::Claim(ClaimForm::Hyperproperty), F::HyperClause),
        row(K::Claim(ClaimForm::StateGraph), F::StateGraphClaim),
        row(K::Claim(ClaimForm::StepRelation), F::StepRelation),
        row(K::Claim(ClaimForm::Schedulability), F::Schedulability),
        // `area`'s `w * h` is a scalar claim site (FR-062); TC-416's functions hold none.
        row(K::Claim(ClaimForm::ValueValidity), F::UnionNodes),
        row(K::Temporal(TemporalForm::Terminal), F::Terminal),
        row(K::Hybrid(HybridForm::Model), F::Hybrid),
        row(K::Hybrid(HybridForm::Mode), F::Hybrid),
        row(K::Hybrid(HybridForm::Transition), F::Hybrid),
        row(
            K::Probabilistic(ProbabilisticForm::RandomParameter),
            F::RandomParameter,
        ),
        row(K::Probabilistic(ProbabilisticForm::Workload), F::Workload),
        row(
            K::Probabilistic(ProbabilisticForm::DelayDistribution),
            F::Delay,
        ),
        row(K::Probabilistic(ProbabilisticForm::Reward), F::Reward),
    ]
}

/// Every IR node kind neither FSL's emitter nor typed timed-model writer writes.
const NOT_EMITTED_BY_QSL: &[(CheckedNodeKind, &str)] = {
    use CheckedNodeKind as K;
    const NO_RECORD_FORM: &str = "lowering's record_form maps only object types, systems interfaces, record value types and variant types to model nodes";
    const NO_TAG: &str = "lowering builds no node of this tag";
    &[
        (
            K::ScalarType(ScalarTypeForm::ClockReference),
            "FSL lowers no clock-reference type node",
        ),
        (
            K::Expression(ExpressionForm::PlaceReference),
            "FSL lowers no place-reference expression node",
        ),
        (
            K::ScalarType(ScalarTypeForm::BoundedQuantity),
            "lowering refuses a bounded quantity type: no checked type node carries one",
        ),
        (
            K::CompositeType(CompositeTypeForm::Alias),
            "an alias resolves to its target type's node",
        ),
        (
            K::Value(ValueForm::CollectionValue),
            "a collection literal lowers to an expression/collection node, and a constant \
             Value::Collection is refused as UnbuiltLiteral",
        ),
        (
            K::Value(ValueForm::OptionValue),
            "lowering builds no option literal (UnbuiltLiteral)",
        ),
        (
            K::Value(ValueForm::MapValue),
            "the emitter builds no MapValue literal node yet",
        ),
        (
            K::Expression(ExpressionForm::Reference),
            "a name read lowers to a reference term, not a node",
        ),
        (K::Model(ModelForm::ModelImport), NO_RECORD_FORM),
        (K::Model(ModelForm::ValueType), NO_RECORD_FORM),
        (K::Model(ModelForm::EventType), NO_RECORD_FORM),
        (K::Model(ModelForm::PersistenceInterface), NO_RECORD_FORM),
        (K::Model(ModelForm::Namespace), NO_RECORD_FORM),
        (K::Model(ModelForm::SystemsPart), NO_RECORD_FORM),
        (K::Model(ModelForm::SystemsPort), NO_RECORD_FORM),
        (K::Model(ModelForm::SystemsConnection), NO_RECORD_FORM),
        (K::Model(ModelForm::SystemsAllocation), NO_RECORD_FORM),
        (K::Relation(RelationForm::Population), NO_RECORD_FORM),
        (K::Relation(RelationForm::Membership), NO_RECORD_FORM),
        (K::Relation(RelationForm::CausalRelation), NO_RECORD_FORM),
        (
            K::Relation(RelationForm::Induction),
            "FSL retains checked inductions in semantics but lowers no induction relation node",
        ),
        (K::State(StateForm::Transition), NO_TAG),
        (K::State(StateForm::Snapshot), NO_TAG),
        (K::Temporal(TemporalForm::Clock), NO_TAG),
        (K::Temporal(TemporalForm::Window), NO_TAG),
        (K::Temporal(TemporalForm::Activation), NO_TAG),
        (K::Temporal(TemporalForm::Deadline), NO_TAG),
        (
            K::Temporal(TemporalForm::MonitorPlan),
            "FSL does not emit monitor-plan IR nodes yet",
        ),
        (K::Protocol(ProtocolForm::Compensation), NO_TAG),
        (
            K::Protocol(ProtocolForm::StepRead),
            "no admission fixture here; the fsl-conformance step-read case emits it (QSL-4235)",
        ),
        (
            K::Protocol(ProtocolForm::StepIdentityType),
            "no admission fixture here; the fsl-conformance step-read case emits it (QSL-4235)",
        ),
        (K::Claim(ClaimForm::VerificationClaim), NO_TAG),
        (K::Claim(ClaimForm::AnalysisClaim), NO_TAG),
        (K::Claim(ClaimForm::SynthesisRequest), NO_TAG),
        (
            K::Claim(ClaimForm::ProbabilisticClaim),
            "lowering builds no probabilistic claim node yet",
        ),
        (
            K::ScalarType(ScalarTypeForm::CarriedQuantity),
            "lowering builds no carried-quantity scalar type node yet",
        ),
        (K::Correspondence(CorrespondenceForm::SourceLocus), NO_TAG),
        (
            K::Correspondence(CorrespondenceForm::ModelCorrespondence),
            NO_TAG,
        ),
        (K::Correspondence(CorrespondenceForm::BindingRole), NO_TAG),
        (
            K::Correspondence(CorrespondenceForm::AbstractionRelation),
            NO_TAG,
        ),
        (
            K::Correspondence(CorrespondenceForm::ProfileCorrespondence),
            NO_TAG,
        ),
        (
            K::Correspondence(CorrespondenceForm::ImplementationGuarantee),
            "written from a `guarantee` declaration, not lowered; `emit::tests::guarantee` reads it",
        ),
        (
            K::Correspondence(CorrespondenceForm::ComponentComposition),
            "written from a `compose` declaration, not lowered; `emit::tests::composition` reads it",
        ),
    ]
};

/// Each checked node's family, decoded through IR's `CheckedNodeKind`, with
/// the nodes of that family.
fn families(package: &CheckedPackage) -> BTreeMap<CheckedNodeKind, Vec<CheckedNodeId>> {
    let mut families: BTreeMap<CheckedNodeKind, Vec<CheckedNodeId>> = BTreeMap::new();
    for node in package.checker_record().semantic_graph().nodes() {
        let kind = CheckedNodeKind::decode(ir_tag(node.node_tag()), node.semantic_form())
            .unwrap_or_else(|| {
                panic!(
                    "{:?}/{} is no IR v2 family",
                    node.node_tag(),
                    node.semantic_form()
                )
            });
        families.entry(kind).or_default().push(node_id(node.key()));
    }
    families
}

/// FSL's I2 read of `emitted`, with the lock's required features and the
/// fixture's domain package documents as
/// evidence.
fn read(emitted: &Emitted) -> Result<V2Read, StageFailure<V2ReadRefusal>> {
    read_bytes(emitted, emitted.emission.package.bytes())
}

/// [`read`] over `bytes` in place of the emitted package bytes.
fn read_bytes(emitted: &Emitted, bytes: &[u8]) -> Result<V2Read, StageFailure<V2ReadRefusal>> {
    let mut evidence = read_evidence(&emitted.emission);
    for document in &emitted.documents {
        evidence
            .insert_domain_package_document(package_identity(document), document.to_vec())
            .expect("a fresh evidence key");
    }
    read_checked_package_v2(bytes, library(), V2ReadLimits::fixture(), &evidence)
        .map(Staged::into_value)
}

/// A selected population's artifact id admits hyphens under FSpec FR-154;
/// its document is checked at the generated model root before graph admission.
#[trace("FR-093-AC-19", "FSpec-FR-154", "FSpec-FR-322-AC-132")]
#[test]
fn config_version_with_a_hyphenated_population_emits_and_is_admitted() {
    let mut document: Value = serde_json::from_str(config_version_unit::DOMAIN_PACKAGE).unwrap();
    let mut second = document["populations"][0].clone();
    let identity = format!("{}-second", second["identity"].as_str().unwrap());
    second["identity"] = json!(identity);
    second["displayName"] = json!(identity);
    second["origin"]["generated"]["generatorIdentity"] = json!(identity);
    second["origin"]["generated"]["inputIdentities"] = json!([identity]);
    document["populations"].as_array_mut().unwrap().push(second);
    let documents = vec![serde_json::to_vec(&document).unwrap()];
    let unit = format!(
        "{COMPLETE_V1_HEADER}\
         model Config = {:?};\n\
         function keep using v(x: Config::ConfigVersion): Config::ConfigVersion pure {{ x }}\n",
        config_version_unit::PACKAGE_IDENTITY
    );
    let package = modelled_with_documents(&unit, &documents, Vec::new());
    let emitted = Emitted::placed_owned(package, documents);
    assert!(emitted.emission.omitted.is_empty());
    let read = read(&emitted).expect("the strict reader admits the genuine source emission");
    let graph = read.admitted.resolved_graph();
    let mut roots = graph.nodes.iter().filter(|node| {
        node.node_tag.as_ref() == "model" && node.semantic_form.as_ref() == "model_root"
    });
    let root = roots.next().expect("the selected ConfigVersion model root");
    assert!(roots.next().is_none(), "one root for the selected model");
    assert_eq!(
        root.owner,
        Some(filament_contract_model::CheckedNodeOwner::ModelRoot {
            identity: config_version_unit::PACKAGE_IDENTITY.into(),
        })
    );
    assert_eq!(
        root.node_id.package.as_ref(),
        config_version_unit::PACKAGE_IDENTITY
    );
    assert_eq!(root.semantic_type, root.node_id);
}

/// A selected object declaration remains valid reference data, but cannot
/// replace the selected model root in a terminal's target role.
#[trace("FSpec-FR-476-AC-4")]
#[test]
fn a_terminal_object_type_target_has_the_same_native_refusal_on_both_routes() {
    let mut emitted = Fixture::Terminal
        .emit()
        .pop()
        .expect("one terminal fixture");
    assert!(
        read(&emitted).is_ok(),
        "the model-root terminal is admitted"
    );
    let mut wire = wire(&emitted.emission);
    let object = nodes(&wire)
        .iter()
        .find(|node| node["node_tag"] == "model" && node["semantic_form"] == "object_type")
        .expect("the selected object's declaration")["node_id"]
        .clone();
    let position = nodes(&wire)
        .iter()
        .position(|node| node["node_tag"] == "temporal" && node["semantic_form"] == "terminal")
        .expect("the terminal node");
    let graph = WireGraph::of_package_value(&wire).expect("structural graph");
    let terminal = &mut wire["semantic_graph"]["nodes"][position];
    assert_eq!(terminal["body"]["members"][0]["name"], "model");
    let model = terminal["body"]["members"][0]["value"]["target"].clone();
    terminal["body"]["members"][0]["value"]["target"] = object.clone();
    let dependencies = terminal["dependencies"]
        .as_array_mut()
        .expect("dependencies");
    dependencies.retain(|dependency| *dependency != model);
    if !dependencies.contains(&object) {
        dependencies.push(object);
    }
    dependencies.sort_by_key(|dependency| {
        graph
            .key_in_row(
                position,
                &serde_json::from_value(dependency.clone()).expect("typed id"),
            )
            .expect("local node")
    });
    let bytes = jcs(&wire);
    let bare =
        read_bytes(&emitted, &bytes).expect_err("object_type is not a terminal model target");
    let V2ReadRefusal::Envelope { refusal: bare, .. } =
        bare.into_refused().expect("native refusal")
    else {
        panic!("the native reader must own the target refusal");
    };
    assert_eq!(
        bare.code,
        filament_contract_model::CheckedPackageRefusalCode::InvalidModelBinding
    );
    assert_eq!(
        bare.cause,
        Some(filament_contract_model::CheckedPackageRefusalCause::MalformedDeclaration)
    );
    let pointer = format!("/semantic_graph/nodes/{position}/body/members/0/value/target");
    assert!(bare.loci.iter().any(|locus| {
        locus
            .path
            .as_ref()
            .is_some_and(|path| path.as_str() == pointer)
    }));
    let identity = emitted.emission.package.identity().clone();
    emitted.emission.package =
        EmittedPackage::new(&identity.name, &identity.lock, |_| Ok::<_, ()>(bytes))
            .expect("package");
    let documents = fsl_model_intake::package_input(emitted.documents.iter().map(Vec::as_slice))
        .expect("the emitted package documents admit");
    let source = crate::read_evaluation_emission(
        &emitted.package,
        &emitted.emission,
        library(),
        &documents,
        V2ReadLimits::fixture(),
        crate::EmitLimits::fixture(),
        crate::SourceWitnessSupplier::new(&emitted.emission),
    )
    .err()
    .expect("source-backed admission uses the same reader");
    let crate::ImportViewRefusal::Read { refusal, .. } = source else {
        panic!("the native reader must own source-backed refusal");
    };
    let V2ReadRefusal::Envelope {
        refusal: source, ..
    } = (*refusal).into_refused().expect("native refusal")
    else {
        panic!("the native reader must retain its envelope");
    };
    assert_eq!(source.code, bare.code);
    assert_eq!(source.cause, bare.cause);
    assert_eq!(source.loci, bare.loci);
}

/// One emitted package of a fixture and what FSL's I2 read made of it.
struct Outcome {
    emitted: Emitted,
    families: BTreeMap<CheckedNodeKind, Vec<CheckedNodeId>>,
    read: Result<V2Read, StageFailure<V2ReadRefusal>>,
}

impl Outcome {
    /// The checked node `node`.
    fn node(&self, node: &CheckedNodeId) -> Option<&SemanticNode> {
        self.emitted
            .package
            .checker_record()
            .semantic_graph()
            .nodes()
            .find(|candidate| node_id(candidate.key()) == *node)
    }

    /// Whether `node` is an application of the operation `identity`.
    fn applies(&self, node: &CheckedNodeId, identity: &str) -> bool {
        self.node(node).is_some_and(|candidate| {
            matches!(
                candidate.body(),
                fsl_semantics::check::BodyTerm::Application(fsl_semantics::check::ApplicationTerm { operation, .. })
                    if operation.identity() == identity
            )
        })
    }
}

/// The checks of one row against its fixture's outcomes; each failure is a
/// message naming the row.
fn check_row(row: &Row, outcomes: &[Outcome], failures: &mut Vec<String>) {
    let Row {
        family,
        fixture,
        operation,
    } = *row;
    let admitted = outcomes.iter().any(|outcome| {
        outcome.read.as_ref().is_ok_and(|read| {
            read.admitted
                .resolved_graph()
                .nodes
                .iter()
                .zip(read.admitted.node_kinds())
                .any(|(node, kind)| {
                    *kind == family
                        && operation.is_none_or(|identity| {
                            read.admitted
                                .structural_key(&node.node_id)
                                .is_some_and(|key| outcome.applies(key, identity))
                        })
                })
        })
    });
    if !admitted {
        let applying = operation.map_or(String::new(), |identity| format!(" applying {identity}"));
        failures.push(format!(
            "{family:?} ({fixture:?}): IR admits no node of the family{applying}"
        ));
    }
}

/// The checks of one fixture's packages: each is admitted, and none omits
/// a node.
fn check_fixture(fixture: Fixture, rows: &[Row], outcomes: &[Outcome], failures: &mut Vec<String>) {
    if !rows.iter().any(|row| row.fixture == fixture) {
        failures.push(format!("{fixture:?}: backs no row"));
    }
    for outcome in outcomes {
        match &outcome.read {
            Ok(_) => {}
            Err(failure) => failures.push(format!("{fixture:?}: not admitted: {failure:?}")),
        }
        for omission in &outcome.emitted.emission.omitted {
            failures.push(format!("{fixture:?}: unexpected omission {omission:?}"));
        }
    }
}

/// FR-093-AC-19 (TC-416 step 11): every kind of IR's closed node-kind list
/// is classified exactly once, as admitted or not written by FSL. Each
/// row's fixture is admitted by IR's checked-package/v2 reader, through
/// FSL's I2 read, with a node of the row's
/// family (the cyclic compared type's structural equality included), and
/// no fixture emits a family without a row.
#[trace("FR-093-AC-19", "TC-416")]
#[test]
fn every_emitted_node_family_is_admitted() {
    let rows = rows();

    // Every IR kind is classified exactly once. A family with several rows,
    // such as `expression`/`binary` with the cyclic compared type, is one
    // admitted classification.
    let mut classified: BTreeMap<CheckedNodeKind, Vec<String>> = BTreeMap::new();
    let admitted: BTreeSet<CheckedNodeKind> = rows.iter().map(|row| row.family).collect();
    for family in admitted {
        classified
            .entry(family)
            .or_default()
            .push("admitted".to_owned());
    }
    for (kind, reason) in NOT_EMITTED_BY_QSL {
        classified
            .entry(*kind)
            .or_default()
            .push(format!("not emitted: {reason}"));
    }
    let all = CheckedNodeKind::all();
    // IR does not export `ExtensionForm`, so its kinds cannot be named in
    // `NOT_EMITTED_BY_QSL`; FSL writes no extension node until QSL-978.
    for kind in all
        .iter()
        .filter(|kind| matches!(kind, CheckedNodeKind::Extension(_)))
    {
        classified
            .entry(*kind)
            .or_default()
            .push("not emitted: FSL writes no extension node yet (QSL-978)".to_owned());
    }
    // `TimedModelNodes::write_nodes` writes the complete closed timed-model
    // family; its emitted-package conformance test reads the result through I2.
    for kind in all
        .iter()
        .filter(|kind| matches!(kind, CheckedNodeKind::TimedModel(_)))
    {
        classified
            .entry(*kind)
            .or_default()
            .push("admitted by the typed timed-model writer (TC-367)".to_owned());
    }
    // The timed-model writer writes a clock-reading claim predicate's node;
    // its emitted-package test reads the result through I2.
    classified
        .entry(CheckedNodeKind::Expression(ExpressionForm::ClockPredicate))
        .or_default()
        .push("admitted by the typed timed-model writer (TC-709)".to_owned());
    // FSL assembles dimension equivalences for unit conversion but lowers no
    // node for one.
    classified
        .entry(CheckedNodeKind::ScalarType(
            ScalarTypeForm::DimensionEquivalence,
        ))
        .or_default()
        .push("not emitted: FSL lowers no dimension-equivalence node".to_owned());
    // FSL lowers no finite-trace population node.
    classified
        .entry(CheckedNodeKind::BoundedDomain(
            BoundedDomainForm::FiniteTracePopulation,
        ))
        .or_default()
        .push("not emitted: FSL lowers no finite-trace population node".to_owned());
    // IR-1059: the tuple value type is an IR kind FSL's emitter does not write.
    classified
        .entry(CheckedNodeKind::Model(ModelForm::TupleValueType))
        .or_default()
        .push("not emitted: FSL lowers no tuple value type node yet".to_owned());
    let unclassified: Vec<_> = all
        .iter()
        .filter(|kind| !classified.contains_key(kind))
        .collect();
    let ambiguous: Vec<_> = classified
        .iter()
        .filter(|(_, classes)| classes.len() != 1)
        .collect();
    let unknown: Vec<_> = classified
        .keys()
        .filter(|kind| !all.contains(kind))
        .collect();
    assert!(
        unclassified.is_empty() && ambiguous.is_empty() && unknown.is_empty(),
        "IR kinds with no classification: {unclassified:?}; classified more than once: \
         {ambiguous:?}; not IR kinds: {unknown:?}"
    );

    let outcomes: BTreeMap<Fixture, Vec<Outcome>> = Fixture::ALL
        .iter()
        .map(|&fixture| {
            let outcomes = fixture
                .emit()
                .into_iter()
                .map(|emitted| Outcome {
                    families: families(&emitted.package),
                    read: read(&emitted),
                    emitted,
                })
                .collect();
            (fixture, outcomes)
        })
        .collect();

    // No fixture emits a family without a row.
    let named: BTreeSet<CheckedNodeKind> = rows.iter().map(|row| row.family).collect();
    let mut without_row: BTreeMap<CheckedNodeKind, BTreeSet<Fixture>> = BTreeMap::new();
    for (fixture, fixture_outcomes) in &outcomes {
        for family in fixture_outcomes
            .iter()
            .flat_map(|outcome| outcome.families.keys())
            .filter(|family| !named.contains(family))
        {
            without_row.entry(*family).or_default().insert(*fixture);
        }
    }
    assert!(
        without_row.is_empty(),
        "emitted families with no row: {without_row:?}"
    );

    let mut failures = Vec::new();
    for (fixture, outcomes) in &outcomes {
        check_fixture(*fixture, &rows, outcomes, &mut failures);
    }
    for row in &rows {
        match outcomes.get(&row.fixture) {
            Some(outcomes) => check_row(row, outcomes, &mut failures),
            None => failures.push(format!("{row:?}: its fixture is not in Fixture::ALL")),
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

/// Two refinements of different names with one subject, profile and body
/// are two nodes, because a refinement's name is part of its identity (the
/// planner's ruling on STD-493): both emit, under distinct node ids.
#[trace("FSpec-FR-375", "FSpec-TC-310")]
#[test]
fn two_refinements_of_one_meaning_are_two_distinct_nodes() {
    let abstract_document = state_machine_document("example/refinement-abstract");
    let concrete_document = state_machine_document("example/refinement-concrete");
    let unit = format!(
        "{COMPLETE_V1_HEADER}profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         model A = \"example/refinement-abstract\";\n\
         model C = \"example/refinement-concrete\";\n\
         refinement R using inf abstract A concrete C {{}}\n\
         refinement R2 using inf abstract A concrete C {{}}\n",
    );
    let package =
        modelled_with_documents(&unit, &[abstract_document, concrete_document], Vec::new());
    let emission = emit_checked(&package).expect("both refinements emit");
    let wire = wire(&emission);
    let refinements: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["node_tag"] == "relation" && node["semantic_form"] == "refinement")
        .collect();
    assert_eq!(refinements.len(), 2, "{refinements:?}");
    assert_ne!(refinements[0]["node_id"], refinements[1]["node_id"]);
}

/// Two refinements of different meanings are two nodes and both emit: `R`
/// refines `A` by `C` and `R2` refines `C` by `A`, so their subjects differ
/// and both emit.
#[trace("FSpec-FR-375", "FSpec-TC-310")]
#[test]
fn two_refinements_of_different_meanings_both_emit() {
    let abstract_document = state_machine_document("example/refinement-abstract");
    let concrete_document = state_machine_document("example/refinement-concrete");
    let unit = format!(
        "{COMPLETE_V1_HEADER}profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         model A = \"example/refinement-abstract\";\n\
         model C = \"example/refinement-concrete\";\n\
         refinement R using inf abstract A concrete C {{}}\n\
         refinement R2 using inf abstract C concrete A {{}}\n",
    );
    let package =
        modelled_with_documents(&unit, &[abstract_document, concrete_document], Vec::new());
    let emission = emit_checked(&package).expect("both refinements emit");
    let wire = wire(&emission);
    let refinements: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["node_tag"] == "relation" && node["semantic_form"] == "refinement")
        .collect();
    assert_eq!(refinements.len(), 2, "{refinements:?}");
    assert_ne!(refinements[0]["node_id"], refinements[1]["node_id"]);
}

/// The row-empty refinement `R` of the state-machine model `A` by `C`, and
/// the two model documents.
fn row_empty_refinement() -> (String, Vec<Vec<u8>>) {
    let abstract_document = state_machine_document("example/refinement-abstract");
    let concrete_document = state_machine_document("example/refinement-concrete");
    let unit = format!(
        "{COMPLETE_V1_HEADER}profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         model A = \"example/refinement-abstract\";\n\
         model C = \"example/refinement-concrete\";\n\
         refinement R using inf abstract A concrete C {{}}\n"
    );
    (unit, vec![abstract_document, concrete_document])
}

/// The declaration occurrence is provenance rather than refinement identity:
/// moving the authored declaration changes its source-map region while the
/// refinement node and package identities stay fixed.
#[trace("FSpec-FR-375")]
#[trace("FSpec-FR-375-AC-20")]
#[test]
fn a_row_empty_refinement_identity_excludes_its_source_region() {
    let (unit, documents) = row_empty_refinement();
    let compile = |source: &str| {
        let package = modelled_with_documents(source, &documents, Vec::new());
        let emission = emit_checked(&package).expect("the row-empty refinement emits");
        let admitted = read(&Emitted {
            package,
            emission: emission.clone(),
            documents: documents.clone(),
        });
        assert!(
            admitted.is_ok(),
            "the emitted refinement reads back: {admitted:?}"
        );
        emission
    };
    let first = compile(&unit);
    let shifted = compile(&format!("// provenance-only prefix\n{unit}"));
    let find_node = |emission: &Emission| {
        nodes(&wire(emission))
            .iter()
            .find(|node| node["node_tag"] == "relation" && node["semantic_form"] == "refinement")
            .expect("one refinement relation node")
            .clone()
    };
    let first_node = find_node(&first);
    let shifted_node = find_node(&shifted);
    // FSpec FR-375-AC-7/AC-11: the header's `semantic_type` is the CONCRETE
    // model's `model_root`, `body.abstract` (and the dependencies) the
    // ABSTRACT model's.
    let first_wire = wire(&first);
    let root_of = |identity: &str| {
        let roots: Vec<&Value> = nodes(&first_wire)
            .iter()
            .filter(|node| {
                node["semantic_form"] == "model_root" && node["owner"]["identity"] == identity
            })
            .collect();
        assert_eq!(roots.len(), 1, "one root for {identity}");
        roots[0]["node_id"].clone()
    };
    let abstract_root = root_of("example/refinement-abstract");
    let concrete_root = root_of("example/refinement-concrete");
    assert_ne!(abstract_root, concrete_root);
    assert_eq!(first_node["semantic_type"], concrete_root);
    assert_eq!(first_node["body"]["abstract"], abstract_root);
    assert_eq!(first_node["dependencies"], json!([abstract_root]));
    // FSpec FR-375-AC-20 and FR-322-AC-200: the typed body writes exactly the
    // ten closed members (the declared `name` among them), every row array
    // present and empty, and no optional member.
    let mut members: Vec<&str> = first_node["body"]
        .as_object()
        .expect("an object body")
        .keys()
        .map(String::as_str)
        .collect();
    members.sort_unstable();
    assert_eq!(
        members,
        [
            "abstract",
            "assume",
            "ensure",
            "histories",
            "name",
            "objects",
            "populations",
            "profile",
            "steps",
            "term"
        ]
    );
    for array in [
        "assume",
        "ensure",
        "histories",
        "objects",
        "populations",
        "steps",
    ] {
        assert_eq!(first_node["body"][array], json!([]), "{array}");
    }
    assert_eq!(first_node["node_id"], shifted_node["node_id"]);
    let declaration_region = |emission: &Emission, node: &Value| {
        wire(emission)["source_map"]
            .as_array()
            .expect("source map")
            .iter()
            .find(|entry| entry["node_id"] == node["node_id"] && entry["role"] == "declaration")
            .expect("declaration source entry")["regions"][0]
            .clone()
    };
    let first_region = declaration_region(&first, &first_node);
    let shifted_region = declaration_region(&shifted, &shifted_node);
    assert_ne!(first_region["start"], shifted_region["start"]);
    assert_eq!(
        first_region["end"].as_u64().unwrap() - first_region["start"].as_u64().unwrap(),
        shifted_region["end"].as_u64().unwrap() - shifted_region["start"].as_u64().unwrap()
    );
}

/// A row-empty refinement of the model `A` by `C`, with the protocol clause
/// `Local` over `C::Widget`: a static role, an `unknown`-delivery channel
/// and `finish`.
fn catalog_refinement() -> (String, Vec<Vec<u8>>) {
    let abstract_document = state_machine_document("example/refinement-abstract");
    let concrete_document = state_machine_document("example/refinement-concrete");
    let unit = format!(
        "{COMPLETE_V1_HEADER}profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         profile p = \"filament.protocol.finite-global/v1\";\n\
         model A = \"example/refinement-abstract\";\n\
         model C = \"example/refinement-concrete\";\n\
         protocol Local using p over (input: C::Widget) on origin {{\n\
         role w on C::Widget;\n\
         channel ch from w to w carries Boolean ordering unordered delivery unknown \
         capacity 2 overflow block;\n\
         run sequence Main {{ }}\n\
         finish Done as (d: Boolean) {{ true }};\n\
         }}\n\
         refinement R using inf abstract A concrete C {{}}\n",
    );
    (unit, vec![abstract_document, concrete_document])
}

/// The refinement relation node of `emission`.
fn refinement_node(emission: &Emission) -> Value {
    nodes(&wire(emission))
        .iter()
        .find(|node| node["node_tag"] == "relation" && node["semantic_form"] == "refinement")
        .expect("one refinement relation node")
        .clone()
}

/// FSpec FR-375: a protocol clause over the concrete model gives a
/// row-empty model refinement its `class_catalog`, in the closed body, which
/// is not part of the node key. The concrete side lists the concrete model's
/// operation classes and the clause's classes, the abstract side the
/// abstract model's operation classes, each in UTF-8 byte order; every
/// class node and binder type is a local node of the package and a
/// dependency of the refinement.
#[trace("FSpec-FR-375-AC-23", "FSpec-TC-310")]
#[test]
fn a_concrete_protocol_gives_a_model_refinement_its_class_catalog() {
    let (unit, documents) = catalog_refinement();
    let package = modelled_with_documents(&unit, &documents, Vec::new());
    let emission = emit_checked(&package).expect("the refinement with a catalog emits");
    let wire = super::wire(&emission);
    let node = nodes(&wire)
        .iter()
        .find(|node| node["node_tag"] == "relation" && node["semantic_form"] == "refinement")
        .expect("one refinement relation node");
    let catalog = &node["body"]["class_catalog"];
    let spelled = |side: &str| -> Vec<&str> {
        catalog[side]
            .as_array()
            .unwrap_or_else(|| panic!("the {side} side: {catalog}"))
            .iter()
            .map(|class| class["class"].as_str().expect("a class spelling"))
            .collect()
    };
    assert_eq!(
        spelled("concrete"),
        [
            "Lifecycle::tick",
            "Local::Done",
            "duplicate Local::ch",
            "lose Local::ch",
        ]
    );
    assert_eq!(spelled("abstract"), ["Lifecycle::tick"]);

    let by_id = |id: &Value| {
        nodes(&wire)
            .iter()
            .find(|node| &node["node_id"] == id)
            .unwrap_or_else(|| panic!("{id} is a node of the package"))
            .clone()
    };
    let dependencies = node["dependencies"].as_array().expect("dependencies");
    for class in catalog["concrete"]
        .as_array()
        .into_iter()
        .chain(catalog["abstract"].as_array())
        .flatten()
    {
        let used = std::iter::once(&class["node"])
            .chain(class["binder_types"].as_array().into_iter().flatten());
        for id in used {
            by_id(id);
            assert!(dependencies.contains(id), "{id} is a dependency");
        }
    }
    // The operation class names the state machine's model node; its binder
    // record is the receiver alone, `tick` having no parameter or result.
    let tick = &catalog["concrete"][0];
    assert_eq!(by_id(&tick["node"])["semantic_form"], "state_machine");
    assert_eq!(tick["binder_types"].as_array().map(Vec::len), Some(1));
    // The finish class names the clause's `obligation` node, typed by its
    // closing binder; a channel class has no binder.
    let done = &catalog["concrete"][1];
    assert_eq!(by_id(&done["node"])["semantic_form"], "obligation");
    assert_eq!(done["binder_types"].as_array().map(Vec::len), Some(1));
    assert_eq!(catalog["concrete"][2]["binder_types"], json!([]));
    assert_eq!(
        by_id(&catalog["concrete"][2]["node"])["semantic_form"],
        "channel"
    );
    let graph = fsl_semantics::check::wire_id::WireGraph::of_package_value(&super::wire(&emission))
        .expect("the emitted graph");
    let mut sorted = dependencies.clone();
    sorted.sort_by_key(|dependency| graph.key_of_value(dependency).expect("a node id"));
    assert_eq!(&sorted, dependencies, "dependencies ascend");

    // With the clause over the abstract model instead, the concrete side
    // has no protocol class, so the refinement has no catalog and another
    // node.
    let without = unit
        .replace("over (input: C::Widget)", "over (input: A::Widget)")
        .replace("role w on C::Widget", "role w on A::Widget");
    let other = modelled_with_documents(&without, &documents, Vec::new());
    let other = refinement_node(&emit_checked(&other).expect("the refinement emits"));
    assert!(other["body"].get("class_catalog").is_none(), "{other}");
}

/// FSpec FR-375-AC-27: an `on each` clause over the concrete model writes
/// `activate <P>` naming the clause node, with the trigger's binder record
/// (one field for a Boolean trigger).
#[trace("FSpec-FR-375-AC-27", "FSpec-TC-310")]
#[test]
fn an_each_clause_writes_its_activate_class() {
    let (unit, documents) = catalog_refinement();
    let unit = unit.replace("on origin", "on each (t: Boolean)");
    let package = modelled_with_documents(&unit, &documents, Vec::new());
    let emission = emit_checked(&package).expect("the refinement emits");
    let node = refinement_node(&emission);
    let activate = node["body"]["class_catalog"]["concrete"]
        .as_array()
        .expect("the concrete side")
        .iter()
        .find(|class| class["class"] == "activate Local")
        .expect("the activate class")
        .clone();
    let wire = wire(&emission);
    let clause = nodes(&wire)
        .iter()
        .find(|node| node["semantic_form"] == "protocol_clause")
        .expect("the clause node")
        .clone();
    assert_eq!(activate["node"], clause["node_id"]);
    let [binder] = activate["binder_types"]
        .as_array()
        .expect("binders")
        .as_slice()
    else {
        panic!("one trigger field: {activate}");
    };
    let boolean = nodes(&wire)
        .iter()
        .find(|node| &node["node_id"] == binder)
        .expect("the binder type node")
        .clone();
    assert_eq!(boolean["semantic_form"], "boolean", "{boolean}");
}

/// FSpec FR-375-AC-23: a clause whose `owner_model` is a model of a third
/// selected declaration is foreign to the refinement: it contributes no
/// class, so the row-empty model refinement has no catalog.
#[trace("FSpec-FR-375-AC-23", "FSpec-TC-310")]
#[test]
fn a_clause_over_a_third_model_contributes_no_class() {
    let (unit, mut documents) = catalog_refinement();
    let third = state_machine_document("example/refinement-third");
    let unit = unit
        .replace(
            "protocol Local",
            &String::from("model T = \"example/refinement-third\";\nprotocol Local"),
        )
        .replace("over (input: C::Widget)", "over (input: T::Widget)")
        .replace("role w on C::Widget", "role w on T::Widget");
    documents.push(third);
    let package = modelled_with_documents(&unit, &documents, Vec::new());
    let emission = emit_checked(&package).expect("the refinement emits");
    let node = refinement_node(&emission);
    assert!(node["body"].get("class_catalog").is_none(), "{node}");
    assert!(nodes(&wire(&emission))
        .iter()
        .any(|node| node["semantic_form"] == "protocol_clause"));
}

/// [`catalog_refinement`] with the clause `Local` over the abstract model and
/// the refinement's abstract side that clause: a protocol subject.
fn protocol_subject() -> (String, Vec<Vec<u8>>) {
    let (unit, documents) = catalog_refinement();
    let unit = unit
        .replace("over (input: C::Widget)", "over (input: A::Widget)")
        .replace("role w on C::Widget", "role w on A::Widget")
        .replace("abstract A concrete C", "abstract A::Local concrete C");
    (unit, documents)
}

/// A row-empty model subject `R2` of `A` by `C`, beside a protocol
/// subject `R` over the same models.
const MODEL_SUBJECT_R2: &str = "refinement R2 using inf abstract A concrete C {}\n";

/// `unit` over `documents` with the `refinement_internals` value `internals`,
/// checked and emitted: every refinement node by name.
fn emit_with_internals(
    unit: &str,
    documents: &[Vec<u8>],
    internals: Option<Value>,
) -> BTreeMap<String, Value> {
    let package = package_with_internals(unit, documents, internals);
    let names: Vec<String> = package
        .checked()
        .refinements()
        .iter()
        .map(|refinement| refinement.name().to_owned())
        .collect();
    let emission = emit_checked(&package).expect("the package emits");
    let wire = wire(&emission);
    let refinements: Vec<Value> = nodes(&wire)
        .iter()
        .filter(|node| node["node_tag"] == "relation" && node["semantic_form"] == "refinement")
        .cloned()
        .collect();
    // Each refinement's node is located at its own declaration.
    names
        .into_iter()
        .map(|name| {
            let start = unit
                .find(&format!("refinement {name} "))
                .expect("its declaration");
            let node = refinements
                .iter()
                .find(|node| {
                    wire["source_map"].as_array().is_some_and(|entries| {
                        entries.iter().any(|entry| {
                            entry["node_id"] == node["node_id"]
                                && entry["role"] == "declaration"
                                && entry["regions"][0]["start"].as_u64()
                                    == u64::try_from(start).ok()
                        })
                    })
                })
                .unwrap_or_else(|| panic!("the node of {name}"))
                .clone();
            (name, node)
        })
        .collect()
}

fn package_with_internals(
    unit: &str,
    documents: &[Vec<u8>],
    internals: Option<Value>,
) -> CheckedPackage {
    let packages = fsl_model_intake::package_input(documents.iter().map(Vec::as_slice)).unwrap();
    let mut declarations =
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles");
    if let Some(value) = internals {
        declarations = declarations.with_refinement_internals(value);
    }
    check_linked_prepared(declarations).unwrap_or_else(|refusals| panic!("{unit}: {refusals:?}"))
}

fn counter_model_document(package: &str, operations: &[&str]) -> Vec<u8> {
    let ident = |path: &str| format!("ix://{package}/{path}");
    let origin = |path: &str| {
        let identity = ident(path);
        json!({"generated": {
            "generatorIdentity": identity,
            "generatorVersion": "1.0.0",
            "inputIdentities": [identity]
        }})
    };
    let object_kind = "object_type";
    let population_kind = "population";
    let mut constructs = vec![object_kind, population_kind]
        .into_iter()
        .map(|name| {
            json!({
                "kind": {"module": package, "name": name},
                "moduleVersion": "1.0.0",
                "construct": {
                    "identity": "none", "shape": "record", "members": {},
                    "meaning": if name == object_kind {
                        fsl_semantics::model::intake::meaning::OBJECT_TYPE
                    } else {
                        fsl_semantics::model::intake::meaning::POPULATION
                    }
                }
            })
        })
        .collect::<Vec<_>>();
    let ops = operations
        .iter()
        .map(|name| {
            let path = format!("Counter/{name}");
            json!({
                "identity": ident(&path), "name": name,
                "params": [], "pre": [], "post": [],
                "frame": {"modifies": [ident("Counter/value")], "creates": [], "deletes": []},
                "origin": origin(&path)
            })
        })
        .collect::<Vec<_>>();
    let type_id = ident("Counter");
    let field_id = ident("Counter/value");
    let type_ref = "ix://filament/native/Integer";
    let type_value = json!({
        "identity": type_id, "displayName": "Counter",
        "kind": {"module": package, "name": object_kind},
        "roles": [], "origin": origin("Counter"),
        "constraints": [], "extensions": [], "unknownPolicy": "reject",
        "supertypes": [], "relationships": [],
        "fields": [{
            "identity": field_id, "name": "value", "typeRef": type_ref,
            "presence": "required", "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": origin("Counter/value")
        }],
        "operations": ops
    });
    constructs.shrink_to_fit();
    crate::emit::tests::wire_bytes(&json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": ident("spec"), "version": "1.0.0", "dialect": "spec-bundle"},
        "package": {"identity": package, "version": "1.0.0", "mappingVersions": [], "profileVersions": []},
        "occurrences": [], "extensions": [], "constructs": constructs,
        "types": [type_value],
        "populations": [{
            "identity": ident("counters"), "displayName": ident("counters"),
            "kind": {"module": package, "name": population_kind},
            "members": [ident("Counter")], "extent": "closed",
            "origin": origin("counters")
        }]
    })).expect("counter model serializes")
}

/// FSpec FR-375-AC-12: the `refinement_internals` value is the only host of
/// a protocol subject's internal list: `[{"refinement": "R", "internal":
/// ["A::Local::Done"]}]` writes `abstract_internal` `["Local::Done"]`; the
/// value absent, `[]` or naming only another refinement writes no member.
#[trace("FSpec-TC-310", "TC-552")]
#[test]
fn the_internal_list_value_hosts_abstract_internal() {
    let (unit, documents) = protocol_subject();
    let internal =
        |name: &str, entries: &[&str]| json!([{"refinement": name, "internal": entries}]);
    let listed = emit_with_internals(&unit, &documents, Some(internal("R", &["A::Local::Done"])));
    assert_eq!(
        listed["R"]["body"]["abstract_internal"],
        json!(["Local::Done"])
    );
    for value in [None, Some(json!([]))] {
        let plain = emit_with_internals(&unit, &documents, value.clone());
        assert!(
            plain["R"]["body"].get("abstract_internal").is_none(),
            "{value:?}"
        );
    }
    let empty = emit_with_internals(&unit, &documents, Some(internal("R", &[])));
    assert!(
        empty["R"]["body"].get("abstract_internal").is_none(),
        "an empty internal list for R writes no member"
    );
    // A value naming only another refinement, the model subject `R2`.
    let two = format!("{unit}{MODEL_SUBJECT_R2}");
    let nodes = emit_with_internals(&two, &documents, Some(internal("R2", &[])));
    assert!(nodes["R"]["body"].get("abstract_internal").is_none());
    assert!(nodes["R2"]["body"].get("abstract_internal").is_none());
}

/// FR-147-AC-1 (TC-552 step 1): protocol refinement emission owns one
/// temporal-satisfaction record with the refinement form and emits no
/// temporal-satisfaction record for the protocol declaration.
#[trace("FR-147-AC-1", "TC-552")]
#[test]
fn a_protocol_refinement_writes_its_own_requirement_record() {
    let (unit, documents) = protocol_subject();
    let package = package_with_internals(
        &unit,
        &documents,
        Some(json!([{"refinement":"R","internal":["A::Local::Done"]}])),
    );
    let graph = package.checker_record();
    let refinement = graph
        .checked()
        .refinements()
        .iter()
        .find(|refinement| refinement.name() == "R")
        .expect("the protocol refinement is checked");
    let occurrence = graph
        .refinement_facts()
        .iter()
        .zip(graph.checked().refinements())
        .find(|(_, found)| found.name() == refinement.name())
        .and_then(|(facts, _)| facts.requirement_occurrence())
        .expect("the emitted refinement has its declaration occurrence");
    let record = graph
        .requirements()
        .get(occurrence)
        .expect("the refinement occurrence owns its record");
    assert_eq!(
        record.requirements().kind(),
        filament_checked::model::capability::Capability::TemporalSatisfaction
    );
    assert_eq!(
        record.requirements().property_form(),
        Some(filament_semantic_value::fairness::PropertyForm::Refinement { liveness: false })
    );
    assert_eq!(
        graph
            .requirements()
            .values()
            .filter(|record| {
                record.requirements().kind()
                    == filament_checked::model::capability::Capability::TemporalSatisfaction
            })
            .count(),
        1
    );
    assert!(graph.checked().temporal_clauses().is_empty());
}

/// The package `test/protocol-dependency`, checked from one unit over its own
/// models, and an importing unit `test/root` assembled against it.
struct ProtocolDependency {
    library: fsl_semantics::library::LibraryName,
    package: std::sync::Arc<CheckedPackage>,
    emission: Emission,
    view: fsl_semantics::library::ImportView,
    importer: fsl_semantics::check::PackageDeclarations,
}

fn import_protocol_dependency(
    dependency_unit: &str,
    dependency_documents: &[Vec<u8>],
    unit: &str,
    documents: &[Vec<u8>],
) -> ProtocolDependency {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let dependency_models =
        fsl_model_intake::package_input(dependency_documents.iter().map(Vec::as_slice))
            .expect("dependency model package");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("agent-ix", "test:protocol-dependency"),
        "dependency.native",
        dependency_unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("dependency unit parses");
    let dependency_unit = fsl_forms::build_unit(&parsed).expect("dependency unit form");
    let dependency_selections = fsl_semantics::model::intake::admit_unit(
        &dependency_unit.selections().models,
        &dependency_models,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .expect("dependency model selection");
    let dependency_declarations = fsl_semantics::check::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "test/protocol-dependency".to_owned(),
        dependency_unit,
        dependency_selections,
        Vec::new(),
    )
    .expect("dependency assembles");
    let package = std::sync::Arc::new(CheckedPackage::link(
        dependency_declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("dependency checks"),
    ));
    let emission = emit_checked(&package).expect("dependency emits");
    let library = fsl_semantics::library::LibraryName::new("test/protocol-dependency")
        .expect("library identity");
    let mut admitted = crate::checked_v2::AdmittedPackages::default();
    let view = crate::checked_v2::read_import_view(
        &package,
        &emission,
        library.clone(),
        &dependency_models,
        &mut admitted,
        crate::checked_v2::V2ReadLimits::fixture(),
        crate::EmitLimits::fixture(),
    )
    .expect("dependency import view is admitted");

    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("agent-ix", "test:root"),
        "program.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("unit parses");
    assert_eq!(parsed.diagnostics(), []);
    let raw = parsed.source().reference().clone();
    let unit_form = fsl_forms::build_unit(&parsed).expect("unit form");
    let root_models = fsl_model_intake::package_input(documents.iter().map(Vec::as_slice))
        .expect("importing unit model package");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit_form.selections().models,
        &root_models,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .expect("importing unit models are admitted");
    let importer = fsl_semantics::check::PackageDeclarations::assemble(
        raw,
        "test/root".to_owned(),
        unit_form,
        models,
        vec![fsl_semantics::check::AdmittedImport {
            identity: library.clone(),
            view: view.clone(),
            graph: package.shared_graph(),
        }],
    )
    .expect("dependency name resolution assembles");
    ProtocolDependency {
        library,
        package,
        emission,
        view,
        importer,
    }
}

/// FR-147-AC-16 (TC-552 step 16): a dependency package imports the models
/// `Spec` and `Other` and declares a protocol `OnOther` whose role acts only
/// on `Other`. `abstract Spec::OnOther` refuses
/// `invalid_model_binding`/`malformed-declaration` at `OnOther`, and no graph
/// holding a checked refinement is produced.
#[trace("TC-552", "FR-147-AC-16")]
#[test]
fn a_dependency_protocol_over_another_model_is_not_an_abstract_subject() {
    let (_, documents) = protocol_subject();
    let other = state_machine_document("example/refinement-third");
    let dependency_documents = vec![documents[0].clone(), other];
    let dependency_unit = format!(
        "{COMPLETE_V1_HEADER}profile p = \"filament.protocol.finite-global/v1\";\n\
         model Spec = \"example/refinement-abstract\";\n\
         model Other = \"example/refinement-third\";\n\
         protocol OnOther using p over (input: Other::Widget) on origin {{\n\
         role w on Other::Widget;\n\
         run sequence Main {{ }}\n\
         finish Done as (d: Boolean) {{ true }};\n\
         }}\n"
    );
    let unit = format!(
        "{COMPLETE_V1_HEADER}profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         import \"test/protocol-dependency\" as lib;\n\
         model Spec = \"example/refinement-abstract\";\n\
         model C = \"example/refinement-concrete\";\n\
         refinement R using inf abstract Spec::OnOther concrete C {{}}\n"
    );
    let importer =
        import_protocol_dependency(&dependency_unit, &dependency_documents, &unit, &documents)
            .importer;
    let regions = importer.regions();
    let checked = importer.check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
    );
    let Err(refusals) = checked else {
        panic!("the protocol over another model refuses");
    };
    let found: Vec<_> = refusals
        .iter()
        .map(|refusal| {
            let at = regions.refusal_region(refusal).map(|region| {
                let start = usize::try_from(region.start()).expect("a start");
                let end = usize::try_from(region.end()).expect("an end");
                &unit[start..end]
            });
            (refusal.cause.code(), refusal.cause.cause(), at)
        })
        .collect();
    assert_eq!(
        found,
        [(
            fsl_foundation::Code::InvalidModelBinding,
            Some("malformed-declaration"),
            Some("OnOther")
        )],
        "{refusals:?}"
    );
}

/// FR-147-AC-15 (TC-552 step 15): a protocol declared in an admitted
/// dependency is selected by its structural identity, while the alias-free
/// internal list and emitted refinement remain owned by the importing
/// package. In a package of the same identity, the refinement over a local
/// `Twice` has an equal node key, and differs in its abstract side's
/// `dependency` and in its node's `protocol` and `dependencies`.
#[trace("TC-552", "FR-147-AC-15")]
#[test]
fn a_protocol_refinement_selects_a_dependency_protocol_by_identity() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let (local_unit, documents) = protocol_subject();
    let dependency_unit = local_unit
        .replace(
            "refinement R using inf abstract A::Local concrete C {}\n",
            "",
        )
        .replace("model C = \"example/refinement-concrete\";\n", "")
        .replace(
            "model A = \"example/refinement-abstract\";",
            "model Spec = \"example/refinement-abstract\";",
        )
        .replace("protocol Local", "protocol Twice")
        .replace("A::Widget", "Spec::Widget");
    let unit = format!(
        "{COMPLETE_V1_HEADER}profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         profile p = \"filament.protocol.finite-global/v1\";\n\
         import \"test/protocol-dependency\" as lib;\n\
         model Spec = \"example/refinement-abstract\";\n\
         model C = \"example/refinement-concrete\";\n\
         protocol LocalTwice using p over (input: Spec::Widget) on origin {{\n\
         role w on Spec::Widget;\n\
         run sequence Main {{ }}\n\
         finish Done as (d: Boolean) {{ true }};\n\
         }}\n\
         refinement R using inf abstract Spec::Twice concrete C {{
         }}\n"
    );
    let ProtocolDependency {
        library,
        package: dependency,
        emission: dependency_emission,
        view,
        importer,
    } = import_protocol_dependency(&dependency_unit, &documents[..1], &unit, &documents);
    assert!(dependency
        .checked()
        .protocol_node_keys("Twice")
        .and_then(|keys| keys.clause())
        .is_some());
    let root_models = fsl_model_intake::package_input(documents.iter().map(Vec::as_slice))
        .expect("concrete model package");
    let declarations = importer
        .with_refinement_internals(json!([{"refinement":"R","internal":["Spec::Twice::Done"]}]));
    let root = CheckedPackage::link_with(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("dependency protocol refinement checks"),
        vec![crate::checked::Import {
            identity: library.clone(),
            package: std::sync::Arc::clone(&dependency),
        }],
        crate::EmitLimits::fixture(),
    )
    .expect("dependency graph links");
    let checked = root
        .checked()
        .refinements()
        .first()
        .expect("checked refinement");
    let checked_facts = &root.checker_record().refinement_facts()[0];
    let fsl_semantics::check::AbstractSide::Protocol {
        clause,
        dependency: Some(dependency_id),
    } = checked_facts.abstract_side()
    else {
        panic!(
            "dependency protocol identity is retained: {:?}",
            checked_facts.abstract_side()
        );
    };
    assert_eq!(checked_facts.abstract_internal().len(), 1);
    assert_eq!(
        checked_facts.abstract_internal()[0].spelling(),
        "Twice::Done"
    );
    assert_eq!(
        dependency
            .checked()
            .protocol("Twice")
            .expect("dependency protocol")
            .node()
            .as_ref()
            .expect("emitted dependency protocol node"),
        &checked
            .abstract_protocol()
            .expect("resolved dependency protocol")
    );
    assert_eq!(clause, "Twice");
    assert_eq!(dependency_id.as_str(), "test/protocol-dependency");
    assert_eq!(
        checked_facts.abstract_model_selection().identity,
        "example/refinement-abstract"
    );
    let occurrence = checked_facts
        .requirement_occurrence()
        .expect("dependency refinement has its own requirement occurrence");
    let requirement = root
        .checker_record()
        .requirements()
        .get(occurrence)
        .expect("dependency refinement requirement record");
    assert_eq!(
        requirement.requirements().kind(),
        filament_checked::model::capability::Capability::TemporalSatisfaction
    );
    assert_eq!(
        requirement.requirements().property_form(),
        Some(filament_semantic_value::fairness::PropertyForm::Refinement { liveness: false })
    );
    assert_eq!(
        root.checker_record()
            .requirements()
            .values()
            .filter(|record| {
                record.requirements().kind()
                    == filament_checked::model::capability::Capability::TemporalSatisfaction
            })
            .count(),
        1
    );
    let local_unit = local_unit
        .replace(
            "model A = \"example/refinement-abstract\";",
            "model Spec = \"example/refinement-abstract\";",
        )
        .replace("protocol Local", "protocol Twice")
        .replace("A::Widget", "Spec::Widget")
        .replace("abstract A::Local", "abstract Spec::Twice");
    let local = CheckedPackage::link(
        assemble_with_models_in(
            local_unit.as_bytes(),
            &root_models,
            "test:local-protocol",
            "test/root",
        )
        .expect("the local unit assembles")
        .with_refinement_internals(json!([{"refinement":"R","internal":["Spec::Twice::Done"]}]))
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect("the local protocol refinement checks"),
    );
    let local_checked = local
        .checked()
        .refinements()
        .first()
        .expect("local checked refinement");
    let local_facts = &local.checker_record().refinement_facts()[0];
    assert_eq!(
        local_facts.abstract_side(),
        &fsl_semantics::check::AbstractSide::Protocol {
            clause: "Twice".to_owned(),
            dependency: None,
        }
    );
    let local_occurrence = local_facts
        .requirement_occurrence()
        .expect("local protocol refinement requirement occurrence");
    for key in [occurrence.node(), local_occurrence.node()] {
        assert_eq!(key.package(), "test/root");
        assert_eq!(
            key.path(),
            [
                filament_exact::PathSegment::Text("relation".to_owned()),
                filament_exact::PathSegment::Text("refinement".to_owned()),
                filament_exact::PathSegment::Text("R".to_owned()),
            ]
        );
        assert_eq!(key.ordinal(), 0);
    }
    let local_emission = emit_checked(&local).expect("local protocol refinement emits");
    let root_emission = emit_checked(&root).expect("root emits");
    let mut dependency_evidence = super::read_evidence(&dependency_emission);
    dependency_evidence
        .insert_domain_package_document(package_identity(&documents[0]), documents[0].clone())
        .expect("dependency domain evidence");
    let dependency_read = crate::checked_v2::read_checked_package_v2(
        dependency_emission.package.bytes(),
        library.clone(),
        crate::checked_v2::V2ReadLimits::fixture(),
        &dependency_evidence,
    )
    .expect("dependency emission reads back")
    .into_value()
    .admitted;
    let mut root_evidence = super::read_evidence(&root_emission);
    for document in &documents {
        root_evidence
            .insert_domain_package_document(package_identity(document), document.clone())
            .expect("root domain evidence");
    }
    root_evidence
        .insert_dependency_package(library.as_str(), dependency_read.clone())
        .expect("dependency package evidence");
    crate::checked_v2::read_checked_package_v2(
        root_emission.package.bytes(),
        fsl_semantics::library::LibraryName::new("test/root").unwrap(),
        crate::checked_v2::V2ReadLimits::fixture(),
        &root_evidence,
    )
    .expect("root dependency protocol refinement reads back");
    let node = refinement_node(&root_emission);
    let local_node = refinement_node(&local_emission);
    assert_eq!(node["node_id"], local_node["node_id"]);
    let local_wire = wire(&local_emission);
    let local_ids = fsl_semantics::check::wire_id::WireGraph::of_package_value(&local_wire)
        .expect("local structural ids");
    let local_protocol = local_checked
        .abstract_protocol()
        .expect("local protocol key");
    assert_eq!(local_protocol.package(), "test/root");
    let local_protocol_id = local_ids.wire_value(local_protocol).unwrap();
    assert_eq!(local_node["body"]["protocol"], local_protocol_id);
    assert!(local_node["dependencies"]
        .as_array()
        .expect("local dependencies")
        .contains(&local_protocol_id));
    let root_wire = wire(&root_emission);
    let root_ids = fsl_semantics::check::wire_id::WireGraph::of_package_value(&root_wire)
        .expect("root structural ids");
    let external_model_root = dependency
        .checker_record()
        .model_roots()
        .find(|(selection, _)| {
            selection.identity == checked_facts.abstract_model_selection().identity
        })
        .map(|(_, root)| root)
        .expect("dependency graph retains the selected abstract model root");
    assert_eq!(
        node["body"]["abstract"],
        json!({
            "package": "test/protocol-dependency",
            "node": root_ids.wire_value(&external_model_root).unwrap()
        })
    );
    let protocol_key = checked.abstract_protocol().expect("protocol key");
    assert_eq!(protocol_key.package(), "test/protocol-dependency");
    // The external key is written in the dependency graph's own indices, so
    // the owner is read from the dependency's clause path and operand row.
    let dependency_raw = raw_wire(&dependency_emission);
    let (clause_position, slot) = nodes(&dependency_raw)
        .iter()
        .enumerate()
        .find_map(|(position, node)| {
            let slot = node["node_id"]["path"][1]["operand"].as_u64()?;
            let slot = usize::try_from(slot).expect("an operand slot");
            (node["semantic_form"] == "protocol_clause"
                && node["node_id"]["path"] == json!(["Twice", {"operand": slot}]))
            .then_some((position, slot))
        })
        .expect("the dependency writes its owned clause");
    let owner = &dependency_raw["semantic_graph"]["operand_rows"][clause_position][slot];
    assert_eq!(
        node["body"]["protocol"],
        json!({
            "package":"test/protocol-dependency",
            "node":{
                "package":"test/protocol-dependency",
                "path":["Twice",{"node":owner}],
                "ordinal":0
            }
        })
    );
    let dependency_keys = dependency
        .checked()
        .protocol_node_keys("Twice")
        .expect("dependency node keys");
    let dependency_keys: Vec<_> = dependency_keys
        .clause()
        .into_iter()
        .chain(dependency_keys.nodes().values())
        .chain(dependency_keys.channels().values())
        .chain(dependency_keys.roles().values())
        .collect();
    let (finish_node, _) = dependency
        .checked()
        .protocol("Twice")
        .and_then(|protocol| protocol.finish().clone())
        .expect("dependency finish identity");
    let finish_key = dependency_keys
        .iter()
        .find(|key| {
            dependency
                .checked()
                .protocol_node_keys("Twice")
                .and_then(|keys| keys.nodes().get(&finish_node))
                == Some(*key)
        })
        .expect("dependency finish key");
    let finish_id = node_id(*finish_key);
    let finish_position = (0..dependency_read.node_kinds().len())
        .find(|index| dependency_read.structural_key_at(*index) == Some(&finish_id))
        .expect("dependency reader admits the exact finish identity");
    assert!(matches!(
        dependency_read.node_kinds()[finish_position],
        CheckedNodeKind::Protocol(_)
    ));
    assert_eq!(
        node["body"]["class_catalog"]["abstract"][0]["node"],
        json!({
            "package": "test/protocol-dependency",
            "node": root_ids.wire_value(finish_key).unwrap()
        })
    );
    assert!(dependency_keys.iter().all(|dependency| {
        !node["dependencies"]
            .as_array()
            .unwrap()
            .contains(&root_ids.wire_value(dependency).unwrap())
    }));

    let wrong_owner = format!(
        "{COMPLETE_V1_HEADER}profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         import \"test/protocol-dependency\" as lib;\n\
         model Spec = \"example/refinement-concrete\";\n\
         model C = \"example/refinement-abstract\";\n\
         refinement R using inf abstract Spec::Twice concrete C {{}}\n"
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("agent-ix", "test:wrong-owner"),
        "wrong-owner.native",
        wrong_owner.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("wrong-owner unit parses");
    let unit_form = fsl_forms::build_unit(&parsed).expect("wrong-owner unit form");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit_form.selections().models,
        &root_models,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .expect("wrong-owner models are admitted");
    let declarations = fsl_semantics::check::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "test/wrong-owner".to_owned(),
        unit_form,
        models,
        vec![fsl_semantics::check::AdmittedImport {
            identity: library.clone(),
            view: view.clone(),
            graph: dependency.shared_graph(),
        }],
    )
    .expect("wrong-owner dependency assembles");
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("a dependency protocol over another model is refused");
    assert!(
        refusals.iter().any(|refusal| matches!(
            refusal.cause.as_ref(),
            fsl_semantics::check::CheckCause::Refinement(refinement)
                if matches!(
                    &refinement.cause,
                    fsl_semantics::check::RefinementCause::Malformed { name } if name == "Twice"
                )
        )),
        "{refusals:?}"
    );

    for absent in ["Thrice", "Counter", "LocalTwice"] {
        let missing_clause = unit.replace("Spec::Twice", &format!("Spec::{absent}"));
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("agent-ix", format!("test:missing-{absent}")),
            "missing.native",
            missing_clause.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("missing-clause unit parses");
        let unit_form = fsl_forms::build_unit(&parsed).expect("missing-clause unit form");
        let models = fsl_semantics::model::intake::admit_unit(
            &unit_form.selections().models,
            &root_models,
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        )
        .expect("missing-clause models are admitted");
        let declarations = fsl_semantics::check::PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            format!("test/missing-{absent}"),
            unit_form,
            models,
            vec![fsl_semantics::check::AdmittedImport {
                identity: library.clone(),
                view: view.clone(),
                graph: dependency.shared_graph(),
            }],
        )
        .expect("missing-clause dependency assembles");
        let refusals = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect_err("an unknown dependency clause or type refuses");
        let (refusal, span) = refusals
            .iter()
            .find_map(|refusal| match refusal.cause.as_ref() {
                fsl_semantics::check::CheckCause::Refinement(refinement)
                    if matches!(
                        &refinement.cause,
                        fsl_semantics::check::RefinementCause::Unresolved { name, .. }
                            if name == absent
                    ) =>
                {
                    Some((refusal, refinement.span))
                }
                _ => None,
            })
            .unwrap_or_else(|| panic!("{absent}: {refusals:?}"));
        assert_eq!(
            refusal.cause.code(),
            fsl_foundation::Code::MissingDeclaration
        );
        assert_eq!(refusal.cause.cause(), Some("missing-name"));
        assert_eq!(&missing_clause[span.start..span.end], absent);
        assert!(missing_clause[..span.start].ends_with("Spec::"));
    }
    assert_dependency_node_rows_check_the_receiver();
}

/// FR-147-AC-15's node rows over a dependency `Twice` whose attempt `a1`
/// applies `inc`: `a1(self)` is checked against the admitted receiver binder,
/// and a Boolean cannot substitute for that binder.
fn assert_dependency_node_rows_check_the_receiver() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let dependency_model = counter_model_document("example/refinement-abstract", &["inc"]);
    let concrete_model = counter_model_document("example/refinement-concrete", &["commitA"]);
    let library = fsl_semantics::library::LibraryName::new("test/protocol-dependency")
        .expect("library identity");
    let dependency_unit = format!(
        "{COMPLETE_V1_HEADER}profile p = \"filament.protocol.finite-global/v1\";\n\
         model Spec = \"example/refinement-abstract\";\n\
         protocol Twice using p over (c: Spec::Counter) on origin {{\n\
         role w on Spec::Counter;\n\
         run sequence Main {{ attempt a1 by w on Spec::Counter::inc contracts [] as (r: Boolean) {{ true }}; }}\n\
         finish Done as (d: Boolean) {{ true }};\n\
         }}\n"
    );
    let dependency_models = fsl_model_intake::package_input([dependency_model.as_slice()])
        .expect("dependency model package");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("agent-ix", "test:dep-protocol"),
        "dependency.native",
        dependency_unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("dependency unit parses");
    let form = fsl_forms::build_unit(&parsed).expect("dependency unit form");
    let selections = fsl_semantics::model::intake::admit_unit(
        &form.selections().models,
        &dependency_models,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .expect("dependency selection");
    let dependency = std::sync::Arc::new(CheckedPackage::link(
        fsl_semantics::check::PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "test/protocol-dependency".to_owned(),
            form,
            selections,
            Vec::new(),
        )
        .expect("dependency assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect("dependency checks"),
    ));
    let dependency_emission = emit_checked(&dependency).expect("dependency emits");
    let mut admitted = crate::checked_v2::AdmittedPackages::default();
    let view = crate::checked_v2::read_import_view(
        &dependency,
        &dependency_emission,
        library.clone(),
        &dependency_models,
        &mut admitted,
        crate::checked_v2::V2ReadLimits::fixture(),
        crate::EmitLimits::fixture(),
    )
    .expect("dependency import view");
    let unit = |target: &str| {
        format!(
            "{COMPLETE_V1_HEADER}profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             import \"test/protocol-dependency\" as lib;\n\
             model Spec = \"example/refinement-abstract\";\n\
             model Impl = \"example/refinement-concrete\";\n\
             refinement CasTwice using inf abstract Spec::Twice concrete Impl {{\n\
             population Spec::counters from Impl::counters;\n\
             object Spec::Counter from Impl::Counter {{ value = self.value; }}\n\
             step Impl::Counter::commitA -> {target};\n\
             }}\n"
        )
    };
    let check = |source: &str| {
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("agent-ix", "test:root"),
            "root.native",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("root unit parses");
        let form = fsl_forms::build_unit(&parsed).expect("root unit form");
        let models = fsl_model_intake::package_input([
            dependency_model.as_slice(),
            concrete_model.as_slice(),
        ])
        .expect("root models");
        let selections = fsl_semantics::model::intake::admit_unit(
            &form.selections().models,
            &models,
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        )
        .expect("root selections");
        let declarations = fsl_semantics::check::PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "test/root".to_owned(),
            form,
            selections,
            vec![fsl_semantics::check::AdmittedImport {
                identity: library.clone(),
                view: view.clone(),
                graph: dependency.shared_graph(),
            }],
        )
        .expect("root assembles");
        declarations.check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
    };
    let graph = check(&unit("node Spec::Twice::a1(self)")).expect("the dependency node row checks");
    let checked = graph
        .checked()
        .refinements()
        .first()
        .expect("one checked refinement");
    let nodes: Vec<_> = checked
        .steps()
        .iter()
        .filter_map(|step| match &step.target() {
            filament_checked::model::refinement::CheckedStepTarget::Node { node, .. } => {
                Some(node.as_str())
            }
            _ => None,
        })
        .collect();
    assert_eq!(nodes, ["a1"]);

    let wrong_source = unit("node Spec::Twice::a1(true)");
    let refusals = check(&wrong_source).expect_err("Boolean is not the admitted Counter receiver");
    let refusal = refusals
        .iter()
        .find(|refusal| {
            matches!(
                refusal.cause.as_ref(),
                fsl_semantics::check::CheckCause::Refinement(refinement)
                    if matches!(
                        &refinement.cause,
                        fsl_semantics::check::RefinementCause::NodeArgumentType {
                            node,
                            position: 0,
                            expected,
                            actual,
                        } if node == "Spec::Twice::a1"
                            && matches!(**expected, filament_exact::ValueType::Reference(_))
                            && **actual == filament_exact::ValueType::Boolean
                    )
            )
        })
        .expect("typed receiver argument mismatch");
    assert_eq!(refusal.cause.code(), fsl_foundation::Code::IllTyped);
    assert_eq!(refusal.cause.cause(), Some("type-mismatch"));
    let fsl_semantics::check::CheckCause::Refinement(refinement) = &*refusal.cause else {
        unreachable!("the selected refusal is a refinement mismatch")
    };
    assert_eq!(
        &wrong_source[refinement.span.start..refinement.span.end],
        "true"
    );
}

/// FSpec FR-375-AC-13: reordering the value's objects or entries changes
/// neither the refinement node nor its written internal list, nor does
/// renaming the abstract alias with the value's spellings renamed to match.
#[trace("FSpec-TC-310", "TC-552")]
#[test]
fn the_internal_list_order_does_not_change_the_refinement_node() {
    let (unit, documents) = protocol_subject();
    let two = format!("{unit}{MODEL_SUBJECT_R2}");
    let value = |alias: &str, entries: [&str; 2], objects_reversed: bool| {
        let r = json!({"refinement": "R", "internal": entries.map(|entry| entry.replace("A::", &format!("{alias}::")))});
        let r2 = json!({"refinement": "R2", "internal": []});
        if objects_reversed {
            json!([r2, r])
        } else {
            json!([r, r2])
        }
    };
    let entries = ["A::Local::Done", "lose A::Local::ch"];
    let reversed = ["lose A::Local::ch", "A::Local::Done"];
    let listed = emit_with_internals(&two, &documents, Some(value("A", entries, false)));
    assert_eq!(
        listed["R"]["body"]["abstract_internal"],
        json!(["Local::Done", "lose Local::ch"])
    );
    for (order, objects_reversed) in [(reversed, false), (entries, true), (reversed, true)] {
        let nodes =
            emit_with_internals(&two, &documents, Some(value("A", order, objects_reversed)));
        assert_eq!(nodes["R"]["node_id"], listed["R"]["node_id"]);
        assert_eq!(nodes["R"]["body"], listed["R"]["body"]);
        assert_eq!(nodes["R2"]["node_id"], listed["R2"]["node_id"]);
    }
    // The abstract alias renamed, with the value's spellings to match.
    let renamed = two
        .replace("model A ", "model S ")
        .replace("abstract A ", "abstract S ")
        .replace("A::", "S::");
    let renamed_nodes = emit_with_internals(&renamed, &documents, Some(value("S", entries, false)));
    assert_eq!(renamed_nodes["R"]["node_id"], listed["R"]["node_id"]);
    assert_eq!(renamed_nodes["R"]["body"], listed["R"]["body"]);
}

/// FSpec FR-375 (AC-11, AC-25): a row-empty protocol subject keeps the
/// abstract model's root as `abstract` and names its clause as `protocol`,
/// a local dependency. Its catalog lists the clause's classes on the
/// abstract side. The model subject over the same models writes no
/// `protocol` member.
#[trace(
    "FSpec-FR-375-AC-11",
    "FSpec-FR-375-AC-25",
    "FSpec-FR-375-AC-23",
    "FSpec-TC-310"
)]
#[test]
fn a_row_empty_protocol_subject_names_its_clause() {
    let (unit, documents) = protocol_subject();
    let package = modelled_with_documents(&unit, &documents, Vec::new());
    let emission = emit_checked(&package).expect("the protocol subject emits");
    let node = refinement_node(&emission);
    let wire = wire(&emission);
    let clause = nodes(&wire)
        .iter()
        .find(|node| node["semantic_form"] == "protocol_clause")
        .expect("the clause node")
        .clone();
    let root = nodes(&wire)
        .iter()
        .find(|node| {
            node["semantic_form"] == "model_root"
                && node["owner"]["identity"] == "example/refinement-abstract"
        })
        .expect("the abstract root")
        .clone();
    assert_eq!(node["body"]["abstract"], root["node_id"]);
    assert_eq!(node["body"]["protocol"], clause["node_id"]);
    assert!(node["body"].get("abstract_internal").is_none());
    let dependencies = node["dependencies"].as_array().expect("dependencies");
    assert!(dependencies.contains(&clause["node_id"]));
    assert!(dependencies.contains(&root["node_id"]));
    let abstract_classes: Vec<&str> = node["body"]["class_catalog"]["abstract"]
        .as_array()
        .expect("the abstract side")
        .iter()
        .map(|class| class["class"].as_str().expect("a spelling"))
        .collect();
    assert_eq!(
        abstract_classes,
        ["Local::Done", "duplicate Local::ch", "lose Local::ch"]
    );
    for class in node["body"]["class_catalog"]["abstract"]
        .as_array()
        .into_iter()
        .flatten()
    {
        assert!(dependencies.contains(&class["node"]), "{class}");
    }

    let (model_unit, _) = catalog_refinement();
    let model_subject = modelled_with_documents(
        &model_unit
            .replace("over (input: C::Widget)", "over (input: A::Widget)")
            .replace("role w on C::Widget", "role w on A::Widget"),
        &documents,
        Vec::new(),
    );
    let model_node =
        refinement_node(&emit_checked(&model_subject).expect("the model subject emits"));
    assert!(model_node["body"].get("protocol").is_none());
}

/// FSpec FR-375: the protocol subject reads back through IR.
#[trace("FSpec-FR-375-AC-11", "FSpec-TC-310")]
#[test]
fn a_row_empty_protocol_subject_reads_back() {
    let (unit, documents) = protocol_subject();
    let package = modelled_with_documents(&unit, &documents, Vec::new());
    let emission = emit_checked(&package).expect("the protocol subject emits");
    let admitted = read(&Emitted {
        package,
        emission,
        documents,
    });
    assert!(
        admitted.is_ok(),
        "the protocol subject reads back: {admitted:?}"
    );
}

/// FSpec FR-375-AC-23, AC-26 with QSL-1186's `parallel` node: a clause over
/// the concrete model whose `run` holds a `parallel` writes its `fork` and
/// `join` classes, both naming the `parallel` control, and the `memory
/// drain` entry of its source-default model (`sc` when none is written).
#[trace("FSpec-FR-375-AC-23", "FSpec-FR-375-AC-26", "FSpec-TC-310")]
#[test]
fn a_parallel_clause_writes_fork_join_and_drain_classes() {
    let (unit, documents) = catalog_refinement();
    let unit = unit.replace(
        "run sequence Main { }",
        "run sequence Main { parallel par { branch a sequence A { } branch b sequence B { } } join all [a, b]; }",
    );
    let package = modelled_with_documents(&unit, &documents, Vec::new());
    let emission = emit_checked(&package).expect("the refinement emits");
    let node = refinement_node(&emission);
    let concrete = node["body"]["class_catalog"]["concrete"]
        .as_array()
        .expect("the concrete side")
        .clone();
    let by_class = |name: &str| {
        concrete
            .iter()
            .find(|class| class["class"] == name)
            .unwrap_or_else(|| panic!("the class {name}: {concrete:?}"))
            .clone()
    };
    let (fork, join) = (by_class("fork Local::par"), by_class("join Local::par"));
    assert_eq!(fork["node"], join["node"]);
    assert_eq!(fork["binder_types"], json!([]));
    let wire = wire(&emission);
    let parallel = nodes(&wire)
        .iter()
        .find(|candidate| candidate["node_id"] == fork["node"])
        .expect("the parallel node")
        .clone();
    assert_eq!(parallel["semantic_form"], "control");
    assert_eq!(
        parallel["body"]["operation"]["member"]["operator"],
        "parallel"
    );
    assert_eq!(
        by_class("memory drain"),
        json!({"class": "memory drain", "memory_model": "sc", "drain": "store-buffer-flush"})
    );
}

/// FSpec FR-375: the emitted catalog reads back through IR.
#[trace("FSpec-FR-375-AC-23", "FSpec-TC-310")]
#[test]
fn a_model_refinement_class_catalog_reads_back() {
    let (unit, documents) = catalog_refinement();
    let package = modelled_with_documents(&unit, &documents, Vec::new());
    let emission = emit_checked(&package).expect("the refinement with a catalog emits");
    let admitted = read(&Emitted {
        package,
        emission,
        documents,
    });
    assert!(admitted.is_ok(), "the catalog reads back: {admitted:?}");
}

/// Every node body of every package the admission corpus emits is in FSpec
/// FR-322's stratified grammar, classified as Leaf, Group, Tuple, Member or
/// Body by a walk of the emitted JSON (FR-264-AC-2's walk over the families
/// the corpus covers).
#[trace("TC-738", "FR-264-AC-2", "TC-416", "FSpec-FR-322-AC-553")]
#[test]
fn every_emitted_body_of_the_corpus_is_in_the_stratified_grammar() {
    let mut bodies = 0;
    for fixture in Fixture::ALL {
        for emitted in fixture.emit() {
            let written = wire(&emitted.emission);
            for (position, node) in nodes(&written).iter().enumerate() {
                if node["node_tag"] == "relation" && node["semantic_form"] == "refinement" {
                    // A refinement body's top level is the FR-375 closed
                    // shape; its row terms are checked by the V2 reader's
                    // refinement grammar, not the ordinary term stratum.
                    assert_eq!(node["body"]["term"], "refinement");
                    continue;
                }
                if node["node_tag"] == "claim" && node["semantic_form"] == "step_relation" {
                    // FR-477 defines a closed claim body with nested
                    // execution aggregates; it is checked by the step
                    // relation reader, not the ordinary term stratum.
                    assert_eq!(node["body"]["term"], "aggregate");
                    let members = node["body"]["members"]
                        .as_array()
                        .expect("the FR-477 body members");
                    let names: Vec<_> = members
                        .iter()
                        .map(|member| member["name"].as_str().expect("member name"))
                        .collect();
                    assert_eq!(
                        names,
                        [
                            "subjects",
                            "executions",
                            "invariants",
                            "body",
                            "subject_declaration_order"
                        ]
                    );
                    assert_eq!(members[0]["value"]["term"], "aggregate");
                    assert_eq!(members[1]["value"]["term"], "aggregate");
                    assert_eq!(members[2]["value"]["term"], "aggregate");
                    assert_eq!(members[3]["value"]["term"], "reference");
                    assert_eq!(members[4]["value"]["term"], "aggregate");
                    let subjects = members[0]["value"]["members"].as_array().unwrap();
                    let order = members[4]["value"]["members"].as_array().unwrap();
                    let name = node["declaration"]["qualified_name"]
                        .as_array()
                        .and_then(|name| name.last())
                        .and_then(Value::as_str)
                        .expect("the relation declaration name");
                    let source = emitted
                        .package
                        .checked()
                        .step_relations()
                        .iter()
                        .find(|relation| relation.name() == name)
                        .expect("the checked source relation");
                    let declared: Vec<_> = order
                        .iter()
                        .map(|subject| subject["name"].as_str().expect("subject alias"))
                        .collect();
                    assert_eq!(declared, source.aliases(), "authored declaration order");
                    assert_eq!(order.len(), subjects.len(), "exact subject coverage");
                    let mut aliases = std::collections::BTreeSet::new();
                    for subject in order {
                        assert_eq!(subject["term"], "binding");
                        assert_eq!(subject["value"]["term"], "reference");
                        let alias = subject["name"].as_str().expect("subject alias");
                        assert!(aliases.insert(alias), "no repeated subject alias");
                        let original = subjects
                            .iter()
                            .find(|candidate| candidate["name"] == alias)
                            .expect("the alias belongs to subjects");
                        assert_eq!(subject, original, "the alias retains its model root");
                    }
                    let mut legacy = written.clone();
                    legacy["semantic_graph"]["nodes"][position]["body"]["members"]
                        .as_array_mut()
                        .unwrap()
                        .pop();
                    read_bytes(&emitted, &jcs(&legacy))
                        .expect("the legacy four-member relation remains admitted");
                    continue;
                }
                if node["node_tag"] == "claim" && node["semantic_form"] == "schedulability" {
                    // FR-482 defines a closed claim body whose `tasks` member
                    // is an aggregate of task aggregates; it is checked by
                    // the schedulability claim reader, not the ordinary term
                    // stratum.
                    assert_eq!(node["body"]["term"], "aggregate");
                    let names: Vec<_> = node["body"]["members"]
                        .as_array()
                        .expect("the FR-482 body members")
                        .iter()
                        .map(|member| member["name"].as_str().expect("member name"))
                        .collect();
                    assert!(
                        names == ["kind", "policy", "tasks"]
                            || names == ["kind", "policy", "task", "bound", "tasks"],
                        "unexpected schedulability body members {names:?}"
                    );
                    continue;
                }
                if node["node_tag"] == "claim" && node["semantic_form"] == "operation_contract" {
                    // FSpec FR-825: an operation-contract record body is a closed
                    // aggregate of seven bindings whose populations write an absent
                    // maximum as an empty aggregate; the V2 reader checks it, not the
                    // ordinary term stratum.
                    assert_eq!(node["body"]["term"], "aggregate");
                    let names: Vec<_> = node["body"]["members"]
                        .as_array()
                        .expect("the FR-825 body members")
                        .iter()
                        .map(|member| member["name"].as_str().expect("member name"))
                        .collect();
                    assert_eq!(
                        names,
                        [
                            "claim",
                            "occurrence",
                            "result_bound",
                            "invariant",
                            "operation",
                            "model_objects",
                            "populations"
                        ]
                    );
                    continue;
                }
                if node["node_tag"] == "correspondence"
                    && node["semantic_form"] == "model_correspondence"
                {
                    // FSpec FR-322-AC-553 defines this compact body as a
                    // closed form outside the ordinary stratified grammar.
                    assert_eq!(node["body"]["term"], "model_correspondence");
                    let body = node["body"].as_object().expect("compact body object");
                    let mut body_fields = body.keys().map(String::as_str).collect::<Vec<_>>();
                    body_fields.sort_unstable();
                    assert_eq!(body_fields, ["literal_types", "members", "term"]);

                    let literal_types = node["body"]["literal_types"]
                        .as_array()
                        .expect("literal type table");
                    assert!(!literal_types.is_empty(), "the type table is nonempty");
                    // FR-322-AC-553: distinct entries in ascending order of
                    // each reference's encoded bytes.
                    let encoded: Vec<_> = literal_types.iter().map(jcs).collect();
                    assert!(
                        encoded.windows(2).all(|pair| pair[0] < pair[1]),
                        "the type table is distinct and in ascending byte order"
                    );
                    let nodes = nodes(&written);
                    for literal_type in literal_types {
                        assert!(
                            nodes.iter().any(|candidate| {
                                candidate["node_id"] == *literal_type
                                    && candidate["node_tag"] == "scalar_type"
                            }),
                            "literal type id resolves to an emitted scalar type: {literal_type}"
                        );
                    }
                    let mut used = std::collections::BTreeSet::new();
                    for member in node["body"]["members"].as_array().expect("compact members") {
                        let fields = member.as_object().expect("compact member object");
                        let mut member_fields =
                            fields.keys().map(String::as_str).collect::<Vec<_>>();
                        member_fields.sort_unstable();
                        assert_eq!(member_fields, ["type_ref", "value"]);
                        let type_ref = member["type_ref"]
                            .as_u64()
                            .expect("type reference is an integer");
                        assert!(
                            usize::try_from(type_ref)
                                .is_ok_and(|index| index < literal_types.len()),
                            "type reference resolves in the compact table"
                        );
                        used.insert(type_ref);
                    }
                    // Every index is in range, so as many used indices as
                    // entries means every entry is used.
                    assert_eq!(used.len(), literal_types.len(), "every entry is used");
                    continue;
                }
                if matches!(
                    node["body"]["term"].as_str(),
                    Some("enum" | "dimension" | "unit" | "dimension_equivalence")
                ) {
                    // FR-322: a source nominal declaration's closed body,
                    // outside the ordinary five-stratum term grammar.
                    continue;
                }
                assert!(
                    fsl_semantics::check::stratum::is_stratified_body(&node["body"]),
                    "{fixture:?}: a written body is outside the stratified grammar: {}",
                    node["body"]
                );
                bodies += 1;
            }
        }
    }
    assert!(bodies > 0, "the corpus emits nodes");
}

/// QSL-946: the dimension and units the quantity-typed operand functions
/// below are written over.
const QUANTITY_UNITS: &str = "dimension Length;\n\
     unit m : Length = rational(1, 1);\n\
     unit km : Length = rational(1000, 1) * m;\n";

/// One operation over quantity-typed operands, written in genuine source
/// through the `Quantity<u>` type form, and the operation identity its
/// application lowers to.
const QUANTITY_OPERATIONS: &[(&str, &str, Option<&str>)] = &[
    (
        "eq",
        "function op using v(a: Quantity<m>, b: Quantity<m>): Boolean pure { a = b }",
        Some("filament.op.quantity.eq"),
    ),
    (
        "ne",
        "function op using v(a: Quantity<m>, b: Quantity<m>): Boolean pure { a != b }",
        Some("filament.op.quantity.ne"),
    ),
    (
        "lt",
        "function op using v(a: Quantity<m>, b: Quantity<m>): Boolean pure { a < b }",
        Some("filament.op.quantity.lt"),
    ),
    (
        "add",
        "function op using v(a: Quantity<m>, b: Quantity<m>): Quantity<m> pure { a + b }",
        Some("filament.op.quantity.add"),
    ),
    (
        "convert to the same unit",
        "function op using v(q: Quantity<m>): Quantity<m> pure { convert<Quantity<m>>(q) }",
        // A conversion to the operand's own unit is the identity: it lowers
        // to its operand, so no application is written.
        None,
    ),
    (
        "convert to another unit",
        "function op using v(q: Quantity<m>): Quantity<km> pure { convert<Quantity<km>>(q) }",
        Some("filament.op.quantity.convert"),
    ),
];

/// FR-091-AC-44, FR-093 (QSL-946, IR-263): each operation over operands
/// typed `Quantity<u>` in genuine source emits a package IR's strict
/// checked-package/v2 reader admits, and the package
/// applies the operation's `filament.op.quantity.*` identity.
#[trace("FR-091-AC-44", "FR-093-AC-19", "TC-483", "TC-416")]
#[test]
fn quantity_typed_source_operations_are_admitted_by_the_strict_reader() {
    let mut failures = Vec::new();
    for (name, function, identity) in QUANTITY_OPERATIONS {
        let (_, package) = package_from_text(&format!("{QUANTITY_UNITS}{function}\n"));
        let emitted = Emitted::placed(package, Vec::new());
        let outcome = Outcome {
            families: families(&emitted.package),
            read: read(&emitted),
            emitted,
        };
        let applied = identity.is_none_or(|identity| {
            outcome
                .families
                .values()
                .flatten()
                .any(|node| outcome.applies(node, identity))
        });
        // The identity conversion writes no node: the body is the parameter.
        if identity.is_none()
            && outcome
                .families
                .keys()
                .any(|kind| matches!(kind, CheckedNodeKind::Expression(_)))
        {
            failures.push(format!("{name}: wrote an expression node"));
        }
        if !applied {
            failures.push(format!("{name}: no application of {identity:?}"));
        }
        match &outcome.read {
            Ok(_) => {}
            other => failures.push(format!("{name}: not admitted: {other:?}")),
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

/// QSL-974: the dimension and units quantity literals are written over.
const QUANTITY_TIME: &str = "dimension Time;\n\
     unit s : Time = rational(1, 1);\n\
     unit ms : Time = rational(1, 1000) * s;\n\
     function f using v(d: Quantity<ms>): Boolean pure { true }\n";

/// The `(value, type digest)` of each `quantity` literal node of `wire`, and
/// the digest of each unit node by name.
fn quantity_literals(wire: &Value) -> (Vec<(String, Value)>, BTreeMap<String, Value>) {
    let mut literals = Vec::new();
    let mut units = BTreeMap::new();
    for node in nodes(wire) {
        let body = &node["body"];
        if body["term"] == "literal" {
            assert_eq!(node["semantic_form"], "literal");
            // No literal of another kind is typed at a unit node.
            if body["value_kind"] == "quantity" {
                assert_eq!(node["semantic_type"], body["type"]);
                literals.push((
                    body["value"].as_str().expect("a spelled value").to_owned(),
                    body["type"].clone(),
                ));
            } else {
                assert_ne!(body["value_kind"], "rational", "{node}");
            }
        }
        if node["semantic_form"] == "unit" {
            let name = node["declaration"]["qualified_name"][0]
                .as_str()
                .expect("a unit name");
            units.insert(name.to_owned(), node["node_id"].clone());
        }
    }
    (literals, units)
}

/// FR-093-AC-33, FR-322-AC-79 (TC-483 step 6): a quantity literal
/// lowers to a `value`/`literal` node of `value_kind` `quantity` typed by its
/// unit's node, equal literals in one unit share one node, a rational is
/// never emitted for one, and IR's strict v2 reader admits each package.
#[trace("FR-093-AC-33", "TC-483")]
#[test]
fn quantity_literals_lower_to_shared_quantity_literal_nodes_the_strict_reader_admits() {
    // (functions beside f, expected (value, unit) literals in order)
    let cases: [(&str, &[(&str, &str)]); 7] = [
        (
            "function h using v(): Boolean pure { f(3 ms) }",
            &[("3", "ms")],
        ),
        // `h`, `h2`, `h3` and `h4` together: `h4` shares `h`'s node, and
        // `0.5` and `rational(2, 4)` share one `1/2` node.
        (
            "function h using v(): Boolean pure { f(3 ms) }\n\
             function h2 using v(): Boolean pure { f(0.5 ms) }\n\
             function h3 using v(): Boolean pure { f(rational(2, 4) ms) }\n\
             function h4 using v(): Boolean pure { f(3 ms) }",
            &[("1/2", "ms"), ("3", "ms")],
        ),
        (
            "function n using v(): Boolean pure { f(rational(-3, 1) ms) }",
            &[("-3", "ms")],
        ),
        (
            "function k using v(d: Quantity<s>): Boolean pure { d = rational(1, 1000) s }",
            &[("1/1000", "s")],
        ),
        (
            "function c using v(d: Quantity<ms>): Boolean pure { convert<Quantity<s>>(d) = 3 s }",
            &[("3", "s")],
        ),
        // The same magnitude in two units is two nodes.
        (
            "function a using v(d: Quantity<s>, e: Quantity<ms>): Boolean pure { d = 3 s and e = 3 ms }",
            &[("3", "ms"), ("3", "s")],
        ),
        (
            "function z using v(): Boolean pure { f(0 ms) }",
            &[("0", "ms")],
        ),
    ];
    for (functions, expected) in cases {
        let (_, package) = package_from_text(&format!("{QUANTITY_TIME}{functions}\n"));
        let emitted = Emitted::placed(package, Vec::new());
        let written = wire(&emitted.emission);
        let (mut literals, units) = quantity_literals(&written);
        let mut want: Vec<(String, Value)> = expected
            .iter()
            .map(|(value, unit)| ((*value).to_owned(), units[*unit].clone()))
            .collect();
        literals.sort_by_key(|(value, unit)| (value.clone(), unit.to_string()));
        want.sort_by_key(|(value, unit)| (value.clone(), unit.to_string()));
        assert_eq!(literals, want, "{functions}");
        match read(&emitted) {
            Ok(_) => {}
            other => panic!("{functions}: not admitted: {other:?}"),
        }
    }
}

/// The node of `wire` keyed `id`.
fn node_of<'a>(wire: &'a Value, id: &Value) -> &'a Value {
    nodes(wire)
        .iter()
        .find(|node| &node["node_id"] == id)
        .unwrap_or_else(|| panic!("no node {id}"))
}

/// The node a `reference` term targets.
fn target<'a>(wire: &'a Value, term: &Value) -> &'a Value {
    assert_eq!(term["term"], "reference", "{term}");
    node_of(wire, &term["target"])
}

/// The root body node of function `name`.
fn function_body<'a>(wire: &'a Value, name: &str) -> &'a Value {
    let function = nodes(wire)
        .iter()
        .find(|node| {
            node["node_tag"] == "function" && node["declaration"]["qualified_name"][0] == name
        })
        .unwrap_or_else(|| panic!("no function {name}"));
    let body = function["body"]["members"]
        .as_array()
        .unwrap()
        .iter()
        .find(|member| member["name"] == "body")
        .expect("a body member");
    target(wire, &body["value"])
}

/// Whether `node` is a `quantity` literal of `value`.
fn is_quantity_literal(node: &Value, value: &str) -> bool {
    node["body"]["term"] == "literal"
        && node["body"]["value_kind"] == "quantity"
        && node["body"]["value"] == value
}

/// FR-093-AC-33 (TC-483 step 6): the call's argument references the literal
/// node; `k`'s equality is over `[ref(d), ref(literal)]`; `c`'s conversion
/// has `rounding` = `exact` over `d` and its equality runs over the
/// conversion node and the `3 s` literal.
#[trace("FR-093-AC-33", "TC-483")]
#[test]
fn quantity_literal_nodes_are_referenced_by_their_operations() {
    let (_, package) = package_from_text(&format!(
        "{QUANTITY_TIME}function h using v(): Boolean pure {{ f(3 ms) }}\n\
         function k using v(d: Quantity<s>): Boolean pure {{ d = rational(1, 1000) s }}\n\
         function c using v(d: Quantity<ms>): Boolean pure {{ convert<Quantity<s>>(d) = 3 s }}\n"
    ));
    let emitted = Emitted::placed(package, Vec::new());
    let written = super::wire(&emitted.emission);

    let call = function_body(&written, "h");
    assert_eq!(
        call["body"]["operation"]["identity"],
        "filament.op.function.call"
    );
    let arguments = call["body"]["arguments"].as_array().unwrap();
    let literal = target(&written, arguments.last().unwrap());
    assert!(is_quantity_literal(literal, "3"), "{literal}");

    let equal = function_body(&written, "k");
    assert_eq!(
        equal["body"]["operation"]["identity"],
        "filament.op.quantity.eq"
    );
    let arguments = equal["body"]["arguments"].as_array().unwrap();
    assert_eq!(arguments.len(), 2);
    let parameter = target(&written, &arguments[0]);
    assert_eq!(parameter["semantic_form"], "parameter");
    assert!(is_quantity_literal(
        target(&written, &arguments[1]),
        "1/1000"
    ));

    let equal = function_body(&written, "c");
    assert_eq!(
        equal["body"]["operation"]["identity"],
        "filament.op.quantity.eq"
    );
    let arguments = equal["body"]["arguments"].as_array().unwrap();
    assert_eq!(arguments.len(), 2);
    let convert = target(&written, &arguments[0]);
    assert_eq!(
        convert["body"]["operation"]["identity"],
        "filament.op.quantity.convert"
    );
    assert_eq!(
        convert["body"]["operation"]["mode"],
        json!({"kind": "rounding", "value": "exact"})
    );
    let converted = convert["body"]["arguments"].as_array().unwrap();
    assert_eq!(converted.len(), 1);
    assert_eq!(
        target(&written, &converted[0])["semantic_form"],
        "parameter"
    );
    assert!(is_quantity_literal(target(&written, &arguments[1]), "3"));
    assert!(read(&emitted).is_ok());
}

/// Two copies of the config-version model, each with a state machine, as
/// the abstract `A` and concrete `C` of a refinement `R` written by `rows`.
/// `ConfigVersion` keeps only its `versionNumber` field (`parent`, an
/// `Option<Reference<_>>`, is dropped to keep the rows small), and its
/// operations are `operations`, each
/// shaped as `attemptUpdate` is.
pub(super) fn rows_refinement(rows: &str, operations: &[&str]) -> (String, Vec<Vec<u8>>) {
    rows_refinement_with(rows, operations, RowsModel::default())
}

/// How [`rows_refinement_with`] edits the config-version model.
#[derive(Clone, Copy, Default)]
struct RowsModel {
    /// Each operation takes one required Boolean parameter `flag`.
    flag: bool,
    /// `ConfigVersion` also has `epoch`, a copy of `versionNumber`, so an
    /// object row can map two fields.
    epoch: bool,
}

/// [`rows_refinement`] over the model `model` edits.
fn rows_refinement_with(
    rows: &str,
    operations: &[&str],
    model: RowsModel,
) -> (String, Vec<Vec<u8>>) {
    let RowsModel { flag, epoch } = model;
    let mut document: Value =
        serde_json::from_str(config_version_unit::DOMAIN_PACKAGE).expect("the model is JSON");
    for object in document["types"].as_array_mut().expect("types") {
        if let Some(fields) = object.get_mut("fields").and_then(Value::as_array_mut) {
            fields.retain(|field| field["name"] != "parent");
            let copy = fields
                .iter()
                .find(|field| field["name"] == "versionNumber")
                .filter(|_| epoch)
                .map(|field| {
                    let text = serde_json::to_string(field).expect("the field serializes");
                    serde_json::from_str::<Value>(&text.replace("versionNumber", "epoch"))
                        .expect("the copy parses")
                });
            fields.extend(copy);
        }
        if let Some(declared) = object.get_mut("operations").and_then(Value::as_array_mut) {
            let Some(template) = declared.first().cloned() else {
                continue;
            };
            *declared = operations
                .iter()
                .map(|name| {
                    let mut operation = template.clone();
                    operation["name"] = json!(name);
                    operation["identity"] =
                        json!(format!("ix://example/config-version/ConfigVersion/{name}"));
                    if flag {
                        let identity =
                            format!("ix://example/config-version/ConfigVersion/{name}/flag");
                        operation["params"] = json!([{
                            "identity": identity,
                            "name": "flag",
                            "typeRef": "ix://filament/native/Boolean",
                            "presence": "required",
                            "nullable": false,
                            "defaultKind": "none",
                            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                            "origin": {"generated": {
                                "generatorIdentity": identity,
                                "generatorVersion": "1.0.0",
                                "inputIdentities": [identity],
                            }},
                        }]);
                    }
                    operation
                })
                .collect();
        }
    }
    let base = crate::emit::tests::wire_bytes(&document).expect("the model serializes");
    let abstract_document =
        with_state_machine(&base, "example/config-version", "example/rows-abstract");
    let concrete_document =
        with_state_machine(&base, "example/config-version", "example/rows-concrete");
    let unit = format!(
        "{COMPLETE_V1_HEADER}profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         model A = \"example/rows-abstract\";\n\
         model C = \"example/rows-concrete\";\n\
         refinement R using inf abstract A concrete C {{\n{rows}\n}}\n",
    );
    (unit, vec![abstract_document, concrete_document])
}

/// The population and object rows of every [`rows_refinement`].
pub(super) const MAPS: &str = "population A::config_history from C::config_history;\n\
    object A::ConfigVersion from C::ConfigVersion { versionNumber = self.versionNumber; }";

/// `rows` over the operations `operations`, checked and emitted, with the
/// unit's text.
fn emit_rows(rows: &str, operations: &[&str]) -> (Emitted, String) {
    let (unit, documents) = rows_refinement(rows, operations);
    let package = modelled_with_documents(&unit, &documents, Vec::new());
    let emission = emit_checked(&package).expect("the refinement with rows emits");
    (
        Emitted {
            package,
            emission,
            documents,
        },
        unit,
    )
}

/// The `[start, end)` of `needle` in `text`.
fn span_of(text: &str, needle: &str) -> (u64, u64) {
    let start = text
        .find(needle)
        .unwrap_or_else(|| panic!("{needle} in {text}"));
    let start = u64::try_from(start).expect("an offset");
    (
        start,
        start + u64::try_from(needle.len()).expect("a length"),
    )
}

/// FSpec FR-375 rows (FR-375-AC-21, AC-24): a population row names both
/// population nodes and an object row both object-type nodes and each field
/// by name with its expression over the concrete object (`self`, FR-341's
/// level-0 `parameter`); the node depends on each, and IR's reader admits
/// the package. A model with no operation needs no step row, and with
/// every abstract field mapped the owner is proof-eligible: one `generated`
/// occurrence, at its declaration.
#[trace(
    "FSpec-FR-375-AC-21",
    "FSpec-FR-375-AC-24",
    "FSpec-FR-322-AC-88",
    "FSpec-TC-310"
)]
#[test]
fn population_and_object_rows_read_back() {
    let (emitted, _) = emit_rows(MAPS, &[]);
    let node = refinement_node(&emitted.emission);
    let body = &node["body"];
    let population = &body["populations"][0];
    let object = &body["objects"][0];
    let field = &object["fields"][0];
    assert_eq!(field["name"], "versionNumber");
    assert_eq!(field["expression"]["term"], "reference");
    let dependencies = node["dependencies"].as_array().expect("dependencies");
    for key in [
        &population["abstract"],
        &population["concrete"],
        &object["abstract_type"],
        &object["concrete_type"],
        &field["expression"]["target"],
    ] {
        assert!(dependencies.contains(key), "{key} in {dependencies:?}");
    }
    assert_eq!(
        node["occurrences"],
        json!([{"role": "declaration", "ordinal": 0}, {"role": "generated", "ordinal": 0}])
    );
    assert!(wire(&emitted.emission)
        .get("refinement_step_rows")
        .is_none());
    let admitted = read(&emitted);
    assert!(admitted.is_ok(), "the rows read back: {admitted:?}");
}

/// FSpec FR-375-AC-22, FR-322-AC-88 and AC-128 (AC-87 does not apply: FSL
/// derives no node per step row, the rows are members of the owner's
/// body): `steps` holds the rows in declaration order, each step row has
/// one `refinement_step_rows` entry at its own source row, keyed by the
/// owner and its ordinal, and a proof-eligible owner a `generated`
/// occurrence per row (ordinal `i + 1` at row `i`'s region) beside the one
/// at its declaration, whichever order the rows are written in.
#[trace(
    "FSpec-FR-375-AC-22",
    "FSpec-FR-322-AC-88",
    "FSpec-FR-322-AC-128",
    "FR-136-AC-13",
    "FSpec-TC-310",
    "FSpec-TC-233"
)]
#[test]
fn step_rows_carry_their_source_regions_by_ordinal() {
    let operations = ["attemptUpdate", "rollback"];
    let update = "step C::ConfigVersion::attemptUpdate -> A::ConfigVersion::attemptUpdate(self);";
    let rollback = "step C::ConfigVersion::rollback -> stutter;";
    for (rows, classes, targets) in [
        (
            [update, rollback],
            ["ConfigVersion::attemptUpdate", "ConfigVersion::rollback"],
            ["operation", "stutter"],
        ),
        (
            [rollback, update],
            ["ConfigVersion::rollback", "ConfigVersion::attemptUpdate"],
            ["stutter", "operation"],
        ),
    ] {
        let (emitted, unit) = emit_rows(&format!("{MAPS}\n{}\n{}", rows[0], rows[1]), &operations);
        let node = refinement_node(&emitted.emission);
        let written_classes: Vec<&str> = node["body"]["steps"]
            .as_array()
            .expect("steps")
            .iter()
            .map(|step| step["source_class"].as_str().expect("a class"))
            .collect();
        assert_eq!(written_classes, classes);
        let written_targets: Vec<&str> = node["body"]["steps"]
            .as_array()
            .expect("steps")
            .iter()
            .map(|step| step["target"]["kind"].as_str().expect("a target kind"))
            .collect();
        assert_eq!(written_targets, targets);
        let written = wire(&emitted.emission);
        for step in node["body"]["steps"].as_array().expect("steps") {
            if step["target"]["kind"] == "operation" {
                let operation_key = &step["target"]["operation"];
                let target_type = nodes(&written)
                    .iter()
                    .find(|candidate| candidate["node_id"] == step["target"]["target_type"])
                    .expect("the step target names its serialized target object type");
                assert_eq!(target_type["semantic_form"], "object_type");
                assert_eq!(target_type["owner"]["identity"], "example/rows-abstract");
                let operation_anchor = nodes(&written)
                    .iter()
                    .find(|candidate| candidate["node_id"] == *operation_key)
                    .expect("the step target names its serialized operation anchor");
                assert_eq!(operation_anchor["semantic_form"], "operation_anchor");
                let members = operation_anchor["body"]["members"]
                    .as_array()
                    .expect("an operation anchor has serialized members");
                let context_ref = members
                    .iter()
                    .find(|member| member["name"] == "context")
                    .expect("the operation anchor context")["value"]
                    .clone();
                assert_eq!(context_ref["term"], "reference");
                let declaring_type = nodes(&written)
                    .iter()
                    .find(|candidate| candidate["node_id"] == context_ref["target"])
                    .expect("the operation anchor's declaring type");
                assert_eq!(declaring_type["semantic_form"], "object_type");
                assert_eq!(
                    declaring_type["owner"],
                    json!({
                        "identity": "example/rows-abstract",
                        "kind": "model",
                        "node": "ix://example/rows-abstract/ConfigVersion",
                    })
                );
                let operation = members
                    .iter()
                    .find(|member| member["name"] == "operation")
                    .expect("the anchored operation")["value"]["value"]
                    .clone();
                assert_eq!(operation, json!("attemptUpdate"));
                assert_eq!(operation_anchor["node_id"], *operation_key);
            }
        }
        let sidecar = written["refinement_step_rows"]
            .as_array()
            .expect("a step-row sidecar");
        let expected = [span_of(&unit, rows[0]), span_of(&unit, rows[1])];
        assert_eq!(sidecar.len(), 2);
        for (ordinal, (row, (start, end))) in sidecar.iter().zip(expected).enumerate() {
            assert_eq!(row["node_id"], node["node_id"]);
            assert_eq!(row["ordinal"], ordinal);
            assert_eq!(
                (row["region"]["start"].clone(), row["region"]["end"].clone()),
                (json!(start), json!(end))
            );
        }
        let generated: Vec<(u64, u64, u64)> = written["source_map"]
            .as_array()
            .expect("source map")
            .iter()
            .filter(|entry| entry["node_id"] == node["node_id"] && entry["role"] == "generated")
            .map(|entry| {
                (
                    entry["ordinal"].as_u64().expect("an ordinal"),
                    entry["regions"][0]["start"].as_u64().expect("a start"),
                    entry["regions"][0]["end"].as_u64().expect("an end"),
                )
            })
            .collect();
        let declaration = span_of(&unit, "refinement R");
        assert_eq!(generated.len(), 3, "{generated:?}");
        assert_eq!(generated[0].1, declaration.0);
        assert_eq!((generated[1].1, generated[1].2), expected[0]);
        assert_eq!((generated[2].1, generated[2].2), expected[1]);
    }
}

/// Emit and strictly read one refinement field expression.
fn assert_field_row_reads_back(field: &str) {
    let rows = format!(
        "population A::config_history from C::config_history;\n\
             object A::ConfigVersion from C::ConfigVersion {{ {field} }}"
    );
    let (emitted, _) = emit_rows(&rows, &[]);
    let node = refinement_node(&emitted.emission);
    assert_eq!(
        node["body"]["objects"][0]["fields"][0]["name"],
        "versionNumber"
    );
    assert_eq!(
        node["body"]["objects"][0]["fields"][0]["expression"]["term"],
        "reference"
    );
    assert!(
        emitted.emission.omitted.is_empty(),
        "{field}: no omitted refinement"
    );
    let admitted = read(&emitted);
    assert!(
        admitted.is_ok(),
        "{field}: the rows read back: {admitted:?}"
    );
}

/// A whole concrete population read emits an admitted refinement mapping.
#[trace("FSpec-FR-375-AC-21", "FSpec-TC-310")]
#[test]
fn whole_population_rows_are_emitted_and_read_back() {
    assert_field_row_reads_back(
        "versionNumber = count(s in C::config_history where s.versionNumber = 1);",
    );
}

/// The sequence expression must emit a canonical, strictly admitted mapping.
#[test]
fn seq_rows_are_emitted_and_read_back() {
    assert_field_row_reads_back(
        "versionNumber = if size(seq(i in 0 .. 1: i)) = 2 then self.versionNumber else self.versionNumber;",
    );
}

/// FSpec FR-322 `seq` (QSL-2729): `seq(i in lo .. hi: e)` lowers to
/// `filament.op.collection.seq [ref(lo), ref(hi), binding i]`, never through
/// `map`, and every `integer_range` node's body is exactly its two integer
/// literals, so its identity is `[.., min, {operand: Integer}, <lo>, max, <hi>]`.
#[trace("FSpec-FR-375-AC-21", "FSpec-TC-310")]
#[test]
fn a_seq_row_lowers_over_its_bounds_with_literal_integer_ranges() {
    let rows = "population A::config_history from C::config_history;\n\
         object A::ConfigVersion from C::ConfigVersion { versionNumber = \
         if size(seq(i in 0 .. 1: i)) = 2 then self.versionNumber else self.versionNumber; }";
    let (emitted, _) = emit_rows(rows, &[]);
    let wire = wire(&emitted.emission);
    let nodes = nodes(&wire);
    let seqs: Vec<_> = nodes
        .iter()
        .filter(|node| node["body"]["operation"]["identity"] == "filament.op.collection.seq")
        .collect();
    assert_eq!(seqs.len(), 1, "one seq application");
    let arguments = seqs[0]["body"]["arguments"].as_array().unwrap();
    assert_eq!(arguments.len(), 3, "{}", seqs[0]);
    assert_eq!(arguments[0]["term"], "reference");
    assert_eq!(arguments[1]["term"], "reference");
    assert_eq!(arguments[2]["term"], "binding");
    assert!(
        nodes
            .iter()
            .all(|node| node["body"]["operation"]["identity"] != "filament.op.collection.map"),
        "seq does not lower through map"
    );
    let ranges: Vec<_> = nodes
        .iter()
        .filter(|node| {
            node["node_tag"] == "bounded_domain" && node["semantic_form"] == "integer_range"
        })
        .collect();
    assert!(!ranges.is_empty());
    for range in ranges {
        let members = range["body"]["members"].as_array().unwrap();
        assert_eq!(members.len(), 2, "{range}");
        for member in members {
            assert_eq!(member["value"]["term"], "literal", "{range}");
        }
    }
}

/// QSL-2729: the strict reader refuses a `seq` application that does not
/// carry the seq identity over its bounds: the same bytes with the identity
/// rewritten to `map`, and with an `integer_range` member rewritten to a
/// reference, are each refused.
#[test]
fn a_seq_row_with_a_foreign_identity_or_range_body_is_refused() {
    let rows = "population A::config_history from C::config_history;\n\
         object A::ConfigVersion from C::ConfigVersion { versionNumber = \
         if size(seq(i in 0 .. 1: i)) = 2 then self.versionNumber else self.versionNumber; }";
    let (emitted, _) = emit_rows(rows, &[]);
    assert!(read(&emitted).is_ok(), "the unmutated package reads");
    let original: Value = serde_json::from_slice(emitted.emission.package.bytes()).unwrap();
    let refused = |edit: &dyn Fn(&mut Value)| {
        let mut wire = original.clone();
        edit(&mut wire);
        read_bytes(&emitted, &serde_json::to_vec(&wire).unwrap()).is_err()
    };
    assert!(refused(&|wire| {
        for node in wire["semantic_graph"]["nodes"].as_array_mut().unwrap() {
            if node["body"]["operation"]["identity"] == "filament.op.collection.seq" {
                node["body"]["operation"]["identity"] = json!("filament.op.collection.map");
            }
        }
    }));
    assert!(refused(&|wire| {
        for node in wire["semantic_graph"]["nodes"].as_array_mut().unwrap() {
            if node["semantic_form"] == "integer_range" {
                node["body"]["members"][0]["value"] =
                    json!({"term": "reference", "target": node["node_id"]});
            }
        }
    }));
}

/// FSpec FR-341 row binders (SR-1735002 FND-002): over an operation with a
/// Boolean parameter `flag`, a step row binds `self` at level 0 and `flag`
/// at level 1, each a `parameter` node, whether the row passes `flag`,
/// `not flag` or leaves it open (`_`).
#[trace("FSpec-FR-375-AC-22", "FSpec-TC-310")]
#[test]
fn a_row_parameter_above_self_binds_at_level_one() {
    for arguments in ["(self, flag)", "(self, not flag)", "(self, _)"] {
        let step = format!(
            "step C::ConfigVersion::attemptUpdate -> A::ConfigVersion::attemptUpdate{arguments};"
        );
        let (unit, documents) = rows_refinement_with(
            &format!("{MAPS}\n{step}"),
            &["attemptUpdate"],
            RowsModel {
                flag: true,
                ..RowsModel::default()
            },
        );
        let package = modelled_with_documents(&unit, &documents, Vec::new());
        let emission = emit_checked(&package).expect("the refinement emits");
        let mut parameters: Vec<(String, String)> = wire(&emission)["semantic_graph"]["nodes"]
            .as_array()
            .expect("nodes")
            .iter()
            .filter(|node| node["semantic_form"] == "parameter")
            .map(|parameter| {
                let text = |name: &str| {
                    super::protocol_graph::member(&parameter["body"], name)["value"]
                        .as_str()
                        .expect("a literal")
                        .to_owned()
                };
                (text("name"), text("level"))
            })
            .filter(|(name, _)| name == "self" || name == "flag")
            .collect();
        parameters.sort();
        parameters.dedup();
        assert_eq!(
            parameters,
            [
                ("flag".to_owned(), "1".to_owned()),
                ("self".to_owned(), "0".to_owned())
            ],
            "{arguments}"
        );
        // The read-back waits on IR-1077 (`operation_rows_read_back`).
    }
}

/// FSpec FR-322-AC-129: an owner that is not proof-eligible (an `any`
/// step) still carries every step row's region, and no `generated`
/// occurrence.
#[trace("FSpec-FR-322-AC-129", "FSpec-TC-233", "FSpec-TC-310")]
#[test]
fn an_ineligible_owner_has_step_rows_and_no_generated_occurrence() {
    let row = "step C::ConfigVersion::attemptUpdate -> any;";
    let (emitted, unit) = emit_rows(&format!("{MAPS}\n{row}"), &["attemptUpdate"]);
    let node = refinement_node(&emitted.emission);
    assert_eq!(
        node["occurrences"],
        json!([{"role": "declaration", "ordinal": 0}])
    );
    assert_eq!(node["body"]["steps"][0]["target"], json!({"kind": "any"}));
    let written = wire(&emitted.emission);
    let (start, end) = span_of(&unit, row);
    assert_eq!(written["refinement_step_rows"][0]["region"]["start"], start);
    assert_eq!(written["refinement_step_rows"][0]["region"]["end"], end);
}

/// FSpec FR-375 `assume` and `ensure`: each names its operation's
/// `operation_anchor` with the written kind and granularity, and an
/// operation's step row names that anchor as its `source_node` (no class
/// catalog), and an abstract target's operation its own anchor.
#[trace("FSpec-FR-375-AC-21", "FSpec-TC-310")]
#[test]
fn fairness_and_operation_rows_name_operation_anchors() {
    let (emitted, _) = emit_rows(
        &format!(
            "{MAPS}\n\
             step C::ConfigVersion::attemptUpdate -> A::ConfigVersion::attemptUpdate(self);\n\
             assume fair weak each C::ConfigVersion::attemptUpdate;\n\
             ensure fair strong whole A::ConfigVersion::attemptUpdate;"
        ),
        &["attemptUpdate"],
    );
    let written = super::wire(&emitted.emission);
    let node = nodes(&written)
        .iter()
        .find(|node| node["node_tag"] == "relation" && node["semantic_form"] == "refinement")
        .expect("one refinement relation node");
    let anchor = |key: &Value| {
        nodes(&written)
            .iter()
            .find(|candidate| candidate["node_id"] == *key)
            .unwrap_or_else(|| panic!("a node {key}"))["semantic_form"]
            .clone()
    };
    let body = &node["body"];
    let assume = &body["assume"][0];
    assert_eq!(
        (&assume["kind"], &assume["granularity"]),
        (&json!("weak"), &json!("each"))
    );
    assert_eq!(anchor(&assume["operation"]), "operation_anchor");
    let ensure = &body["ensure"][0];
    assert_eq!(
        (&ensure["kind"], &ensure["granularity"]),
        (&json!("strong"), &json!("whole"))
    );
    assert_eq!(anchor(&ensure["operation"]), "operation_anchor");
    let step = &body["steps"][0];
    assert_eq!(step["source_node"], assume["operation"]);
    assert_eq!(step["target"]["operation"], ensure["operation"]);
    assert_eq!(anchor(&step["target"]["receiver"]["target"]), "parameter");
}

/// The step and `assume` rows read back with each `operation_anchor`
/// resolved against its declaring type.
#[trace("FSpec-FR-375-AC-21", "FSpec-TC-310")]
#[test]
fn operation_rows_read_back() {
    let (emitted, _) = emit_rows(
        &format!(
            "{MAPS}\n\
             step C::ConfigVersion::attemptUpdate -> A::ConfigVersion::attemptUpdate(self);\n\
             assume fair weak each C::ConfigVersion::attemptUpdate;"
        ),
        &["attemptUpdate"],
    );
    let admitted = read(&emitted);
    assert!(admitted.is_ok(), "the rows read back: {admitted:?}");
}

/// A protocol subject `A::Local` refined by the concrete protocol `Impl`,
/// whose step rows are `rows`.
fn protocol_rows(rows: &[&str]) -> (String, Vec<Vec<u8>>) {
    protocol_rows_running("sequence Main { }", rows)
}

/// [`protocol_rows`] whose concrete protocol `Impl` runs `run`.
pub(super) fn protocol_rows_running(run: &str, rows: &[&str]) -> (String, Vec<Vec<u8>>) {
    let (unit, documents) = protocol_subject();
    let unit = unit.replace(
        "refinement R using inf abstract A::Local concrete C {}",
        &format!(
            "protocol Impl using p over (input: C::Widget) on origin {{\n\
             role w on C::Widget;\n\
             channel ch from w to w carries Boolean ordering unordered delivery unknown \
             capacity 2 overflow block;\n\
             run {run}\n\
             finish Done as (d: Boolean) {{ true }};\n\
             }}\n\
             refinement R using inf abstract A::Local concrete C {{\n{}\n}}",
            rows.join("\n")
        ),
    );
    (unit, documents)
}

/// The protocol-subject rows of [`protocol_rows`]: the finish, then the
/// channel's two classes.
pub(super) const PROTOCOL_ROWS: [&str; 3] = [
    "step lose C::Impl::ch -> stutter;",
    "step C::Impl::Done -> stutter;",
    "step duplicate C::Impl::ch -> stutter;",
];

/// A protocol subject's step rows read back through IR's catalog rebuild.
#[trace("FSpec-FR-375-AC-19", "FSpec-TC-310")]
#[test]
fn protocol_step_rows_read_back() {
    let (unit, documents) = protocol_rows(&PROTOCOL_ROWS);
    let package = modelled_with_documents(&unit, &documents, Vec::new());
    let emission = emit_checked(&package).expect("the protocol rows emit");
    let admitted = read(&Emitted {
        package,
        emission,
        documents,
    });
    assert!(admitted.is_ok(), "the rows read back: {admitted:?}");
}

/// FSpec FR-375-AC-19 (the declaration-naming rows): a protocol subject
/// writes one `steps` entry per row, each naming its class catalog node.
#[trace("FSpec-FR-375-AC-19", "FSpec-TC-310")]
#[test]
fn protocol_step_rows_name_their_class_catalog_node() {
    let (unit, documents) = protocol_rows(&PROTOCOL_ROWS);
    let package = modelled_with_documents(&unit, &documents, Vec::new());
    let emission = emit_checked(&package).expect("the protocol rows emit");
    let node = refinement_node(&emission);
    let catalog = node["body"]["class_catalog"]["concrete"]
        .as_array()
        .expect("a concrete catalog");
    let steps = node["body"]["steps"].as_array().expect("steps");
    assert_eq!(steps.len(), PROTOCOL_ROWS.len());
    for step in steps {
        assert!(step.get("source_node").is_some(), "{step}");
        let entry = catalog
            .iter()
            .find(|entry| entry["class"] == step["source_class"])
            .unwrap_or_else(|| panic!("{} is catalogued", step["source_class"]));
        assert_eq!(entry["node"], step["source_node"]);
    }
}

/// [`PROTOCOL_ROWS`] with a `tso` parallel `Par` in `Impl`'s run: its
/// `fork`/`join` rows and the `memory drain` and `memory flush` rows.
const MEMORY_RUN: &str = "sequence Main { parallel Par memory tso { branch a sequence Ay { } \
     branch b sequence Bee { } } join all [a, b]; }";
const MEMORY_ROWS: [&str; 7] = [
    "step memory flush -> stutter;",
    "step lose C::Impl::ch -> stutter;",
    "step fork C::Impl::Par -> stutter;",
    "step memory drain -> stutter;",
    "step C::Impl::Done -> stutter;",
    "step join C::Impl::Par -> stutter;",
    "step duplicate C::Impl::ch -> stutter;",
];

/// The checked package and emission of [`protocol_rows_running`].
fn memory_emission(run: &str, rows: &[&str]) -> Emitted {
    let (unit, documents) = protocol_rows_running(run, rows);
    let package = modelled_with_documents(&unit, &documents, Vec::new());
    let emission = emit_checked(&package).expect("the memory rows emit");
    Emitted {
        package,
        emission,
        documents,
    }
}

/// FSpec FR-375-AC-19 (the memory rows, QSL-1181): the `memory drain` and
/// `memory flush` rows name no declaration, so they carry no
/// `source_node`; every other row carries one.
#[trace("FSpec-FR-375-AC-19", "FSpec-TC-310")]
#[test]
fn memory_rows_carry_no_source_node() {
    let emitted = memory_emission(MEMORY_RUN, &MEMORY_ROWS);
    let node = refinement_node(&emitted.emission);
    let steps = node["body"]["steps"].as_array().expect("steps");
    assert_eq!(steps.len(), MEMORY_ROWS.len());
    let mut memory: Vec<&str> = Vec::new();
    for step in steps {
        let class = step["source_class"].as_str().expect("a class");
        if class.starts_with("memory ") {
            assert!(step.get("source_node").is_none(), "{step}");
            memory.push(class);
        } else {
            assert!(step.get("source_node").is_some(), "{step}");
        }
    }
    memory.sort_unstable();
    assert_eq!(memory, ["memory drain", "memory flush"]);
}

/// FSpec FR-375-AC-23 and AC-26: over `parallel` controls defaulting to
/// `sc`, `tso` and `ra` (and a second `sc`), the concrete catalog holds
/// `memory drain` once per model in the order `ra`, `sc`, `tso`, each with
/// `drain: store-buffer-flush` and no `node` or `binder_types`, then
/// `memory flush` once for `tso`.
#[trace("FSpec-FR-375-AC-23", "FSpec-FR-375-AC-26", "FSpec-TC-310")]
#[test]
fn memory_catalog_entries_are_one_drain_per_model_then_flush() {
    let parallel = |name: &str, memory: &str| {
        format!(
            "parallel {name} memory {memory} {{ branch a sequence {name}A {{ }} \
             branch b sequence {name}B {{ }} }} join all [a, b];"
        )
    };
    let run = format!(
        "sequence Main {{ {} {} {} {} }}",
        parallel("Sc", "sc"),
        parallel("Tso", "tso"),
        parallel("Ra", "ra"),
        parallel("Again", "sc"),
    );
    let mut rows: Vec<String> = PROTOCOL_ROWS.iter().map(|row| (*row).to_owned()).collect();
    for name in ["Sc", "Tso", "Ra", "Again"] {
        rows.push(format!("step fork C::Impl::{name} -> stutter;"));
        rows.push(format!("step join C::Impl::{name} -> stutter;"));
    }
    rows.push("step memory drain -> stutter;".to_owned());
    rows.push("step memory flush -> stutter;".to_owned());
    let rows: Vec<&str> = rows.iter().map(String::as_str).collect();
    let emitted = memory_emission(&run, &rows);
    let node = refinement_node(&emitted.emission);
    let memory: Vec<&Value> = node["body"]["class_catalog"]["concrete"]
        .as_array()
        .expect("a concrete catalog")
        .iter()
        .filter(|entry| {
            entry["class"]
                .as_str()
                .is_some_and(|class| class.starts_with("memory "))
        })
        .collect();
    assert_eq!(
        memory,
        [
            &json!({"class": "memory drain", "memory_model": "ra", "drain": "store-buffer-flush"}),
            &json!({"class": "memory drain", "memory_model": "sc", "drain": "store-buffer-flush"}),
            &json!({"class": "memory drain", "memory_model": "tso", "drain": "store-buffer-flush"}),
            &json!({"class": "memory flush", "memory_model": "tso"}),
        ]
    );
}

/// The memory rows and catalog entries read back through IR's catalog rebuild.
#[trace("FSpec-FR-375-AC-19", "FSpec-FR-375-AC-26", "FSpec-TC-310")]
#[test]
fn memory_rows_read_back() {
    let emitted = memory_emission(MEMORY_RUN, &MEMORY_ROWS);
    let admitted = read(&emitted);
    assert!(admitted.is_ok(), "the memory rows read back: {admitted:?}");
}

/// IR's verdict on `envelope`, a rewrite of `emitted`'s package.
fn refinement_verdict(emitted: &Emitted, envelope: &Value, _position: usize) -> String {
    let mut evidence = read_evidence(&emitted.emission);
    for document in &emitted.documents {
        evidence
            .insert_domain_package_document(package_identity(document), document.to_vec())
            .expect("a fresh evidence key");
    }
    match filament_contract_model::read_checked_package(
        &jcs(envelope),
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        &evidence,
    ) {
        filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(_) => {
            "admitted".to_owned()
        }
        filament_contract_model::CheckedPackageDispatchResult::Refused(refusal) => format!(
            "{:?} at {} ({:?})",
            refusal.code,
            refusal.loci[0]
                .path
                .as_ref()
                .map_or("-", |path| path.as_str()),
            refusal.cause
        ),
        other => format!("{other:?}"),
    }
}

/// FSpec FR-375-AC-21's refusal half over FSL's admitted population and
/// object rows, every identity recomputed so each join is reached: a
/// wrong-kind object-row type key and a wrong-kind `semantic_type` refuse
/// `invalid_model_binding`/`malformed-declaration` at that member, and an
/// absent local `abstract` key refuses `missing_declaration`/`missing-name`.
#[trace("FSpec-FR-375-AC-21", "FSpec-TC-310")]
#[test]
fn a_refinement_row_or_header_key_of_the_wrong_kind_or_absent_refuses_at_its_member() {
    let (emitted, _) = emit_rows(MAPS, &[]);
    let wire = wire(&emitted.emission);
    let position = nodes(&wire)
        .iter()
        .position(|node| node["node_tag"] == "relation" && node["semantic_form"] == "refinement")
        .expect("one refinement relation node");
    assert_eq!(refinement_verdict(&emitted, &wire, position), "admitted");
    let at = |member: &str| format!("/semantic_graph/nodes/{position}/{member}");
    let population =
        wire["semantic_graph"]["nodes"][position]["body"]["populations"][0]["concrete"].clone();

    // The object type, now named by no member, leaves the dependencies.
    let mut object_type = wire.clone();
    let node = &mut object_type["semantic_graph"]["nodes"][position];
    let concrete_type = node["body"]["objects"][0]["concrete_type"].clone();
    node["body"]["objects"][0]["concrete_type"] = population.clone();
    node["dependencies"]
        .as_array_mut()
        .expect("dependencies")
        .retain(|dependency| *dependency != concrete_type);
    let verdict = refinement_verdict(&emitted, &object_type, position);
    assert!(
        verdict.starts_with("InvalidModelBinding at ")
            && verdict.contains(&at("body/objects/0/concrete_type"))
            && verdict.ends_with("(Some(MalformedDeclaration))"),
        "{verdict}"
    );

    let mut semantic_type = wire.clone();
    semantic_type["semantic_graph"]["nodes"][position]["semantic_type"] = population;
    let verdict = refinement_verdict(&emitted, &semantic_type, position);
    assert!(
        verdict.starts_with("InvalidModelBinding at ")
            && verdict.contains(&at("semantic_type"))
            && verdict.ends_with("(Some(MalformedDeclaration))"),
        "{verdict}"
    );

    let mut absent = wire.clone();
    let graph = fsl_semantics::check::wire_id::WireGraph::of_package_value(&wire).unwrap();
    let root = absent["semantic_graph"]["nodes"][position]["body"]["abstract"].clone();
    let foreign = |package: &str| {
        fsl_foundation::node_wire::node_key_to_json(
            &NodeKey::new(
                package.to_owned(),
                vec![filament_exact::PathSegment::Text("missing".to_owned())],
                0,
            )
            .expect("a fixture key is a valid structural identity"),
        )
        .expect("a structural node id")
    };
    let missing = foreign(root["package"].as_str().expect("a package name"));
    let node = &mut absent["semantic_graph"]["nodes"][position];
    node["body"]["abstract"] = missing.clone();
    for dependency in node["dependencies"].as_array_mut().expect("dependencies") {
        if *dependency == root {
            *dependency = missing.clone();
        }
    }
    node["dependencies"]
        .as_array_mut()
        .expect("dependencies")
        .sort_by_key(|dependency| {
            let id = serde_json::from_value(dependency.clone()).expect("a typed node id");
            graph
                .key_in_row(position, &id)
                .expect("a node id in this row")
        });
    let verdict = refinement_verdict(&emitted, &absent, position);
    assert!(
        verdict.starts_with("MissingDeclaration at ")
            && verdict.contains(&at("body/abstract"))
            && verdict.ends_with("(Some(MissingName))"),
        "{verdict}"
    );

    // An external `abstract` key naming a package that is no direct
    // dependency of this one.
    let mut external = wire.clone();
    let node = &mut external["semantic_graph"]["nodes"][position];
    let local = node["body"]["abstract"].clone();
    node["body"]["abstract"] =
        serde_json::json!({"package": "elsewhere", "node": foreign("elsewhere")});
    node["dependencies"]
        .as_array_mut()
        .expect("dependencies")
        .retain(|dependency| *dependency != local);
    let verdict = refinement_verdict(&emitted, &external, position);
    assert!(
        verdict.starts_with("MissingDeclaration at ")
            && verdict.contains(&at("body/abstract"))
            && verdict.ends_with("(Some(MissingSelection))"),
        "{verdict}"
    );
}

/// FSpec FR-375-AC-21's ordering half: with every identity recomputed, an
/// object row whose two fields are written out of name order refuses
/// `invalid_semantic_graph` at the first offending entry.
#[trace("FSpec-FR-375-AC-21", "FSpec-TC-310")]
#[test]
fn an_out_of_order_row_refuses_at_its_first_offending_entry() {
    let (unit, documents) = rows_refinement_with(
        "population A::config_history from C::config_history;\n\
         object A::ConfigVersion from C::ConfigVersion { versionNumber = self.versionNumber; epoch = self.epoch; }",
        &[],
        RowsModel {
            epoch: true,
            ..RowsModel::default()
        },
    );
    let package = modelled_with_documents(&unit, &documents, Vec::new());
    let emission = emit_checked(&package).expect("the two-field refinement emits");
    let emitted = Emitted {
        package,
        emission,
        documents,
    };
    let wire = wire(&emitted.emission);
    let position = nodes(&wire)
        .iter()
        .position(|node| node["node_tag"] == "relation" && node["semantic_form"] == "refinement")
        .expect("one refinement relation node");
    assert_eq!(refinement_verdict(&emitted, &wire, position), "admitted");
    let fields = &wire["semantic_graph"]["nodes"][position]["body"]["objects"][0]["fields"];
    let names: Vec<&str> = fields
        .as_array()
        .expect("fields")
        .iter()
        .map(|field| field["name"].as_str().expect("a name"))
        .collect();
    assert_eq!(names, ["epoch", "versionNumber"]);

    let mut swapped = wire.clone();
    swapped["semantic_graph"]["nodes"][position]["body"]["objects"][0]["fields"]
        .as_array_mut()
        .expect("fields")
        .swap(0, 1);
    let verdict = refinement_verdict(&emitted, &swapped, position);
    assert!(
        verdict.starts_with("InvalidSemanticGraph at ")
            && verdict.contains(&format!(
                "/semantic_graph/nodes/{position}/body/objects/0/fields/1"
            )),
        "{verdict}"
    );
}

/// FR-901-AC-1 (TC-2540): every row form FSpec FR-322 "Refinement row
/// expressions" defines is written, so a refinement with a `history` row,
/// a whole-population row or a `seq` row checks and emits; none refuses
/// `RefinementNotEmitted`.
#[trace("TC-2540", "FR-901-AC-1")]
#[test]
fn history_population_and_seq_rows_emit() {
    let step = "step C::ConfigVersion::attemptUpdate -> A::ConfigVersion::attemptUpdate(self);";
    let object = |field: &str| {
        format!(
            "population A::config_history from C::config_history;\n\
             object A::ConfigVersion from C::ConfigVersion {{ {field} }}"
        )
    };
    let cases = [
        (
            format!(
                "{MAPS}\n{step}\nhistory C::ConfigVersion.last : Int[0, 1] = 0 \
                 {{ on C::ConfigVersion::attemptUpdate : 0; }}"
            ),
            vec!["attemptUpdate"],
        ),
        (
            object("versionNumber = count(s in C::config_history where s.versionNumber = 1);"),
            Vec::new(),
        ),
        (
            object(
                "versionNumber = if size(seq(i in 0 .. 1: i)) = 2 then self.versionNumber \
                 else self.versionNumber;",
            ),
            Vec::new(),
        ),
    ];
    for (rows, operations) in cases {
        let (emitted, _) = emit_rows(&rows, &operations);
        assert!(
            !emitted.emission.package().bytes().is_empty(),
            "{rows}: the refinement is written"
        );
    }
}

/// The refusals of `unit` over `documents`, which must not check.
fn history_refusals(
    unit: &str,
    documents: &[Vec<u8>],
) -> Vec<fsl_semantics::check::SemanticCheckRefusal> {
    let packages = fsl_model_intake::package_input(documents.iter().map(Vec::as_slice)).unwrap();
    assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .map(|_| ())
        .expect_err("the unit refuses")
}

const HISTORY_STEP: &str =
    "step C::ConfigVersion::attemptUpdate -> A::ConfigVersion::attemptUpdate(self);";

/// FR-901-AC-1 (TC-2540): an initial that is not a present option, an absent
/// option included, is an inline `literal` term typed at the history's node,
/// and a present-option initial is a reference to an `option_value` node of
/// that type (FSpec FR-375 `histories`); each package is admitted by the
/// strict reader, and the refinement body holds the `histories` row.
#[trace("TC-2540", "FR-901-AC-1")]
#[test]
fn history_initials_of_each_literal_form_are_written() {
    for (declared, initial, update, inline) in [
        ("Int[0, 1]", "0", "0", Some(("integer", json!("0")))),
        ("Boolean", "false", "false", Some(("boolean", json!(false)))),
        (
            "Text[0, 8; nfc]",
            "\"boot\"",
            "self.last",
            Some(("text", json!("boot"))),
        ),
        (
            "Rational[0, 10; 1, 2]",
            "rational(1, 2)",
            "self.last",
            Some(("rational", json!("1/2"))),
        ),
        (
            "Decimal[0, 1000; 0, 2; nearest-even]",
            "decimal(150, 1)",
            "self.last",
            Some(("decimal", json!("15.0"))),
        ),
        (
            "Option<Int[0, 1]>",
            "none",
            "none",
            Some(("none", Value::Null)),
        ),
        ("Option<Int[0, 1]>", "0", "none", None),
    ] {
        let rows = format!(
            "{MAPS}\n{HISTORY_STEP}\nhistory C::ConfigVersion.last : {declared} = {initial} \
             {{ on C::ConfigVersion::attemptUpdate : {update}; }}"
        );
        let (emitted, _) = emit_rows(&rows, &["attemptUpdate"]);
        let node = refinement_node(&emitted.emission);
        let histories = node["body"]["histories"].as_array().expect("histories");
        assert_eq!(histories.len(), 1, "{declared}: {histories:?}");
        assert_eq!(histories[0]["name"], "last", "{declared}");
        let term = &histories[0]["initial"];
        match inline {
            Some((value_kind, value)) => {
                assert_eq!(
                    *term,
                    json!({
                        "term": "literal",
                        "type": histories[0]["type"],
                        "value_kind": value_kind,
                        "value": value,
                    }),
                    "{declared} = {initial}"
                );
            }
            None => {
                assert_eq!(term["term"], "reference", "{declared} = {initial}");
                let wire = wire(&emitted.emission);
                let node_of = |target: &Value| {
                    nodes(&wire)
                        .iter()
                        .find(|node| node["node_id"] == *target)
                        .expect("the referenced node")
                };
                let target = node_of(&term["target"]);
                assert_eq!(target["semantic_form"], "option_value", "{target}");
                assert_eq!(target["semantic_type"], histories[0]["type"], "{target}");
                let member = &target["body"]["members"][0];
                assert_eq!(member["name"], "value", "{target}");
                let payload = node_of(&member["value"]["target"]);
                assert_eq!(payload["semantic_form"], "literal", "{payload}");
                assert_eq!(payload["body"]["value"], "0", "{payload}");
            }
        }
        assert_eq!(
            histories[0]["updates"].as_array().map(Vec::len),
            Some(1),
            "{declared}"
        );
        let admitted = read(&emitted);
        assert!(admitted.is_ok(), "{declared}: {admitted:?}");
    }
}

/// FR-901-AC-2 and FSpec FR-322 "History read" (TC-2540): a row that reads a
/// history field (`self.last` in an update) is the application
/// `filament.op.refinement.history` over the receiver, typed at the history's
/// node; the package reads back, and emitting twice gives the same bytes.
#[trace("TC-2540", "FR-901-AC-2")]
#[test]
fn a_history_read_is_a_refinement_history_application_and_reads_back() {
    let rows = format!(
        "{MAPS}\n{HISTORY_STEP}\nhistory C::ConfigVersion.last : Int[0, 1] = 0 \
         {{ on C::ConfigVersion::attemptUpdate : self.last; }}"
    );
    let (emitted, _) = emit_rows(&rows, &["attemptUpdate"]);
    let wire = wire(&emitted.emission);
    let reads: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["body"]["operation"]["identity"] == "filament.op.refinement.history")
        .collect();
    assert_eq!(reads.len(), 1, "one history-read node: {reads:?}");
    let member = &reads[0]["body"]["operation"]["member"];
    assert_eq!(member["kind"], "history");
    assert_eq!(member["name"], "last");
    assert_eq!(
        reads[0]["body"]["arguments"].as_array().map(Vec::len),
        Some(1)
    );
    let node = refinement_node(&emitted.emission);
    assert_eq!(
        reads[0]["body"]["result_type"],
        node["body"]["histories"][0]["type"]
    );
    let admitted = read(&emitted);
    assert!(
        admitted.is_ok(),
        "the history read reads back: {admitted:?}"
    );
    let (again, _) = emit_rows(&rows, &["attemptUpdate"]);
    assert_eq!(
        emitted.emission.package().bytes(),
        again.emission.package().bytes(),
        "emission is deterministic"
    );
}

/// FR-901-AC-3 (TC-2541): two refinements of one unit declaring the same
/// history refer to one history-read node, and the concrete type's
/// declaration node declares no field `last`.
#[trace("TC-2541", "FR-901-AC-3")]
#[test]
fn two_refinements_declaring_one_history_share_one_history_read_node() {
    let rows = format!(
        "{MAPS}\n{HISTORY_STEP}\nhistory C::ConfigVersion.last : Int[0, 1] = 0 \
         {{ on C::ConfigVersion::attemptUpdate : self.last; }}"
    );
    let (mut unit, documents) = rows_refinement(&rows, &["attemptUpdate"]);
    unit.push_str(&format!(
        "refinement R2 using inf abstract A concrete C {{\n{rows}\n}}\n"
    ));
    let package = modelled_with_documents(&unit, &documents, Vec::new());
    let emission = emit_checked(&package).expect("both refinements emit");
    let wire = wire(&emission);
    let refinements = nodes(&wire)
        .iter()
        .filter(|node| node["node_tag"] == "relation" && node["semantic_form"] == "refinement")
        .count();
    assert_eq!(refinements, 2);
    let reads = nodes(&wire)
        .iter()
        .filter(|node| node["body"]["operation"]["identity"] == "filament.op.refinement.history")
        .count();
    assert_eq!(reads, 1, "one history-read node for both refinements");
    for node in nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "object_type")
    {
        assert!(
            !node.to_string().contains("\"last\""),
            "no object type declares the history field: {node}"
        );
    }
}

/// FR-901-AC-4 (TC-2541): a history update that is ill-typed refuses at S3
/// with its FR-138 cause; nothing is written and no refusal is
/// `not-yet-implemented`.
#[trace("TC-2541", "FR-901-AC-4")]
#[test]
fn an_ill_typed_history_update_refuses_at_s3_not_as_not_yet_implemented() {
    let rows = format!(
        "{MAPS}\n{HISTORY_STEP}\nhistory C::ConfigVersion.last : Int[0, 1] = 0 \
         {{ on C::ConfigVersion::attemptUpdate : true; }}"
    );
    let (unit, documents) = rows_refinement(&rows, &["attemptUpdate"]);
    let found = history_refusals(&unit, &documents);
    assert!(!found.is_empty());
    for refusal in &found {
        assert_eq!(
            refusal.cause.code(),
            fsl_foundation::Code::IllTyped,
            "{refusal:?}"
        );
        assert_ne!(
            refusal.cause.cause(),
            Some("not-yet-implemented"),
            "{refusal:?}"
        );
    }
}

/// FR-901-AC-4 (TC-2541): the strict reader refuses a history row whose
/// `concrete_type` names a node that is not an object type, at that row.
#[trace("TC-2541", "FR-901-AC-4")]
#[test]
fn the_reader_refuses_a_history_row_whose_concrete_type_is_not_an_object_type() {
    let rows = format!(
        "{MAPS}\n{HISTORY_STEP}\nhistory C::ConfigVersion.last : Int[0, 1] = 0 \
         {{ on C::ConfigVersion::attemptUpdate : 0; }}"
    );
    let (emitted, _) = emit_rows(&rows, &["attemptUpdate"]);
    let wire = wire(&emitted.emission);
    let position = nodes(&wire)
        .iter()
        .position(|node| node["node_tag"] == "relation" && node["semantic_form"] == "refinement")
        .expect("one refinement relation node");
    assert_eq!(refinement_verdict(&emitted, &wire, position), "admitted");
    let mut bad = wire.clone();
    let scalar_type =
        bad["semantic_graph"]["nodes"][position]["body"]["histories"][0]["type"].clone();
    bad["semantic_graph"]["nodes"][position]["body"]["histories"][0]["concrete_type"] = scalar_type;
    let verdict = refinement_verdict(&emitted, &bad, position);
    assert!(
        verdict.contains(&format!(
            "/semantic_graph/nodes/{position}/body/histories/0/concrete_type"
        )),
        "{verdict}"
    );
}

/// FR-093-AC-19 (TC-416 step 5): the recursive `f` of FR-092's G4 to G6
/// is emitted and read back through I2 in bounded memory. The path-condition
/// frame walk of FSpec FR-825, in the emitter and in contract-ir's reader,
/// enters a recursive owner once: a reference back to a node whose body the
/// walk is inside is a recursive call, not a body to walk again.
#[trace("FR-093-AC-19", "TC-416")]
#[test]
fn recursive_f_emission_and_admission_terminate() {
    const CEILING: u64 = 256 * 1024 * 1024;
    let mut emitted = Vec::new();
    let measured = allocation_counter::measure(|| emitted = Fixture::RecursiveF.emit());
    assert!(!emitted.is_empty(), "the fixture emits a package");
    for package in &emitted {
        let read = read(package);
        assert!(
            read.is_ok(),
            "the recursive fixture is admitted: {:?}",
            read.err()
        );
    }
    assert!(
        measured.bytes_max < CEILING,
        "the recursive fixture's emission peaked at {} bytes, past {CEILING}",
        measured.bytes_max
    );
}

/// FR-093-AC-19 (TC-416): lowering's SCC refactor preserves the canonical
/// bytes of recursive packages that exercise distinct component member orders.
#[trace("FR-093-AC-19", "TC-416")]
#[test]
fn recursive_fixture_canonical_bytes_are_stable() {
    let fixtures = [
        (
            Fixture::RecursiveF,
            include_bytes!("../../../tests/fixtures/scc-order/recursive-f.json").as_slice(),
        ),
        (
            Fixture::Tree,
            include_bytes!("../../../tests/fixtures/scc-order/tree.json").as_slice(),
        ),
        (
            Fixture::ExtentRecords,
            include_bytes!("../../../tests/fixtures/scc-order/extent-records.json").as_slice(),
        ),
        (
            Fixture::CyclicEquality,
            include_bytes!("../../../tests/fixtures/scc-order/cyclic-equality.json").as_slice(),
        ),
    ];

    let mut mismatches = Vec::new();
    for (fixture, expected) in fixtures {
        let emitted = fixture.emit();
        assert_eq!(emitted.len(), 1, "{fixture:?} emits one package");
        let actual = emitted[0].emission.package.bytes();
        let first_difference = actual
            .iter()
            .zip(expected)
            .position(|(actual, expected)| actual != expected);
        if actual != expected {
            mismatches.push(format!(
                "{fixture:?}: expected {} bytes, got {} bytes, first difference at {first_difference:?}",
                expected.len(),
                actual.len(),
            ));
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

/// FSpec FR-825 and FR-290 (#826): an `operation-contract` record is written
/// only for a state clause or an operation frame. A claim owned by a model
/// refinement or a step relation carries its own capability row, so the
/// emitted package holds no `claim`/`operation_contract` node for it, though
/// the checked graph keeps the requirement.
#[trace("FR-093-AC-19", "TC-416")]
#[test]
fn a_refinement_or_step_relation_claim_writes_no_operation_contract_record() {
    use filament_checked::model::capability::Capability;
    let mut owned = 0;
    for fixture in [Fixture::RefinementV2Empty, Fixture::StepRelation] {
        for emitted in fixture.emit() {
            let graph = emitted.package.checker_record();
            let relation_claims: Vec<_> = graph
                .refinement_facts()
                .iter()
                .filter_map(|facts| facts.requirement_occurrence())
                .chain(
                    graph
                        .checked()
                        .step_relations()
                        .iter()
                        .filter_map(|relation| relation.occurrence()),
                )
                .map(|key| key.node().clone())
                .collect();
            owned += graph
                .requirements()
                .iter()
                .filter(|(claim, source)| {
                    source.requirements().kind() == Capability::OperationContract
                        && relation_claims.contains(claim.node())
                })
                .count();
            let written = wire(&emitted.emission);
            let contracts = nodes(&written)
                .iter()
                .filter(|node| {
                    node["node_tag"] == "claim" && node["semantic_form"] == "operation_contract"
                })
                .count();
            assert_eq!(
                contracts, 0,
                "{fixture:?} writes no operation-contract node"
            );
        }
    }
    assert!(
        owned > 0,
        "the fixtures hold a relation-owned operation-contract requirement"
    );
}
