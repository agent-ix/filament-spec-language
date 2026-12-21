// SPDX-License-Identifier: AGPL-3.0-or-later
//! The refinements of FR-138 and FR-141's auxiliary state (ADR-020 AX-1,
//! AX-2): `RegisterHistory`, whose abstract register keeps the value its
//! concrete register has overwritten in a history field, and `Coin`, whose
//! abstract coin fixes a hidden `side` at `toss` that the concrete `reveal`
//! shows later.
//!
//! A [`Unit`] is a pair of domain packages with their contracts; its
//! [`World`] holds the checked unit with one refinement, the initial
//! snapshots and the two model systems the tests read it through.

#![allow(
    dead_code,
    reason = "each test binary uses the part of the fixture it needs"
)]

use std::sync::Arc;

use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_exact::{StorageBox, Value};
use filament_semantic_value::checking::CheckingLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_foundation::SourceIdentity;
use fsl_package::CheckedPackage;
use fsl_replay_base::test_support::{fixture_integer_value, FixtureContext};
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{PackageDeclarations, SemanticCheckRefusal};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;
use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
use fsl_semantics::model::state::{ModelState, StateObject};
use serde_json::{json, Value as Json};

use crate::ring_world::ring_queue::{
    self, bounded, document, node, object_type, operation, population, single,
};

const BOOLEAN: &str = "ix://filament/native/Boolean";

/// A refusal of the unit with the text it is located at.
#[derive(Debug)]
pub struct Refused {
    /// The refusal.
    pub refusal: SemanticCheckRefusal,
    /// The text of the unit at its region.
    pub at: String,
}

/// Two domain packages, the contracts over them and the objects they hold.
pub struct Unit {
    /// The abstract package.
    pub abstract_package: &'static str,
    /// The concrete package.
    pub concrete_package: &'static str,
    /// The object type both models declare, and its population.
    pub object: &'static str,
    /// The population of that object type.
    pub population: &'static str,
    documents: (Vec<u8>, Vec<u8>),
    contracts: String,
    abstract_fields: Json,
    concrete_initials: Vec<Json>,
    /// Abstract initial states beyond `abstract_fields`.
    abstract_extra: Vec<Json>,
    /// The keys of the population's universe, and those present initially.
    keys: Vec<&'static str>,
    present: Vec<&'static str>,
    /// Whether the unit is checked under `CheckMode::Kernel`, for a function
    /// body that divides where `Linked` demands a proved nonzero divisor
    /// (FR-495-AC-3).
    kernel: bool,
}

/// How the concrete `Register` differs from the plain one.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Shape {
    /// One operation, `write`.
    Plain,
    /// Also `spawn`, which creates a register, and `remove`, which deletes
    /// one.
    Lifecycle,
    /// Also a subtype `SubRegister` that declares a field `last`.
    Subtype,
    /// Also a non-mutating `peek` operation, for an infinite stutter loop.
    Peeker,
    /// Also a heap-backed Integer read from the initial snapshot and held by the frame.
    Heap,
}

/// The operations of the concrete `Register`.
fn concrete_register_operations(package: &str, shape: Shape) -> Vec<Json> {
    let bit = node(package, "Bit");
    let mut operations = vec![operation(
        package,
        "Register",
        "write",
        &[("x", &bit)],
        None,
        &["value"],
    )];
    if shape == Shape::Lifecycle {
        let mut spawn = operation(package, "Register", "spawn", &[], None, &[]);
        spawn["frame"]["creates"] = json!([node(package, "Register")]);
        let mut remove = operation(package, "Register", "remove", &[], None, &[]);
        remove["frame"]["deletes"] = json!([node(package, "Register")]);
        operations.extend([spawn, remove]);
    }
    if shape == Shape::Peeker {
        operations.push(operation(package, "Register", "peek", &[], None, &[]));
    }
    operations
}

const REGISTER_SPEC: &str = "example/register-spec";
const REGISTER_IMPL: &str = "example/register-impl";
const COUNTER_SPEC: &str = "example/halting-spec";
const COUNTER_IMPL: &str = "example/halting-impl";
const PAIR_SPEC: &str = "example/pair-spec";
const PAIR_IMPL: &str = "example/pair-impl";
const COIN_SPEC: &str = "example/coin-spec";
const COIN_IMPL: &str = "example/coin-impl";
const HIDDEN_FAIRNESS_SPEC: &str = "example/hidden-fairness-spec";
const HIDDEN_FAIRNESS_IMPL: &str = "example/hidden-fairness-impl";

fn integer_field(value: i64) -> Json {
    json!({"integer": value.to_string()})
}

impl Unit {
    /// This unit checked under `CheckMode::Kernel` (FR-495-AC-3).
    pub fn kernel(mut self) -> Self {
        self.kernel = true;
        self
    }

    /// FR-138's `Register`: the abstract register keeps `value` and the
    /// `prev` the concrete register does not; `write(x)` of either.
    pub fn register() -> Self {
        Self::registers(&["r"], &["r"], Shape::Plain)
    }

    /// `Register` over the universe `keys`, of which `present` exist at the
    /// start, in the given `shape`.
    pub fn registers(keys: &[&'static str], present: &[&'static str], shape: Shape) -> Self {
        let bit = |package: &str| node(package, "Bit");
        let spec = {
            let package = REGISTER_SPEC;
            document(
                package,
                vec![
                    bounded(package, "Bit", 1),
                    object_type(
                        package,
                        "Register",
                        vec![
                            single(package, "Register", "value", &bit(package)),
                            single(package, "Register", "prev", &bit(package)),
                        ],
                        vec![operation(
                            package,
                            "Register",
                            "write",
                            &[("x", &bit(package))],
                            None,
                            &["value", "prev"],
                        )],
                    ),
                ],
                vec![population(package, "regs", "Register")],
            )
        };
        let concrete = {
            let package = REGISTER_IMPL;
            let mut fields = vec![single(package, "Register", "value", &bit(package))];
            if shape == Shape::Heap {
                fields.push(single(
                    package,
                    "Register",
                    "payload",
                    "ix://filament/native/Integer",
                ));
            }
            document(
                package,
                vec![
                    bounded(package, "Bit", 1),
                    object_type(
                        package,
                        "Register",
                        fields,
                        concrete_register_operations(package, shape),
                    ),
                    // A type no refinement row names, for a clause about a
                    // field it does not declare.
                    object_type(package, "Other", Vec::new(), Vec::new()),
                ]
                .into_iter()
                .chain((shape == Shape::Subtype).then(|| {
                    let mut sub = object_type(
                        package,
                        "SubRegister",
                        vec![single(package, "SubRegister", "last", &bit(package))],
                        Vec::new(),
                    );
                    sub["supertypes"] = json!([node(package, "Register")]);
                    sub
                }))
                .collect(),
                vec![{
                    let mut regs = population(package, "regs", "Register");
                    if shape == Shape::Subtype {
                        regs["members"] =
                            json!([node(package, "Register"), node(package, "SubRegister")]);
                    }
                    regs
                }],
            )
        };
        let mut concrete_initial = json!({"value": integer_field(0)});
        if shape == Shape::Heap {
            concrete_initial["payload"] =
                json!({"integer":"340282366920938463463374607431768211456"});
        }
        Self {
            kernel: false,
            keys: keys.to_vec(),
            present: present.to_vec(),
            abstract_package: REGISTER_SPEC,
            concrete_package: REGISTER_IMPL,
            object: "Register",
            population: "regs",
            documents: (spec, concrete),
            contracts: "post SpecWrite using v on Spec::Register::write { self.value = x and self.prev = pre(self.value) }\n\
                        post ImplWrite using v on Impl::Register::write { self.value = x }\n"
                .to_owned(),
            abstract_fields: json!({"value": integer_field(0), "prev": integer_field(0)}),
            concrete_initials: vec![concrete_initial],
            abstract_extra: Vec::new(),
        }
    }

    /// FR-143-AC-2's `Halting`: the abstract `Counter` of ADR-020 §8 with
    /// `value: Int[0, 2]` and `inc`, and a concrete `Counter` whose `inc` is
    /// enabled while `self.value < limit`. `terminals` is the unit's
    /// `terminal` declarations, over the aliases `Spec` and `Impl`.
    pub fn halting(limit: u32, terminals: &str) -> Self {
        let counter = |package: &'static str| {
            let level = node(package, "Level");
            document(
                package,
                vec![
                    bounded(package, "Level", 2),
                    object_type(
                        package,
                        "Counter",
                        vec![single(package, "Counter", "value", &level)],
                        vec![operation(package, "Counter", "inc", &[], None, &["value"])],
                    ),
                ],
                vec![population(package, "counters", "Counter")],
            )
        };
        Self {
            kernel: false,
            keys: vec!["c"],
            present: vec!["c"],
            abstract_package: COUNTER_SPEC,
            concrete_package: COUNTER_IMPL,
            object: "Counter",
            population: "counters",
            documents: (counter(COUNTER_SPEC), counter(COUNTER_IMPL)),
            contracts: format!(
                "pre SpecCanInc using v on Spec::Counter::inc {{ self.value < 2 }}\n\
                 post SpecInc using v on Spec::Counter::inc {{ pre(self.value) < 2 and self.value = pre(self.value) + 1 }}\n\
                 pre ImplCanInc using v on Impl::Counter::inc {{ self.value < {limit} }}\n\
                 post ImplInc using v on Impl::Counter::inc {{ pre(self.value) < 2 and self.value = pre(self.value) + 1 }}\n\
                 {terminals}\n"
            ),
            abstract_fields: json!({"value": integer_field(0)}),
            concrete_initials: vec![json!({"value": integer_field(0)})],
            abstract_extra: Vec::new(),
        }
    }

    /// A concrete `tick` that stutters visibly and an abstract `M` with a
    /// bounded hidden `h` field and the named abstract operations. The
    /// operation clauses are supplied by hidden-field liveness fixtures.
    pub fn hidden_fairness_model(
        hidden_max: u32,
        hidden_initial: i64,
        abstract_operations: &[&str],
        contracts: &str,
    ) -> Self {
        Self::hidden_fairness_model_over(
            hidden_max,
            hidden_initial,
            abstract_operations,
            (&["tick"], &[]),
            contracts,
        )
    }

    /// [`Self::hidden_fairness_model`] whose concrete subject has the named
    /// operations, each modifying `concrete.1`.
    pub fn hidden_fairness_model_over(
        hidden_max: u32,
        hidden_initial: i64,
        abstract_operations: &[&str],
        concrete: (&[&str], &[&str]),
        contracts: &str,
    ) -> Self {
        let model = |package: &'static str, abstract_side: bool| {
            let level = node(package, "Level");
            let bit = node(package, "Bit");
            let operations = if abstract_side {
                abstract_operations
                    .iter()
                    .map(|name| operation(package, "M", name, &[], None, &["v", "h"]))
                    .collect()
            } else {
                concrete
                    .0
                    .iter()
                    .map(|name| operation(package, "M", name, &[], None, concrete.1))
                    .collect()
            };
            let object = if abstract_side {
                object_type(
                    package,
                    "M",
                    vec![
                        single(package, "M", "v", &bit),
                        single(package, "M", "h", &level),
                    ],
                    operations,
                )
            } else {
                object_type(
                    package,
                    "M",
                    vec![single(package, "M", "v", &bit)],
                    operations,
                )
            };
            document(
                package,
                vec![
                    bounded(package, "Bit", 1),
                    bounded(package, "Level", hidden_max),
                    object,
                ],
                vec![population(package, "ms", "M")],
            )
        };
        Self {
            kernel: false,
            keys: vec!["m"],
            present: vec!["m"],
            abstract_package: HIDDEN_FAIRNESS_SPEC,
            concrete_package: HIDDEN_FAIRNESS_IMPL,
            object: "M",
            population: "ms",
            documents: (
                model(HIDDEN_FAIRNESS_SPEC, true),
                model(HIDDEN_FAIRNESS_IMPL, false),
            ),
            contracts: contracts.to_owned(),
            abstract_fields: json!({
                "v": integer_field(0),
                "h": integer_field(hidden_initial),
            }),
            concrete_initials: vec![json!({"v": integer_field(0)})],
            abstract_extra: Vec::new(),
        }
    }

    /// Add further abstract snapshots that differ only in hidden `h`.
    pub fn with_hidden_initials(mut self, hidden_values: &[i64]) -> Self {
        self.abstract_extra = hidden_values
            .iter()
            .map(|hidden| {
                json!({
                    "v": integer_field(0),
                    "h": integer_field(*hidden),
                })
            })
            .collect();
        self
    }

    /// FR-143-AC-3's `Pair`: abstract and concrete `Pair` with `a` and `b` in
    /// `Int[0, 1]` and the operations `flipA` and `flipB`, each of which
    /// negates its field.
    pub fn pair() -> Self {
        let pair = |package: &'static str| {
            let bit = node(package, "Bit");
            document(
                package,
                vec![
                    bounded(package, "Bit", 1),
                    object_type(
                        package,
                        "Pair",
                        vec![
                            single(package, "Pair", "a", &bit),
                            single(package, "Pair", "b", &bit),
                        ],
                        vec![
                            operation(package, "Pair", "flipA", &[], None, &["a"]),
                            operation(package, "Pair", "flipB", &[], None, &["b"]),
                        ],
                    ),
                ],
                vec![population(package, "pairs", "Pair")],
            )
        };
        let negate = |model: &str| {
            format!(
                "post {model}FlipA using v on {model}::Pair::flipA {{ self.a = 1 - pre(self.a) }}\n\
                 post {model}FlipB using v on {model}::Pair::flipB {{ self.b = 1 - pre(self.b) }}\n"
            )
        };
        Self {
            kernel: false,
            keys: vec!["p"],
            present: vec!["p"],
            abstract_package: PAIR_SPEC,
            concrete_package: PAIR_IMPL,
            object: "Pair",
            population: "pairs",
            documents: (pair(PAIR_SPEC), pair(PAIR_IMPL)),
            contracts: negate("Spec") + &negate("Impl"),
            abstract_fields: json!({"a": integer_field(0), "b": integer_field(0)}),
            concrete_initials: vec![json!({"a": integer_field(0), "b": integer_field(0)})],
            abstract_extra: Vec::new(),
        }
    }

    /// A `Pair` whose models both declare `flipA`, `flipB` and `setA(x)`, the
    /// concrete model also `peek`, under `contracts` (see [`probe_contracts`])
    /// and starting at each of `initials`, the abstract one at each too.
    pub fn probe_pair(contracts: String, initials: &[(i64, i64)]) -> Self {
        let pair = |package: &'static str, concrete: bool| {
            let bit = node(package, "Bit");
            let mut operations = vec![
                operation(package, "Pair", "flipA", &[], None, &["a"]),
                operation(package, "Pair", "flipB", &[], None, &["b"]),
                operation(package, "Pair", "setA", &[("x", &bit)], None, &["a"]),
            ];
            if concrete {
                operations.push(operation(package, "Pair", "peek", &[], None, &[]));
            }
            document(
                package,
                vec![
                    bounded(package, "Bit", 1),
                    object_type(
                        package,
                        "Pair",
                        vec![
                            single(package, "Pair", "a", &bit),
                            single(package, "Pair", "b", &bit),
                        ],
                        operations,
                    ),
                ],
                vec![population(package, "pairs", "Pair")],
            )
        };
        let fields = |(a, b): &(i64, i64)| json!({"a": integer_field(*a), "b": integer_field(*b)});
        Self {
            kernel: false,
            keys: vec!["r"],
            present: vec!["r"],
            abstract_package: PAIR_SPEC,
            concrete_package: PAIR_IMPL,
            object: "Pair",
            population: "pairs",
            documents: (pair(PAIR_SPEC, false), pair(PAIR_IMPL, true)),
            contracts,
            abstract_fields: fields(&initials[0]),
            concrete_initials: initials.iter().map(fields).collect(),
            abstract_extra: initials[1..].iter().map(fields).collect(),
        }
    }

    /// FR-141-AC-4's `Coin`, with `initials` concrete initial states: the
    /// first has every field false and 0; with three, the second has `face`
    /// 1 and the third has `tossed` true (FR-141-AC-11's `Coin3`).
    pub fn coin(initials: usize) -> Self {
        Self::coin_model(initials, false)
    }

    /// `Coin` whose contract text `from` is `to`.
    pub fn coin_with_contracts(from: &str, to: &str) -> Self {
        let mut unit = Self::coin(1);
        assert_eq!(
            unit.contracts.matches(from).count(),
            1,
            "{from} occurs once"
        );
        unit.contracts = unit.contracts.replace(from, to);
        unit
    }

    /// `Coin` with two more concrete operations: `peek`, which changes
    /// nothing, and `tossZero`, a `toss` that the abstract `tossZero` pairs
    /// with the choice `side` 0.
    pub fn coin_extended() -> Self {
        Self::coin_model(1, true)
    }

    fn coin_model(initials: usize, extended: bool) -> Self {
        let bit = |package: &str| node(package, "Bit");
        let spec = {
            let package = COIN_SPEC;
            document(
                package,
                vec![
                    bounded(package, "Bit", 1),
                    object_type(
                        package,
                        "Coin",
                        vec![
                            single(package, "Coin", "tossed", BOOLEAN),
                            single(package, "Coin", "side", &bit(package)),
                            single(package, "Coin", "shown", BOOLEAN),
                            single(package, "Coin", "face", &bit(package)),
                        ],
                        [
                            operation(package, "Coin", "toss", &[], None, &["tossed", "side"]),
                            operation(package, "Coin", "show", &[], None, &["shown", "face"]),
                        ]
                        .into_iter()
                        .chain(extended.then(|| {
                            operation(package, "Coin", "tossZero", &[], None, &["tossed", "side"])
                        }))
                        .collect(),
                    ),
                ],
                vec![population(package, "coins", "Coin")],
            )
        };
        let concrete = {
            let package = COIN_IMPL;
            document(
                package,
                vec![
                    bounded(package, "Bit", 1),
                    object_type(
                        package,
                        "Coin",
                        vec![
                            single(package, "Coin", "tossed", BOOLEAN),
                            single(package, "Coin", "shown", BOOLEAN),
                            single(package, "Coin", "face", &bit(package)),
                        ],
                        [
                            operation(package, "Coin", "toss", &[], None, &["tossed"]),
                            operation(package, "Coin", "reveal", &[], None, &["shown", "face"]),
                        ]
                        .into_iter()
                        .chain(extended.then(|| {
                            operation(package, "Coin", "tossZero", &[], None, &["tossed"])
                        }))
                        .chain(extended.then(|| operation(package, "Coin", "peek", &[], None, &[])))
                        .collect(),
                    ),
                ],
                vec![population(package, "coins", "Coin")],
            )
        };
        let state = |tossed: bool, face: i64| {
            json!({"tossed": {"boolean": tossed}, "shown": {"boolean": false},
                "face": integer_field(face)})
        };
        let mut concrete_initials = vec![state(false, 0)];
        if initials > 1 {
            concrete_initials.push(state(false, 1));
            concrete_initials.push(state(true, 0));
        }
        let more = if extended {
            "pre SpecTossZero using v on Spec::Coin::tossZero { not self.tossed }\n\
             post SpecTossedZero using v on Spec::Coin::tossZero { self.tossed and self.side = 0 }\n\
             pre ImplTossZero using v on Impl::Coin::tossZero { not self.tossed }\n\
             post ImplTossedZero using v on Impl::Coin::tossZero { self.tossed }\n"
        } else {
            ""
        };
        Self {
            kernel: false,
            keys: vec!["r"],
            present: vec!["r"],
            abstract_package: COIN_SPEC,
            concrete_package: COIN_IMPL,
            object: "Coin",
            population: "coins",
            documents: (spec, concrete),
            contracts: "pre SpecToss using v on Spec::Coin::toss { not self.tossed }\n\
                        post SpecTossed using v on Spec::Coin::toss { self.tossed }\n\
                        pre SpecShow using v on Spec::Coin::show { self.tossed and not self.shown }\n\
                        post SpecShown using v on Spec::Coin::show { self.shown and self.face = self.side }\n\
                        pre ImplToss using v on Impl::Coin::toss { not self.tossed }\n\
                        post ImplTossed using v on Impl::Coin::toss { self.tossed }\n\
                        pre ImplReveal using v on Impl::Coin::reveal { self.tossed and not self.shown }\n\
                        post ImplRevealed using v on Impl::Coin::reveal { self.shown }\n"
                .to_owned()
                + more,
            abstract_fields: json!({"tossed": {"boolean": false}, "side": integer_field(0),
                "shown": {"boolean": false}, "face": integer_field(0)}),
            concrete_initials,
            abstract_extra: Vec::new(),
        }
    }

    /// The declaration key of `path` in the abstract package.
    pub fn abstract_key(&self, path: &str) -> DeclarationKey {
        ring_queue::key(self.abstract_package, path)
    }

    /// The declaration key of `path` in the concrete package.
    pub fn concrete_key(&self, path: &str) -> DeclarationKey {
        ring_queue::key(self.concrete_package, path)
    }

    fn packages(&self) -> fsl_semantics::model::intake::ModelPackageInput {
        let fixture = FixtureContext::new();
        fsl_model_intake::package_input(
            [self.documents.0.as_slice(), self.documents.1.as_slice()],
            fixture.bounds(),
            fixture.storage(),
        )
        .unwrap()
    }

    /// The domain documents for the abstract model and the concrete model.
    pub fn model_documents(&self) -> (&[u8], &[u8]) {
        (&self.documents.0, &self.documents.1)
    }

    /// The unit's text: both models, the contracts and `body`.
    pub fn text(&self, body: &str) -> String {
        let protocol = if body.contains("protocol ") {
            "profile p = \"filament.protocol.finite-global/v1\";\n"
        } else {
            ""
        };
        format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             {protocol}\
             model Spec = \"{}\";\n\
             model Impl = \"{}\";\n\
             {}{body}\n",
            self.abstract_package, self.concrete_package, self.contracts,
        )
    }

    /// The checked graph of the unit with `body`, or its refusals.
    ///
    /// # Errors
    ///
    /// Every refusal, each with the text at its region.
    pub fn check(&self, body: &str) -> Result<SourceCheckedGraph, Vec<Refused>> {
        self.check_with_mode(
            body,
            if self.kernel {
                CheckMode::Kernel
            } else {
                CheckMode::Linked
            },
        )
    }

    /// The checked graph under `mode`, or the located refusals.
    pub fn check_with_mode(
        &self,
        body: &str,
        mode: CheckMode,
    ) -> Result<SourceCheckedGraph, Vec<Refused>> {
        self.check_with_internals(body, mode, None)
    }

    /// The checked graph under `mode` with the compilation's protocol
    /// refinement internals, or the located refusals.
    pub fn check_with_internals(
        &self,
        body: &str,
        mode: CheckMode,
        internals: Option<Json>,
    ) -> Result<SourceCheckedGraph, Vec<Refused>> {
        let packages = self.packages();
        let text = self.text(body);
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new("agent-ix", "refinement-aux"),
            "aux.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("S1 parses the unit");
        assert_eq!(parsed.diagnostics(), [], "the unit is admissible: {text}");
        let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
        let fixture = FixtureContext::new();
        let models = admit_unit(
            &built.selections().models,
            &packages,
            ModelNormalizationLimits::default(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the model selections admit")
        .with_parsed_operation_clauses(|text| {
            fsl_forms::parse_clause_form(
                &fsl_cst::ParserContext::new(),
                text,
                fsl_cst::SyntaxLimits::default(),
                fixture.bounds().cancel(),
            )
        })
        .expect("the operation clauses parse");
        let declarations = PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "fixture".to_string(),
            built,
            models,
            Vec::new(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the unit assembles");
        let declarations = match internals {
            Some(internals) => declarations.with_refinement_internals(internals),
            None => declarations.with_unwritten_refinements(),
        };
        let regions = declarations.regions();
        declarations
            .check(
                mode,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .map_err(|refusals| {
                refusals
                    .into_iter()
                    .map(|refusal| {
                        let region = regions
                            .refusal_region(&refusal)
                            .unwrap_or_else(|| panic!("{refusal:?} names a region"));
                        let (start, end) = (
                            usize::try_from(region.start()).expect("a start"),
                            usize::try_from(region.end()).expect("an end"),
                        );
                        Refused {
                            at: text[start..end].to_owned(),
                            refusal,
                        }
                    })
                    .collect()
            })
    }

    /// The refusals of the unit with `body`, which must be refused.
    pub fn refused(&self, body: &str) -> Vec<Refused> {
        match self.check(body) {
            Ok(_) => panic!("{body}: expected a refusal"),
            Err(refusals) => refusals,
        }
    }

    /// The world of the unit with `body`, which must check.
    pub fn world(&self, body: &str) -> World<'_> {
        let graph = self.check(body).unwrap_or_else(|refusals| {
            panic!("{body}: the unit checks: {refusals:?}");
        });
        World::new(self, graph)
    }

    /// The world of the unit with `body`, whose abstract protocol's internal
    /// nodes are named by `internals`.
    pub fn world_with_internals(&self, body: &str, internals: Json) -> World<'_> {
        let mode = if self.kernel {
            CheckMode::Kernel
        } else {
            CheckMode::Linked
        };
        let graph = self
            .check_with_internals(body, mode, Some(internals))
            .unwrap_or_else(|refusals| {
                panic!("{body}: the unit checks: {refusals:?}");
            });
        World::new(self, graph)
    }

    /// The world checked under `mode`.
    pub fn world_with_mode(&self, body: &str, mode: CheckMode) -> World<'_> {
        let graph = self.check_with_mode(body, mode).unwrap_or_else(|refusals| {
            panic!("{body}: the unit checks: {refusals:?}");
        });
        World::new(self, graph)
    }
}

/// An initialization snapshot of the one object `r` of `unit`'s population
/// in `package`, whose fields are `fields`.
fn snapshot(
    unit: &Unit,
    (package, _document): (&str, &[u8]),
    name: &str,
    fields: &Json,
    snapshots: &mut fsl_semantics::model::observation::DocumentProvision,
) -> DocumentRef {
    let identity = format!("{package}/{name}");
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": identity},
        "observation": "current",
        "model": {"identity": package},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": node(package, unit.population), "complete": true,
            "objects": unit.present.iter().map(|key| json!({
                "key": key, "type": node(package, unit.object), "fields": fields}))
                .collect::<Vec<_>>()}],
    });
    let bytes = snapshot.to_string().into_bytes();
    snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    DocumentRef {
        authority: "test".to_owned(),
        identity,
    }
}

/// The checked unit, the two models' documents and their initial states.
pub struct World<'u> {
    unit: &'u Unit,
    package: CheckedPackage,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    abstract_initial: DocumentRef,
    abstract_extra: Vec<DocumentRef>,
    concrete_initials: Vec<DocumentRef>,
}

impl<'u> World<'u> {
    fn new(unit: &'u Unit, graph: SourceCheckedGraph) -> Self {
        let mut snapshots = BTreeMap::new();
        let abstract_initial = snapshot(
            unit,
            (unit.abstract_package, &unit.documents.0),
            "start",
            &unit.abstract_fields,
            &mut snapshots,
        );
        let abstract_extra = unit
            .abstract_extra
            .iter()
            .enumerate()
            .map(|(index, fields)| {
                snapshot(
                    unit,
                    (unit.abstract_package, &unit.documents.0),
                    &format!("start-{}", index + 1),
                    fields,
                    &mut snapshots,
                )
            })
            .collect();
        let concrete_initials = unit
            .concrete_initials
            .iter()
            .enumerate()
            .map(|(index, fields)| {
                snapshot(
                    unit,
                    (unit.concrete_package, &unit.documents.1),
                    &format!("start-{index}"),
                    fields,
                    &mut snapshots,
                )
            })
            .collect();
        Self {
            unit,
            package: CheckedPackage::link(graph),
            packages: unit.packages(),
            snapshots,
            abstract_initial,
            abstract_extra,
            concrete_initials,
        }
    }

    /// The declaration key of `path` in the abstract package.
    pub fn abstract_key_of(&self, path: &str) -> DeclarationKey {
        self.unit.abstract_key(path)
    }

    /// The unit's checked package.
    pub fn package(&self) -> &CheckedPackage {
        &self.package
    }

    /// The unit's one refinement.
    pub fn refinement(&self) -> fsl_replay::SourceRefinement<'_> {
        let [refinement] = self.package.checked().refinements() else {
            panic!("one refinement");
        };
        fsl_replay::SourceRefinement::new(
            refinement,
            &self.package.checker_record().refinement_facts()[0],
        )
    }

    /// The abstract subject's initial snapshot.
    pub fn abstract_initial(&self) -> DocumentRef {
        self.abstract_initial.clone()
    }

    /// Every abstract initial snapshot: the first, then the extra ones.
    pub fn abstract_initials(&self) -> Vec<DocumentRef> {
        std::iter::once(self.abstract_initial.clone())
            .chain(self.abstract_extra.iter().cloned())
            .collect()
    }

    /// The request over `package` with `initial` states, the universe
    /// `{r}`.
    fn request(&self, package: &str, initial: Vec<DocumentRef>) -> ModelSimulationRequest<'_> {
        ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(&self.package),
            packages: &self.packages,
            snapshots: &self.snapshots,
            initial,
            universes: vec![PopulationUniverse {
                population: ring_queue::key(package, self.unit.population),
                keys: self.unit.keys.iter().map(|key| (*key).to_owned()).collect(),
            }],
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: ModelNormalizationLimits::default(),
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 1_000_000,
                },
                emit: fsl_package::EmitLimits::fixture(),
            },
        }
    }

    /// The concrete subject's request.
    pub fn concrete_request(&self) -> ModelSimulationRequest<'_> {
        self.request(self.unit.concrete_package, self.concrete_initials.clone())
    }

    /// The abstract subject's system, admitted under `ctx`.
    pub fn abstract_system(&self, ctx: &mut EvalContext<'_>) -> ModelSystem<'_> {
        ModelSystem::over_model(
            self.request(
                self.unit.abstract_package,
                vec![self.abstract_initial.clone()],
            ),
            self.unit.abstract_package,
            ctx,
        )
        .expect("the abstract system admits")
    }

    /// The concrete subject's system, admitted under `ctx`.
    pub fn concrete_system(&self, ctx: &mut EvalContext<'_>) -> ModelSystem<'_> {
        ModelSystem::over_model(self.concrete_request(), self.unit.concrete_package, ctx)
            .expect("the concrete system admits")
    }

    /// The concrete state with the one object `r` holding `fields`.
    pub fn concrete_state(&self, fields: &[(&str, Value)]) -> ModelState {
        self.state(self.unit.concrete_package, fields)
    }

    /// The abstract state with the one object `r` holding `fields`.
    pub fn abstract_state(&self, fields: &[(&str, Value)]) -> ModelState {
        self.state(self.unit.abstract_package, fields)
    }

    fn state(&self, package: &str, fields: &[(&str, Value)]) -> ModelState {
        self.objects(package, &[("r", fields)])
    }

    /// The concrete state holding each object of `objects`, by key and
    /// fields.
    pub fn concrete_objects(&self, objects: &[(&str, &[(&str, Value)])]) -> ModelState {
        self.objects(self.unit.concrete_package, objects)
    }

    fn objects(&self, package: &str, objects: &[(&str, &[(&str, Value)])]) -> ModelState {
        let owner = self.unit.object;
        let fixture = FixtureContext::new();
        ModelState {
            populations: BTreeMap::from([(
                ring_queue::key(package, self.unit.population),
                Arc::new(
                    objects
                        .iter()
                        .map(|(key, fields)| {
                            (
                                Arc::<str>::from(*key),
                                Arc::new(StateObject {
                                    type_identity: ring_queue::key(package, owner),
                                    fields: fields
                                        .iter()
                                        .map(|(name, value)| {
                                            (
                                                ring_queue::key(
                                                    package,
                                                    &format!("{owner}/{name}"),
                                                ),
                                                StorageBox::admitted(
                                                    value
                                                        .checked_copy(
                                                            fixture.bounds(),
                                                            fixture.storage(),
                                                        )
                                                        .expect("the fixture field copies"),
                                                    fixture.bounds(),
                                                    fixture.storage(),
                                                )
                                                .expect("the fixture field fits"),
                                            )
                                        })
                                        .collect(),
                                }),
                            )
                        })
                        .collect(),
                ),
            )]),
            extents: Vec::new(),
        }
    }
}

/// The integer `value` as a state field.
pub fn int(value: i64) -> Value {
    Value::Integer(fixture_integer_value(i128::from(value)))
}

/// The boolean `value` as a state field.
pub fn flag(value: bool) -> Value {
    Value::Boolean(value)
}

/// `RegisterHistory` with the history rows `history` (each a full `history`
/// row) and the field row `prev = self.last`.
pub fn register_history(history: &str) -> String {
    format!(
        "refinement RegisterHistory using inf abstract Spec concrete Impl {{\n\
         population Spec::regs from Impl::regs;\n\
         object Spec::Register from Impl::Register {{ prev = self.last; value = self.value; }}\n\
         {history}\n\
         step Impl::Register::write -> Spec::Register::write(self, x);\n\
         }}"
    )
}

/// FR-138's one history row.
pub const LAST: &str =
    "history Impl::Register.last : Int[0, 1] = 0 { on Impl::Register::write : pre(self.value); }";

/// The `writes` history field of FR-138-AC-4, which no row reads.
pub const WRITES: &str = "history Impl::Register.writes : Int[0, 1] = 0 { on Impl::Register::write : pre(self.writes) + 1; }";

/// A history field no row reads, which flips on every write: it tells two
/// product states with one mapped state apart.
pub const PARITY: &str = "history Impl::Register.parity : Int[0, 1] = 0 { on Impl::Register::write : (pre(self.parity) + 1) mod 2; }";

/// The `inv` history field of FR-138-AC-5: 1 for `x` = 1 and undefined for
/// `x` = 0. The spec writes `1 / x`, which no refinement row can type as an
/// `Int[0, 1]` (`/` of integers needs a `Rational` context, and a row admits
/// no integer-division law); `mod` is Euclidean in every profile.
pub const INV: &str =
    "history Impl::Register.inv : Int[0, 1] = 0 { on Impl::Register::write : (1 mod x) + 1; }";

/// The extended coin's refinement, with the object row's field rows `rows`.
pub fn coin_refines_extended(rows: &str) -> String {
    coin_refines(rows).replace(
        "}\nstep Impl::Coin::toss",
        "}\nstep Impl::Coin::tossZero -> Spec::Coin::tossZero(self);\nstep Impl::Coin::peek -> stutter;\nstep Impl::Coin::toss",
    )
}

/// The coin refinement, with the object row's field rows `rows`.
pub fn coin_refines(rows: &str) -> String {
    format!(
        "refinement CoinRefines using inf abstract Spec concrete Impl {{\n\
         population Spec::coins from Impl::coins;\n\
         object Spec::Coin from Impl::Coin {{ tossed = self.tossed; shown = self.shown; face = self.face; {rows} }}\n\
         step Impl::Coin::toss -> Spec::Coin::toss(self);\n\
         step Impl::Coin::reveal -> Spec::Coin::show(self);\n\
         }}"
    )
}

/// FR-143-AC-2's refinement `Halting` between `Unit::halting`'s models, with
/// or without its `ensure` row.
pub fn halting_refinement(ensure: bool) -> String {
    format!(
        "refinement Halting using inf abstract Spec concrete Impl {{\n\
         population Spec::counters from Impl::counters;\n\
         object Spec::Counter from Impl::Counter {{ value = self.value; }}\n\
         step Impl::Counter::inc -> Spec::Counter::inc(self);\n\
         assume fair weak Impl::Counter::inc;\n\
         {}}}",
        if ensure {
            "ensure fair weak Spec::Counter::inc;\n"
        } else {
            ""
        }
    )
}

/// FR-143-AC-3's refinement `PairRefines` between `Unit::pair`'s models,
/// with the `assume` rows `assumed`, each over an operation of `Impl::Pair`.
pub fn pair_refinement(assumed: &[&str]) -> String {
    let assume: String = assumed
        .iter()
        .map(|operation| format!("assume fair weak each Impl::Pair::{operation};\n"))
        .collect();
    format!(
        "refinement PairRefines using inf abstract Spec concrete Impl {{\n\
         population Spec::pairs from Impl::pairs;\n\
         object Spec::Pair from Impl::Pair {{ a = self.a; b = self.b; }}\n\
         step Impl::Pair::flipA -> Spec::Pair::flipA(self);\n\
         step Impl::Pair::flipB -> Spec::Pair::flipB(self);\n\
         {assume}ensure fair weak each Spec::Pair::flipB;\n\
         }}"
    )
}

/// FR-143-AC-4's `RegisterHistory` without its `prev` row, so the abstract
/// `prev` is hidden, with an `ensure` row on `Spec::Register::write`.
pub fn hidden_register_history() -> String {
    register_history(LAST)
        .replace(" prev = self.last;", "")
        .replace(
            "step Impl::Register::write",
            "ensure fair weak Spec::Register::write;\nstep Impl::Register::write",
        )
}

/// `RegisterHistory` with an `ensure` row on `Spec::Register::write`.
pub fn register_history_ensured() -> String {
    register_history(LAST).replace(
        "step Impl::Register::write",
        "ensure fair weak Spec::Register::write;\nstep Impl::Register::write",
    )
}

/// A precondition no state satisfies.
pub const NEVER: &str = "self.a = 0 and self.a = 1";

/// The contracts of [`Unit::probe_pair`]: a precondition for each concrete
/// operation (`flipA`, `flipB`, `setA`, `peek`) and each abstract one
/// (`flipA`, `flipB`, `setA`), empty for none, and the postconditions that
/// negate `a` and `b` and set `a`.
pub fn probe_contracts(concrete: [&str; 4], abstract_: [&str; 3]) -> String {
    const OPERATIONS: [&str; 4] = ["flipA", "flipB", "setA", "peek"];
    let mut contracts = String::new();
    for (model, guards) in [("Impl", &concrete[..]), ("Spec", &abstract_[..])] {
        for (operation, guard) in OPERATIONS.iter().zip(guards) {
            if !guard.is_empty() {
                contracts += &format!(
                    "pre {model}Pre{operation} using v on {model}::Pair::{operation} {{ {guard} }}\n"
                );
            }
        }
        contracts += &format!(
            "post {model}FlipA using v on {model}::Pair::flipA {{ self.a = 1 - pre(self.a) }}\n\
             post {model}FlipB using v on {model}::Pair::flipB {{ self.b = 1 - pre(self.b) }}\n\
             post {model}SetA using v on {model}::Pair::setA {{ self.a = x }}\n"
        );
    }
    contracts
}

/// The refinement of [`Unit::probe_pair`]'s models, with the fairness `rows`
/// (each a whole `assume fair ...;` or `ensure fair ...;` line).
pub fn probe_refinement(rows: &[&str]) -> String {
    let rows: String = rows.iter().map(|row| format!("{row}\n")).collect();
    format!(
        "refinement Probe using inf abstract Spec concrete Impl {{\n\
         population Spec::pairs from Impl::pairs;\n\
         object Spec::Pair from Impl::Pair {{ a = self.a; b = self.b; }}\n\
         step Impl::Pair::flipA -> Spec::Pair::flipA(self);\n\
         step Impl::Pair::flipB -> Spec::Pair::flipB(self);\n\
         step Impl::Pair::setA -> Spec::Pair::setA(self, x);\n\
         step Impl::Pair::peek -> stutter;\n\
         {rows}}}"
    )
}
