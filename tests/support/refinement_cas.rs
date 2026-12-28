// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-020 §8's `CasRefinesCounter`: the abstract `example/counter-spec` and
//! the concrete `example/counter-cas` domain packages, one native unit that
//! selects both, carries their contracts and declares the refinement, and the
//! two model systems and states the refinement tests read it through.
//!
//! [`Variant`] selects the ADR-020 §8 variants: the lost-update model (both
//! commit preconditions `self.busyX and self.tmpX < 2`, no `retry`
//! operations), a concrete initial `value`, and a `SubCounter` subtype that
//! `counters` admits and no object row names.

#![allow(
    dead_code,
    reason = "each test binary uses the part of the fixture it needs"
)]

use std::sync::Arc;

use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_exact::Value;
use filament_semantic_value::checking::CheckingLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_foundation::SourceIdentity;
use fsl_package::{link_prepared, CheckedPackage, EmitLimits, EmitRefusal, UseEmissionBudget};
use fsl_replay_base::test_support::prelude::fixture_integer_value;
use fsl_semantics::check::{ContextSourcePreparedCheckRefusal, PackageDeclarations};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{admit_unit, meaning};
use fsl_semantics::model::observation::{AdmissionFailure, DocumentRef, ObservationLimits};
use fsl_semantics::model::state::{ModelState, StateObject};
use serde_json::{json, Value as Json};

pub const SPEC: &str = "example/counter-spec";
pub const CAS: &str = "example/counter-cas";
/// A third model, a copy of the abstract one, which the unit selects as
/// `Third` and no refinement names.
pub const THIRD: &str = "example/counter-third";

/// A fixture check or prepared-owner linking failure, retaining any bounded
/// stop from the source check or package writer.
#[derive(Debug)]
pub enum RefinementCheckError {
    /// The source check refused or stopped under its caller context.
    Source(ContextSourcePreparedCheckRefusal<fsl_package::EmitRefusal>),
    /// The prepared graph could not be linked with its original owner.
    /// `EmitRefusal::Stopped` preserves a bounded stop as a distinct outcome.
    Link(EmitRefusal),
}

const INTEGER: &str = "ix://filament/native/Integer";
const BOOLEAN: &str = "ix://filament/native/Boolean";

fn ident(package: &str, suffix: &str) -> String {
    format!("ix://{package}/{suffix}")
}

/// The declaration key of `suffix` in `package`.
pub fn key(package: &str, suffix: &str) -> DeclarationKey {
    DeclarationKey {
        package: package.to_owned(),
        node: ident(package, suffix),
    }
}

fn origin(identity: &str) -> Json {
    json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
        "inputIdentities": [identity]}})
}

fn wire_type(package: &str, identity: &str, kind: &str, extra: Json) -> Json {
    let mut node = json!({
        "identity": identity, "displayName": identity,
        "kind": {"module": package, "name": kind}, "roles": [],
        "origin": origin(identity), "constraints": [], "extensions": [],
        "unknownPolicy": "reject",
    });
    for (name, value) in extra.as_object().expect("extra members") {
        node[name] = value.clone();
    }
    node
}

/// `Level`, the integer type `Int[0, 2]`.
fn level(package: &str) -> Json {
    bounded(package, "Level", "2")
}

/// The integer type `name`, `Int[0, max]`.
fn bounded(package: &str, name: &str, max: &str) -> Json {
    let identity = ident(package, name);
    let constraint = |keyword: &str, value: &str| {
        json!({
            "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": INTEGER,
            "diagnosticCode": format!("bound.{keyword}"), "origin": origin(&identity),
        })
    };
    wire_type(
        package,
        &identity,
        "value_type",
        json!({"scalar": "integer",
            "constraints": [constraint("min", "0"), constraint("max", max)]}),
    )
}

fn field(package: &str, name: &str, type_ref: &str) -> Json {
    let identity = ident(package, &format!("Counter/{name}"));
    json!({
        "identity": identity, "name": name, "typeRef": type_ref,
        "presence": "required", "nullable": false, "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": origin(&identity),
    })
}

/// A parameterless operation of `Counter` modifying `modifies`.
fn operation(package: &str, name: &str, modifies: &[&str]) -> Json {
    operation_with(package, name, &[], modifies)
}

/// An operation of `Counter` taking `params` (name, type) and modifying
/// `modifies`.
fn operation_with(package: &str, name: &str, params: &[(&str, &str)], modifies: &[&str]) -> Json {
    let identity = ident(package, &format!("Counter/{name}"));
    let params: Vec<Json> = params
        .iter()
        .map(|(parameter, type_ref)| {
            let parameter_identity = format!("{identity}/{parameter}");
            json!({
                "identity": parameter_identity, "name": parameter, "typeRef": type_ref,
                "presence": "required", "nullable": false, "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": origin(&parameter_identity),
            })
        })
        .collect();
    json!({
        "identity": identity, "name": name, "params": params, "pre": [], "post": [],
        "origin": {"source": {"sourceIdentity": ident(package, "spec"), "path": "spec.fspec",
            "startLine": 1, "startColumn": 1}},
        "frame": {
            "modifies": modifies
                .iter()
                .map(|field| ident(package, &format!("Counter/{field}")))
                .collect::<Vec<_>>(),
            "creates": [], "deletes": [],
        },
    })
}

fn document(package: &str, fields: Vec<Json>, operations: Vec<Json>, sub_counter: bool) -> Vec<u8> {
    document_with(package, fields, operations, sub_counter, false, false)
}

/// [`document`], also declaring `Bit`, the integer type `Int[0, 1]`, when
/// `bit`.
fn document_with(
    package: &str,
    fields: Vec<Json>,
    operations: Vec<Json>,
    sub_counter: bool,
    bit: bool,
    wide: bool,
) -> Vec<u8> {
    let counter = ident(package, "Counter");
    let constructs: Vec<Json> = [
        ("object_type", meaning::OBJECT_TYPE),
        ("population", meaning::POPULATION),
        ("value_type", meaning::VALUE_TYPE),
    ]
    .into_iter()
    .map(|(name, meaning)| {
        json!({"kind": {"module": package, "name": name}, "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record", "members": {},
                "meaning": meaning}})
    })
    .collect();
    let population = ident(package, "counters");
    let sub = ident(package, "SubCounter");
    let mut types = vec![
        level(package),
        wire_type(
            package,
            &counter,
            "object_type",
            json!({
                "supertypes": [], "fields": fields, "operations": operations,
                "relationships": [],
            }),
        ),
    ];
    if bit {
        types.push(bounded(package, "Bit", "1"));
    }
    if wide {
        types.push(bounded(package, "Wide", "70000"));
    }
    let mut members = vec![counter.clone()];
    if sub_counter {
        types.push(wire_type(
            package,
            &sub,
            "object_type",
            json!({
                "supertypes": [counter], "fields": [], "operations": [],
                "relationships": [],
            }),
        ));
        members.push(sub);
    }
    json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": ident(package, "spec"), "version": "1.0.0",
            "dialect": "spec-bundle"},
        "package": {"identity": package, "version": "1.0.0",
            "mappingVersions": [], "profileVersions": []},
        "occurrences": [], "extensions": [],
        "constructs": constructs,
        "types": types,
        "populations": [{
            "identity": population, "displayName": population,
            "kind": {"module": package, "name": "population"},
            "members": members, "extent": "closed", "origin": origin(&population),
        }],
    })
    .to_string()
    .into_bytes()
}

/// Which ADR-020 §8 model a [`World`] is.
#[derive(Clone, Copy, Debug)]
pub struct Variant {
    /// Both commit preconditions are `self.busyX and self.tmpX < 2`, the
    /// compare-and-set guard dropped, and there are no `retry` operations.
    pub lost_update: bool,
    /// The concrete package also declares `SubCounter`, a subtype of
    /// `Counter` that `counters` admits and no object row names.
    pub sub_counter: bool,
    /// The concrete initial snapshot's `value`.
    pub concrete_value: i64,
    /// FR-315-AC-6's `CasRefinesCounterAdd`: `Spec::Counter` gains
    /// `add(n: Bit)` and `Impl::Counter` gains `bump()` with an empty frame.
    pub add: bool,
    /// Add `visit(target: Counter)` and the concrete no-op `ping()` used to
    /// verify open object arguments when the first concrete pre-state does
    /// not map.
    pub object_argument: bool,
    /// Whether the concrete model exposes its stuttering `peek` operation.
    pub peek: bool,
    /// Whether neither worker can begin a transaction.
    pub disable_begin: bool,
    /// Whether value 2 is an intended concrete terminal state.
    pub intended_terminal: bool,
    /// Add the no-contract `tick()` operation used to exercise protocol
    /// store-buffer fairness.
    pub tick: bool,
    /// Add the no-op concrete `inc()` operation used by that fairness case.
    pub inc: bool,
    /// Replace the CAS operations with the two-state tick/inc fairness model.
    pub fairness_toggle: bool,
    /// Check the unit under `CheckMode::Kernel`, for a function body that
    /// divides where `Linked` demands a proved nonzero divisor (FR-495-AC-3).
    pub kernel: bool,
    /// The concrete model gains the no-contract `widen(n: Wide)`, whose
    /// parameter ranges over `Int[0, 70000]`, more values than FR-120
    /// enumerates.
    pub wide: bool,
}

impl Variant {
    /// The compare-and-set model.
    pub const CAS: Self = Self {
        lost_update: false,
        sub_counter: false,
        concrete_value: 0,
        add: false,
        object_argument: false,
        peek: true,
        disable_begin: false,
        intended_terminal: false,
        tick: false,
        inc: false,
        fairness_toggle: false,
        kernel: false,
        wide: false,
    };
    /// The lost-update model.
    pub const LOST_UPDATE: Self = Self {
        lost_update: true,
        ..Self::CAS
    };
    /// FR-315-AC-6's `CasRefinesCounterAdd`.
    pub const ADD: Self = Self {
        add: true,
        ..Self::CAS
    };
    /// The concrete `ping()` step takes an open object argument on the
    /// abstract `visit(target: Counter)` operation.
    pub const OBJECT_ARGUMENT: Self = Self {
        object_argument: true,
        lost_update: true,
        peek: false,
        ..Self::CAS
    };
}

/// A store in the TSO fixtures writes only its receiver's value.
fn receiver_tick(package: &str) -> Json {
    let mut tick = operation(package, "tick", &["value"]);
    tick["frame"]["modifies_receiver"] = tick["frame"]["modifies"].clone();
    tick["frame"]["modifies"] = serde_json::json!([]);
    tick
}

/// `Counter { value: Int[0, 2] }` with `inc()`, and `add(n: Bit)` when
/// `add`, under the package identity `package`.
fn spec_document(
    package: &str,
    add: bool,
    object_argument: bool,
    tick: bool,
    fairness_toggle: bool,
) -> Vec<u8> {
    let mut operations = vec![operation(package, "inc", &["value"])];
    let mut fields = vec![field(package, "value", &ident(package, "Level"))];
    if fairness_toggle {
        operations.push(operation(package, "tick0", &["value"]));
        operations.push(operation(package, "tick1", &["value"]));
    }
    if tick {
        operations.push(receiver_tick(package));
        fields.push(field(package, "id", &ident(package, "Level")));
    }
    if add {
        operations.push(operation_with(
            package,
            "add",
            &[("n", &ident(package, "Bit"))],
            &["value"],
        ));
    }
    if object_argument {
        operations.push(operation_with(
            package,
            "visit",
            &[("target", &ident(package, "Counter"))],
            &[],
        ));
    }
    document_with(package, fields, operations, false, add, false)
}

/// The compare-and-set counter of ADR-020 §8.
fn cas_document(variant: Variant) -> Vec<u8> {
    let level = ident(CAS, "Level");
    let step = |name: &str, modifies: &[&str]| operation(CAS, name, modifies);
    let mut operations = if variant.object_argument {
        vec![step("ping", &[])]
    } else if variant.fairness_toggle {
        vec![
            step("tick0", &["value"]),
            step("tick1", &["value"]),
            step("inc", &[]),
        ]
    } else if variant.tick {
        Vec::new()
    } else {
        vec![
            step("beginA", &["tmpA", "busyA"]),
            step("commitA", &["value", "busyA"]),
            step("beginB", &["tmpB", "busyB"]),
            step("commitB", &["value", "busyB"]),
        ]
    };
    if variant.peek {
        operations.push(step("peek", &[]));
    }
    if !variant.lost_update && !variant.fairness_toggle {
        operations.push(step("retryA", &["busyA"]));
        operations.push(step("retryB", &["busyB"]));
    }
    if variant.add {
        operations.push(step("bump", &[]));
    }
    if variant.wide {
        operations.push(operation_with(
            CAS,
            "widen",
            &[("n", &ident(CAS, "Wide"))],
            &[],
        ));
    }
    if variant.inc && !variant.fairness_toggle {
        operations.push(step("inc", &[]));
    }
    if variant.tick {
        operations.push(receiver_tick(CAS));
    }
    let mut fields = if variant.fairness_toggle {
        vec![field(CAS, "value", &level)]
    } else {
        vec![
            field(CAS, "value", &level),
            field(CAS, "tmpA", &level),
            field(CAS, "busyA", BOOLEAN),
            field(CAS, "tmpB", &level),
            field(CAS, "busyB", BOOLEAN),
        ]
    };
    if variant.tick {
        fields.push(field(CAS, "id", &level));
        fields.push(field(CAS, "w", &level));
    }
    document_with(
        CAS,
        fields,
        operations,
        variant.sub_counter,
        false,
        variant.wide,
    )
}

/// The contracts of one worker (`A` or `B`) of the compare-and-set model.
fn worker(name: &str, variant: Variant) -> String {
    let commit = if variant.lost_update {
        format!("self.busy{name} and self.tmp{name} < 2")
    } else {
        format!("self.busy{name} and self.tmp{name} = self.value and self.value < 2")
    };
    let retry = if variant.lost_update {
        String::new()
    } else {
        format!(
            "pre Retry{name}Pre using v on Impl::Counter::retry{name} {{ self.busy{name} and not (self.tmp{name} = self.value) }}\n\
             post Retry{name}Post using v on Impl::Counter::retry{name} {{ not self.busy{name} }}\n"
        )
    };
    let begin = if variant.disable_begin {
        "false".to_owned()
    } else {
        format!("not self.busy{name}")
    };
    format!(
        "pre Begin{name}Pre using v on Impl::Counter::begin{name} {{ {begin} }}\n\
         post Begin{name}Post using v on Impl::Counter::begin{name} {{ self.busy{name} and self.tmp{name} = pre(self.value) }}\n\
         pre Commit{name}Pre using v on Impl::Counter::commit{name} {{ {commit} }}\n\
         post Commit{name}Post using v on Impl::Counter::commit{name} {{ pre(self.tmp{name}) < 2 and self.value = pre(self.tmp{name}) + 1 and not self.busy{name} }}\n\
         {retry}"
    )
}

/// ADR-020 §8's `CasRefinesCounter`.
pub fn cas_refines_counter() -> String {
    "refinement CasRefinesCounter using inf abstract Spec concrete Impl {\n\
     population Spec::counters from Impl::counters;\n\
     object Spec::Counter from Impl::Counter { value = self.value; }\n\
     step Impl::Counter::commitA -> Spec::Counter::inc(self);\n\
     step Impl::Counter::commitB -> Spec::Counter::inc(self);\n\
     step Impl::Counter::beginA -> stutter;\n\
     step Impl::Counter::beginB -> stutter;\n\
     step Impl::Counter::retryA -> stutter;\n\
     step Impl::Counter::retryB -> stutter;\n\
     step Impl::Counter::peek -> stutter;\n\
     assume fair weak each Impl::Counter::beginA;\n\
     assume fair weak each Impl::Counter::beginB;\n\
     assume fair weak each Impl::Counter::commitA;\n\
     assume fair weak each Impl::Counter::commitB;\n\
     assume fair weak each Impl::Counter::retryA;\n\
     assume fair weak each Impl::Counter::retryB;\n\
     ensure fair weak each Spec::Counter::inc;\n\
     }"
    .to_owned()
}

/// FR-315-AC-6's `CasRefinesCounterAdd`: `CasRefinesCounter` with the row
/// `step Impl::Counter::bump -> Spec::Counter::add(self, _);`, under
/// [`Variant::ADD`].
pub fn cas_refines_counter_add() -> String {
    mutated(
        &cas_refines_counter(),
        "step Impl::Counter::peek -> stutter;\n",
        "step Impl::Counter::peek -> stutter;\n\
         step Impl::Counter::bump -> Spec::Counter::add(self, _);\n",
    )
}

/// A concrete model whose only enabled operation is the no-op `bump`, mapped
/// to the abstract `add`, which keeps the value only by adding 0, of the
/// protocol `Comp`, activated again and again (`on each`). Each instance
/// applies `add`, then its compensation of `inc` fails and ends; every other
/// step is internal, so no abstract step applies `inc`. The refinement
/// requires strong fairness of `add` and of `inc`, in that order.
///
/// Three instances of at most seven phases live at once, so check one
/// concrete step only: the closure grows with the square of the candidates.
pub fn failing_compensation() -> World {
    let source = "profile p = \"filament.protocol.finite-global/v1\";\n\
         profile t0 = \"filament.temporal.timed/v1\";\n\
         record Fwd { ok: Boolean; }\n\
         record Try { ok: Boolean; }\n\
         protocol Comp using p over (c: Spec::Counter) on each (opened: Boolean) when (opened) {\n\
         role w on Spec::Counter;\n\
         compensate Undo for Main::Paid as (fwd: Fwd) by w on Spec::Counter::inc \
         using t0 clock \"c\" {\n\
         activate first (trigger: Boolean) when { true } { }\n\
         within [0,10]; attempts 1 of Try;\n\
         retry (earlier: Try, later: Try) { false };\n\
         commit never; recover (recovery: Boolean) { recovery }; }\n\
         scheduling adversarial;\n\
         run sequence Main {\n\
         attempt a1 by w on Spec::Counter::add contracts [] as (r1: Boolean) { true };\n\
         effect Paid of Main::a1 as (pd: Fwd) { pd.ok };\n\
         event Fail by w as (failed: Boolean) { failed };\n\
         }\n\
         finish Done as (d: Boolean) { d };\n\
         }\n\
         refinement Repeats using inf abstract Spec::Comp concrete Impl {\n\
         population Spec::counters from Impl::counters;\n\
         object Spec::Counter from Impl::Counter { value = self.value; }\n\
         step Impl::Counter::bump -> Spec::Counter::add(self, _);\n\
         step Impl::Counter::commitA -> stutter;\n\
         step Impl::Counter::commitB -> stutter;\n\
         step Impl::Counter::beginA -> stutter;\n\
         step Impl::Counter::beginB -> stutter;\n\
         step Impl::Counter::retryA -> stutter;\n\
         step Impl::Counter::retryB -> stutter;\n\
         ensure fair strong Spec::Counter::add;\n\
         ensure fair strong Spec::Counter::inc;\n\
         }";
    World::with_internals(
        Variant {
            add: true,
            peek: false,
            disable_begin: true,
            ..Variant::CAS
        },
        source,
        serde_json::json!([{"refinement": "Repeats", "internal": [
            "activate Spec::Comp",
            "Spec::Comp::Paid",
            "Spec::Comp::Fail",
            "cfail Spec::Comp::Undo",
            "cend Spec::Comp::Undo",
            "Spec::Comp::Done",
        ]}]),
    )
}

/// The divergence variant of `CasRefinesCounter` (ADR-020 §8): `assume` rows
/// only for `commitA` and `commitB`.
pub fn divergence_refinement() -> String {
    cas_refines_counter()
        .lines()
        .filter(|line| {
            !line.starts_with("assume") || line.contains("commitA") || line.contains("commitB")
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// The lost-update refinement: `CasRefinesCounter` without its `retry` rows.
pub fn lost_update_refinement() -> String {
    cas_refines_counter()
        .lines()
        .filter(|line| !line.contains("retry"))
        .collect::<Vec<_>>()
        .join("\n")
}

/// `body` with the one occurrence of `from` replaced by `to`.
pub fn mutated(body: &str, from: &str, to: &str) -> String {
    assert_eq!(body.matches(from).count(), 1, "{from} occurs once");
    body.replace(from, to)
}

/// The unit text: both models, their contracts and `refinement`.
pub fn unit_text(
    documents: &fsl_semantics::model::intake::ModelPackageInput,
    refinement: &str,
    variant: Variant,
) -> String {
    let _ = documents;
    // Leading `profile` lines of `refinement` are header selections.
    let (profiles, refinement) = {
        let split = refinement
            .lines()
            .take_while(|line| line.starts_with("profile "))
            .map(|line| line.len() + 1)
            .sum::<usize>();
        refinement.split_at(split)
    };
    let workers = if variant.object_argument {
        "pre PingReady using v on Impl::Counter::ping { true }\n\
         post PingStays using v on Impl::Counter::ping { self.value = pre(self.value) }\n"
            .to_owned()
    } else if variant.tick || variant.fairness_toggle {
        String::new()
    } else {
        format!("{}{}", worker("A", variant), worker("B", variant))
    };
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         {profiles}model Spec = \"{SPEC}\";\n\
         model Impl = \"{CAS}\";\n\
         model Third = \"{THIRD}\";\n\
         {}\
         {}\
         {}{}{}{}{}{refinement}\n",
        workers,
        if variant.fairness_toggle {
            "pre CanInc using v on Spec::Counter::inc { self.value = 1 }\n\
             post Inc using v on Spec::Counter::inc { self.value = pre(self.value) }\n\
             pre SpecTick0Ready using v on Spec::Counter::tick0 { self.value = 0 }\n\
             post SpecTick0Result using v on Spec::Counter::tick0 { self.value = 1 }\n\
             pre SpecTick1Ready using v on Spec::Counter::tick1 { self.value = 1 }\n\
             post SpecTick1Result using v on Spec::Counter::tick1 { self.value = 0 }\n"
        } else {
            "pre CanInc using v on Spec::Counter::inc { self.value < 2 }\n\
             post Inc using v on Spec::Counter::inc { pre(self.value) < 2 and self.value = pre(self.value) + 1 }\n"
        },
        if variant.tick {
            "pre TickReady using v on Impl::Counter::tick { self.value < 2 }\n\
             post TickOne using v on Impl::Counter::tick { self.value = 1 }\n"
        } else {
            ""
        },
        if variant.fairness_toggle {
            "pre IncReady using v on Impl::Counter::inc { self.value = 1 }\n\
             post IncStays using v on Impl::Counter::inc { self.value = pre(self.value) }\n\
             pre ConcreteTick0Ready using v on Impl::Counter::tick0 { self.value = 0 }\n\
             post ConcreteTick0Result using v on Impl::Counter::tick0 { self.value = 1 }\n\
             pre ConcreteTick1Ready using v on Impl::Counter::tick1 { self.value = 1 }\n\
             post ConcreteTick1Result using v on Impl::Counter::tick1 { self.value = 0 }\n"
        } else if variant.inc {
            "pre IncReady using v on Impl::Counter::inc { self.value = 1 }\n\
             post IncStays using v on Impl::Counter::inc { self.value = pre(self.value) }\n"
        } else {
            ""
        },
        if variant.intended_terminal {
            "terminal ImplDone using v on Impl when { self.value = 2 };\n"
        } else {
            ""
        },
        if variant.add {
            "pre CanAdd using v on Spec::Counter::add { self.value + n <= 2 }\n\
             post Add using v on Spec::Counter::add { pre(self.value) < 2 and self.value = pre(self.value) + n }\n"
        } else {
            ""
        },
        if variant.wide {
            "pre WidenNonnegative using v on Impl::Counter::widen { n >= 0 }\n"
        } else {
            ""
        },
    )
}

/// The selected abstract, concrete and unused third model documents.
pub fn documents(variant: Variant) -> Vec<Vec<u8>> {
    vec![
        spec_document(
            SPEC,
            variant.add,
            variant.object_argument,
            variant.tick,
            variant.fairness_toggle,
        ),
        cas_document(variant),
        spec_document(THIRD, false, false, false, false),
    ]
}

/// The selected model documents admitted as one package input.
pub fn packages(variant: Variant) -> fsl_semantics::model::intake::ModelPackageInput {
    let documents = documents(variant);
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    fsl_model_intake::package_input(
        documents.iter().map(Vec::as_slice),
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap()
}

/// The linked package of the unit with `refinement`, or its typed refusal.
pub fn check(variant: Variant, refinement: &str) -> Result<CheckedPackage, RefinementCheckError> {
    check_with_internals(variant, refinement, None)
}

/// The linked package with the compilation's protocol refinement internals.
pub fn check_with_internals(
    variant: Variant,
    refinement: &str,
    internals: Option<serde_json::Value>,
) -> Result<CheckedPackage, RefinementCheckError> {
    check_with_internals_mode(variant, refinement, internals, CheckMode::Linked)
}

/// The linked package of the unit with `refinement` under `mode`.
pub fn check_with_internals_mode(
    variant: Variant,
    refinement: &str,
    internals: Option<serde_json::Value>,
    mode: CheckMode,
) -> Result<CheckedPackage, RefinementCheckError> {
    let documents = packages(variant);
    let text = unit_text(&documents, refinement, variant);
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("agent-ix", "refinement"),
        "refinement.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 parses the unit");
    assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let models = admit_unit(
        &built.selections().models,
        &documents,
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
    let mut source_owner =
        UseEmissionBudget::new(EmitLimits::new(u64::MAX), fixture.bounds().cancel());
    let graph = source_owner
        .check_source_with_execution(
            declarations,
            if variant.kernel {
                CheckMode::Kernel
            } else {
                mode
            },
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
            fixture.bounds(),
            fixture.storage(),
            false,
        )
        .map_err(RefinementCheckError::Source)?;
    link_prepared(graph, source_owner).map_err(RefinementCheckError::Link)
}

/// An initialization snapshot of the counters `keys` of `package`, whose
/// fields are each `fields`.
fn snapshot(
    package: &str,
    (fields, keys): (Json, &[String]),
    snapshots: &mut fsl_semantics::model::observation::DocumentProvision,
) -> DocumentRef {
    let objects: Vec<Json> = keys
        .iter()
        .map(|key| json!({"key": key, "type": ident(package, "Counter"), "fields": fields}))
        .collect();
    let header = json!({"identity": package});
    let name = format!("{package}/start/{fields}/{}", keys.join(","));
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": name},
        "observation": "current", "model": header,
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": ident(package, "counters"), "complete": true,
            "objects": objects}],
    });
    let bytes = snapshot.to_string().into_bytes();
    snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    DocumentRef {
        authority: "test".to_owned(),
        identity: name,
    }
}

/// The unit's package, the models' documents and their initial states.
pub struct World {
    keys: Vec<String>,
    package: CheckedPackage,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    spec_initial: DocumentRef,
    spec_one: DocumentRef,
    spec_two: DocumentRef,
    cas_initial: DocumentRef,
    third_initial: DocumentRef,
}

impl World {
    /// The world of the compare-and-set unit with `refinement`.
    pub fn new(refinement: &str) -> Self {
        Self::with(Variant::CAS, refinement)
    }

    /// The world of the unit of `variant` with `refinement`.
    pub fn with(variant: Variant, refinement: &str) -> Self {
        Self::with_keys(variant, refinement, &["c"])
    }

    /// The world of the unit checked under `mode`.
    pub fn with_mode(variant: Variant, refinement: &str, mode: CheckMode) -> Self {
        Self::with_keys_and_internals_mode(variant, refinement, &["c"], None, mode)
    }

    /// The world of the compare-and-set unit with an authored refinement
    /// internal-class binding.
    pub fn with_internals(
        variant: Variant,
        refinement: &str,
        internals: serde_json::Value,
    ) -> Self {
        Self::with_keys_and_internals(variant, refinement, &["c"], Some(internals))
    }

    /// The world of the unit with internals checked under `mode`.
    pub fn with_internals_mode(
        variant: Variant,
        refinement: &str,
        internals: serde_json::Value,
        mode: CheckMode,
    ) -> Self {
        Self::with_keys_and_internals_mode(variant, refinement, &["c"], Some(internals), mode)
    }

    /// The world of the unit of `variant` with `refinement`, whose
    /// populations hold one counter per key of `keys` (TC-900's
    /// `CasRefinesCounter2` holds `c0` and `c1`).
    pub fn with_keys(variant: Variant, refinement: &str, keys: &[&str]) -> Self {
        Self::with_keys_and_internals(variant, refinement, keys, None)
    }

    fn with_keys_and_internals(
        variant: Variant,
        refinement: &str,
        keys: &[&str],
        internals: Option<serde_json::Value>,
    ) -> Self {
        Self::with_keys_and_internals_mode(variant, refinement, keys, internals, CheckMode::Linked)
    }

    fn with_keys_and_internals_mode(
        variant: Variant,
        refinement: &str,
        keys: &[&str],
        internals: Option<serde_json::Value>,
        mode: CheckMode,
    ) -> Self {
        let keys: Vec<String> = keys.iter().map(|key| (*key).to_owned()).collect();
        let package = check_with_internals_mode(variant, refinement, internals, mode)
            .unwrap_or_else(|refusals| {
                panic!("{refinement}: the unit checks: {refusals:?}");
            });
        let mut snapshots = BTreeMap::new();
        let spec_initial_value = if variant.tick {
            json!({"value": {"integer": "0"}, "id": {"integer": "0"}})
        } else {
            json!({"value": {"integer": "0"}})
        };
        let spec_initial = snapshot(SPEC, (spec_initial_value, &keys), &mut snapshots);
        let spec_one_value = if variant.tick {
            json!({"value": {"integer": "1"}, "id": {"integer": "0"}})
        } else {
            json!({"value": {"integer": "1"}})
        };
        let spec_one = snapshot(SPEC, (spec_one_value, &keys), &mut snapshots);
        let spec_two_value = if variant.tick {
            json!({"value": {"integer": "2"}, "id": {"integer": "0"}})
        } else {
            json!({"value": {"integer": "2"}})
        };
        let spec_two = snapshot(SPEC, (spec_two_value, &keys), &mut snapshots);
        let third_initial = snapshot(
            THIRD,
            (json!({"value": {"integer": "0"}}), &keys),
            &mut snapshots,
        );
        let cas_initial = snapshot(
            CAS,
            (
                if variant.fairness_toggle {
                    json!({"value": {"integer": "0"}})
                } else if variant.tick {
                    json!({
                        "value": {"integer": variant.concrete_value.to_string()},
                        "tmpA": {"integer": "0"}, "busyA": {"boolean": false},
                        "tmpB": {"integer": "0"}, "busyB": {"boolean": false},
                        "id": {"integer": "0"}, "w": {"integer": "0"},
                    })
                } else {
                    json!({
                    "value": {"integer": variant.concrete_value.to_string()},
                    "tmpA": {"integer": "0"}, "busyA": {"boolean": false},
                    "tmpB": {"integer": "0"}, "busyB": {"boolean": false},
                    })
                },
                &keys,
            ),
            &mut snapshots,
        );
        Self {
            keys,
            package,
            packages: packages(variant),
            snapshots,
            spec_initial,
            spec_one,
            spec_two,
            cas_initial,
            third_initial,
        }
    }

    /// The domain package provision.
    pub fn package_provision(&self) -> &fsl_semantics::model::intake::ModelPackageInput {
        &self.packages
    }

    /// The snapshot provision.
    pub fn snapshot_provision(&self) -> &fsl_semantics::model::observation::DocumentProvision {
        &self.snapshots
    }

    /// The concrete subject's initial snapshot.
    pub fn concrete_initial(&self) -> DocumentRef {
        self.cas_initial.clone()
    }

    /// A distinct concrete initial snapshot with the same mapped value and
    /// `busyA` set, for checking aggregate initial-state accounting.
    pub fn concrete_initial_busy_a(&mut self) -> DocumentRef {
        let fields = json!({
            "value": {"integer": "0"},
            "tmpA": {"integer": "0"}, "busyA": {"boolean": true},
            "tmpB": {"integer": "0"}, "busyB": {"boolean": false},
        });
        snapshot(CAS, (fields, &self.keys), &mut self.snapshots)
    }

    /// The object keys each population holds.
    pub fn object_keys(&self) -> &[String] {
        &self.keys
    }

    /// The unit's checked package.
    pub fn package(&self) -> &CheckedPackage {
        &self.package
    }

    /// The abstract subject's initial snapshot.
    pub fn abstract_initial(&self) -> DocumentRef {
        self.spec_initial.clone()
    }

    /// An abstract initial snapshot whose counter's `value` is 1 (FR-144-AC-5).
    pub fn abstract_initial_one(&self) -> DocumentRef {
        self.spec_one.clone()
    }

    /// An abstract initial snapshot whose counter's `value` is 2.
    pub fn abstract_initial_two(&self) -> DocumentRef {
        self.spec_two.clone()
    }

    /// The request that builds the system over `model` with `initial`
    /// states.
    pub fn request(&self, model: &str, initial: Vec<DocumentRef>) -> ModelSimulationRequest<'_> {
        ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(&self.package),
            packages: &self.packages,
            snapshots: &self.snapshots,
            initial,
            universes: vec![PopulationUniverse {
                population: key(model, "counters"),
                keys: self.keys.clone(),
            }],
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: ModelNormalizationLimits::default(),
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 1_000_000,
                },
                emit: EmitLimits::fixture(),
            },
        }
    }

    /// The concrete subject's request.
    pub fn concrete_request(&self) -> ModelSimulationRequest<'_> {
        self.request(CAS, vec![self.cas_initial.clone()])
    }

    /// The unit's one refinement.
    pub fn refinement(&self) -> fsl_semantics::source::SourceRefinement<'_> {
        let [refinement] = self.package.checked().refinements() else {
            panic!("one refinement");
        };
        fsl_semantics::source::SourceRefinement::new(
            refinement,
            &self.package.checker_record().refinement_facts()[0],
        )
    }

    /// The abstract subject's system, admitted under `ctx`.
    pub fn abstract_system(&self, ctx: &mut EvalContext<'_>) -> ModelSystem<'_> {
        self.system(SPEC, &self.spec_initial, ctx)
    }

    /// The concrete subject's system, admitted under `ctx`.
    pub fn concrete_system(&self, ctx: &mut EvalContext<'_>) -> ModelSystem<'_> {
        self.system(CAS, &self.cas_initial, ctx)
    }

    fn system(
        &self,
        model: &str,
        initial: &DocumentRef,
        ctx: &mut EvalContext<'_>,
    ) -> ModelSystem<'_> {
        self.try_system(model, initial, ctx)
            .expect("the model system admits")
    }

    /// A system over the model `model`, or why it does not admit.
    pub fn try_system(
        &self,
        model: &str,
        initial: &DocumentRef,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelSystem<'_>, AdmissionFailure> {
        ModelSystem::over_model(self.request(model, vec![initial.clone()]), model, ctx)
    }

    /// The system over the unit's third model.
    pub fn third_system(&self, ctx: &mut EvalContext<'_>) -> ModelSystem<'_> {
        self.system(THIRD, &self.third_initial, ctx)
    }

    /// A system over `model`, a model the unit does not select.
    pub fn unselected_system(
        &self,
        model: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelSystem<'_>, AdmissionFailure> {
        self.try_system(model, &self.cas_initial, ctx)
    }
}

fn integer(value: i64) -> Value {
    Value::Integer(fixture_integer_value(i128::from(value)))
}

fn stored(value: Value) -> filament_exact::StorageBox<Value> {
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    filament_exact::StorageBox::admitted(value, fixture.bounds(), fixture.storage())
        .expect("the fixture field fits")
}

/// The abstract state with the one counter `c` at `value`.
pub fn spec_state(value: i64) -> ModelState {
    ModelState {
        populations: BTreeMap::from([(
            key(SPEC, "counters"),
            Arc::new(BTreeMap::from([(
                Arc::<str>::from("c"),
                Arc::new(StateObject {
                    type_identity: key(SPEC, "Counter"),
                    fields: BTreeMap::from([(key(SPEC, "Counter/value"), stored(integer(value)))]),
                }),
            )])),
        )]),
        extents: Vec::new(),
    }
}

/// The concrete state `(value, tmpA, busyA, tmpB, busyB)` of the one counter
/// `c`.
pub fn cas_state(value: i64, tmp_a: i64, busy_a: bool, tmp_b: i64, busy_b: bool) -> ModelState {
    let field = |name: &str, value: filament_exact::StorageBox<Value>| {
        (key(CAS, &format!("Counter/{name}")), value)
    };
    ModelState {
        populations: BTreeMap::from([(
            key(CAS, "counters"),
            Arc::new(BTreeMap::from([(
                Arc::<str>::from("c"),
                Arc::new(StateObject {
                    type_identity: key(CAS, "Counter"),
                    fields: BTreeMap::from([
                        field("value", stored(integer(value))),
                        field("tmpA", stored(integer(tmp_a))),
                        field("busyA", stored(Value::Boolean(busy_a))),
                        field("tmpB", stored(integer(tmp_b))),
                        field("busyB", stored(Value::Boolean(busy_b))),
                    ]),
                }),
            )])),
        )]),
        extents: Vec::new(),
    }
}
