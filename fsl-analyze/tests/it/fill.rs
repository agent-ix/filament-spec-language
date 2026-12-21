// SPDX-License-Identifier: AGPL-3.0-or-later
#![allow(
    dead_code,
    reason = "shared model fixture support spans split integration test binaries"
)]
//! ADR-027 §7's worked example as a fixture: the `test/fill` domain package
//! (population `cells` of `Cell`, fields `v` and `w: Int[0, 3]`, operations
//! `inc`, `setTwo`, `bump`, `flag` and `nudge(peer: Cell)` modifying their
//! receiver's `v`, `flag` with a Boolean result, and `touch`, which modifies
//! nothing and is always enabled), a native unit
//! that selects it as `M` with their contracts, protocols over it, and the
//! snapshots and protocol subjects the protocol tests build from it.

use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeSet;
use std::num::NonZeroUsize;

use filament_checked::key::DeclarationKey;
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{Cancel, Value};
use filament_semantic_value::checking::CheckingLimits;
use fsl_eval::model_subject::{ModelInstance, ModelSubject, ProtocolSubject, RoleBinding};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimState, ModelSimulationRequest, ModelSystem, PopulationUniverse,
    TerminalClass,
};
use fsl_eval::simulation::protocol::{
    MemoryModel, ProtocolState, ProtocolSystem, ProtocolTransition, Ra, Reachable, ResolvedMemory,
    Sc, StepKind, Tso,
};
use fsl_eval::simulation::StateKey;
use fsl_eval::simulation::SubjectSystem;
use fsl_foundation::SourceIdentity;
use fsl_package::{CheckedPackage, ClockConfiguration, TemporalClockSelection};
use fsl_replay_base::test_support::prelude::FixtureNumberExt;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, FixtureContext};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{admit_unit, meaning};
use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
use serde_json::{json, Value as Json};

use crate::shared_world::{self, ModelDocuments, OperationClauses, UnitSource};
use crate::route::TestRoot;

pub(crate) const PACKAGE: &str = "test/fill";

fn ident(suffix: &str) -> String {
    format!("ix://{PACKAGE}/{suffix}")
}

pub(crate) fn key(suffix: &str) -> DeclarationKey {
    DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident(suffix),
    }
}

fn origin(identity: &str) -> Json {
    json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
        "inputIdentities": [identity]}})
}

fn wire_type(identity: &str, kind: &str, extra: Json) -> Json {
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
}

fn level() -> Json {
    bounded("Level", "3")
}

/// The integer value type `name`, from 0 to `max`.
fn bounded(name: &str, max: &str) -> Json {
    let identity = ident(name);
    let constraint = |keyword: &str, value: &str| {
        json!({
            "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"), "origin": origin(&identity),
        })
    };
    wire_type(
        &identity,
        "value_type",
        json!({"scalar": "integer",
            "constraints": [constraint("min", "0"), constraint("max", max)]}),
    )
}

/// The operation `name` of `Cell` over the `Cell` parameters `params`,
/// modifying its receiver's `v` when `modifies` (ADR-027 §7's `modifies
/// self.v`), with a Boolean result when `returns`.
fn operation(name: &str, params: &[&str], modifies: bool, returns: bool) -> Json {
    let identity = ident(&format!("Cell/{name}"));
    let params: Vec<Json> = params
        .iter()
        .map(|parameter| {
            let parameter_identity = format!("{identity}/{parameter}");
            json!({
                "identity": parameter_identity, "name": parameter, "typeRef": ident("Cell"),
                "presence": "required", "nullable": false, "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": origin(&parameter_identity),
            })
        })
        .collect();
    let mut operation = json!({
        "identity": identity, "name": name, "params": params, "pre": [], "post": [],
        "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
            "startLine": 1, "startColumn": 1}},
        "frame": {"modifies": [],
            "modifies_receiver": if modifies { vec![ident("Cell/v")] } else { Vec::new() },
            "creates": [], "deletes": []},
    });
    if returns {
        operation["returns"] = json!({"typeRef": "ix://filament/native/Boolean", "nullable": false,
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true}});
    }
    operation
}

/// The domain package.
pub(crate) fn document() -> Vec<u8> {
    let cell = ident("Cell");
    let constructs: Vec<Json> = [
        ("object_type", meaning::OBJECT_TYPE),
        ("population", meaning::POPULATION),
        ("value_type", meaning::VALUE_TYPE),
        ("record_value_type", meaning::RECORD_VALUE_TYPE),
    ]
    .into_iter()
    .map(|(name, meaning)| {
        json!({"kind": {"module": PACKAGE, "name": name}, "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record", "members": {},
                "meaning": meaning}})
    })
    .chain([json!({"kind": {"module": PACKAGE, "name": "variant_type"},
        "moduleVersion": "1.0.0",
        "construct": {"identity": "none", "shape": "enumeration",
            "members": {"variants": "required"}, "meaning": meaning::VARIANT_TYPE}})])
    .collect();
    let value = ident("Cell/v");
    let weight = ident("Cell/w");
    let population = ident("cells");
    // A record type of one field, whose type is `type_ref`.
    let record = |name: &str, field: &str, type_ref: &str, presence: &str| {
        let identity = ident(&format!("{name}/{field}"));
        let member = json!({
            "identity": identity, "name": field, "typeRef": type_ref,
            "presence": presence, "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": origin(&identity),
        });
        wire_type(
            &ident(name),
            "record_value_type",
            json!({
                "supertypes": [], "fields": [member], "operations": [],
            }),
        )
    };
    let mode_cases: Vec<Json> = ["fast", "slow"]
        .iter()
        .enumerate()
        .map(|(line, case)| {
            json!({"identity": ident(&format!("variant/Mode-{case}")), "name": case,
                "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
                    "startLine": line + 1, "startColumn": 3}}})
        })
        .collect();
    let fields: Vec<Json> = [("v", &value), ("w", &weight)]
        .into_iter()
        .map(|(name, field)| {
            json!({
                "identity": field, "name": name, "typeRef": ident("Level"),
                "presence": "required", "nullable": false, "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": origin(field),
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
            level(),
            bounded("Tally", "0"),
            bounded("RecoveryBalance", "1"),
            wire_type(&cell, "object_type", json!({
                "supertypes": [],
                "fields": fields,
                "operations": [
                    operation("inc", &[], true, false),
                    operation("setTwo", &[], true, false),
                    operation("bump", &[], true, false),
                    operation("flag", &[], true, true),
                    operation("set", &[], true, false),
                    operation("touch", &[], false, false),
                    operation("nudge", &["peer"], true, false),
                    operation("dec", &[], true, false),
                ],
                "relationships": [],
            })),
            wire_type(&ident("Idle"), "object_type", json!({
                "supertypes": [], "fields": [], "operations": [], "relationships": [],
            })),
            // One record, so a `cattempt` of `Attempt` has one choice of
            // record.
            record("Attempt", "n", &ident("Tally"), "required"),
            record("Recovery", "bal", &ident("RecoveryBalance"), "required"),
            record("RefundAttempt", "ok", "ix://filament/native/Boolean", "required"),
            record("PeerAttempt", "p", &cell, "required"),
            // An optional field: three records, absent first.
            record("OptAttempt", "ok", "ix://filament/native/Boolean", "optional"),
            // An enum field: two records, named by their declared cases.
            wire_type(&ident("Mode"), "variant_type", json!({"variants": mode_cases})),
            record("ModeAttempt", "m", &ident("Mode"), "required"),
            // A field with no finite enumeration here, though bounded.
            record("TextAttempt", "s", "ix://filament/native/String", "required"),
            // An unbounded field: no finite domain.
            record("WideAttempt", "n", "ix://filament/native/Integer", "required"),
        ],
        "populations": [{
            "identity": population, "displayName": population,
            "kind": {"module": PACKAGE, "name": "population"},
            "members": [cell], "extent": "closed", "origin": origin(&population),
        }, {
            // A closed population of `Idle` objects with an empty universe,
            // for a replicated role over an empty population.
            "identity": ident("idles"), "displayName": ident("idles"),
            "kind": {"module": PACKAGE, "name": "population"},
            "members": [ident("Idle")], "extent": "closed", "origin": origin(&ident("idles")),
        }],
    })
    .to_string()
    .into_bytes()
}

/// ADR-027 §7's contracts, with `TwoPre` as `two_pre`; `bump`'s of FR-206-AC-2;
/// `flag`'s, which `inc` with a Boolean result.
pub(crate) fn contracts(two_pre: &str) -> String {
    format!(
        "pre IncPre using v on M::Cell::inc {{ self.v < 3 }}\n\
         post IncPost using v on M::Cell::inc {{ self.v - pre(self.v) = 1 }}\n\
         pre TwoPre using v on M::Cell::setTwo {{ {two_pre} }}\n\
         post TwoPost using v on M::Cell::setTwo {{ self.v = 2 }}\n\
         post BumpPost using v on M::Cell::bump {{ self.v - pre(self.v) >= 1 }}\n\
         pre FlagPre using v on M::Cell::flag {{ self.v < 3 }}\n\
         post FlagPost using v on M::Cell::flag {{ self.v - pre(self.v) = 1 }}\n\
         post SetPost using v on M::Cell::set {{ self.v = 1 }}\n\
         pre TouchPre using v on M::Cell::touch {{ true }}\n"
    )
}

/// The unit selecting the domain package as `M`, with `body` after the
/// header. The temporal profile is `t0`, infinite-trace, or `tb`, the
/// bounded false-extension profile, when `body` has a clause `using tb`.
pub(crate) fn unit_text(body: &str) -> String {
    unit_text_with("", body)
}

/// [`unit_text`] with the further header `profiles` lines.
pub(crate) fn unit_text_with(profiles: &str, body: &str) -> String {
    let protocol_profile_p = body.contains(" using p ") && !profiles.contains("profile p ");
    let protocol_profile_pp = body.contains(" using pp ") && !profiles.contains("profile pp ");
    let protocol_profiles = match (protocol_profile_p, protocol_profile_pp) {
        (true, true) => concat!(
            "profile p = \"filament.protocol.finite-global/v1\";\n",
            "profile pp = \"filament.protocol.finite-global/v1\";\n"
        ),
        (true, false) => PROTOCOL_PROFILE_P,
        (false, true) => PROTOCOL_PROFILE,
        (false, false) => "",
    };
    let has_bounded = body.contains(" using tb ");
    let has_timed = body.contains(" using t0 clock ");
    let (temporal_profiles, body) = if profiles.contains("profile t0 = ") {
        ("", body.to_owned())
    } else if has_bounded {
        (
            "profile tb = \"filament.temporal.event-position.false-extension/v1\";\n",
            body.replace(" using t0 clock ", " using tb clock "),
        )
    } else if body.contains("clock \"model-time\"") {
        (
            "profile t0 = \"filament.temporal.complete/v1\";\n",
            body.to_owned(),
        )
    } else if has_timed && body.contains("await ") {
        (
            "profile t0 = \"filament.temporal.event-position.false-extension/v1\";\n",
            body.to_owned(),
        )
    } else if has_timed {
        (
            "profile t0 = \"filament.temporal.timed/v1\";\n",
            body.to_owned(),
        )
    } else {
        (
            "profile t0 = \"filament.temporal.infinite-trace/v1\";\n",
            body.to_owned(),
        )
    };
    let time_units = if body.contains("clock \"model-time\"") {
        "dimension Time;\nunit ms : Time = rational(1, 1);\ntime M dense unit ms;\n"
    } else {
        ""
    };
    let model_profile = if time_units.is_empty() {
        "profile v = \"filament.value.complete/v1\";\n"
    } else if profiles.contains("filament.temporal.timed/v1") {
        // A timed clause needs the temporal facet on the model's time source.
        "profile v = \"filament.temporal.complete/v1\";\n"
    } else {
        "profile v = \"filament.model.complete/v1\";\n"
    };
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         {model_profile}\
         {temporal_profiles}{profiles}{protocol_profiles}\
         model M = \"{PACKAGE}\";\n\
         {time_units}{body}"
    )
}

/// The checked package of `body`.
pub(crate) fn package(body: &str) -> CheckedPackage {
    package_with("", body)
}

/// The header line selecting the protocol profile, so each protocol clause
/// the package writes has its node.
pub(crate) const PROTOCOL_PROFILE: &str = "profile pp = \"filament.protocol.finite-global/v1\";\n";

/// The protocol profile selected by `protocol_roles` fixtures as `p`.
pub(crate) const PROTOCOL_PROFILE_P: &str = "profile p = \"filament.protocol.finite-global/v1\";\n";

/// TCB-01's independent temporal selection: the checked clause or await supplies
/// `model-steps`, while this fixture explicitly selects `order-events` as
/// the event sequence authority (FSpec FR-322).
pub(crate) fn tcb_01_event_position_selection(
    package: &CheckedPackage,
) -> Vec<TemporalClockSelection> {
    let graph = package.checker_record();
    let mut selections: Vec<_> = graph
        .checked()
        .temporal_clauses()
        .iter()
        .zip(graph.temporal_clause_facts())
        .filter_map(|(temporal, facts)| {
            let clause = temporal.clause();
            if clause.profile() != TemporalProfile::EventPositionFalseExtension {
                return None;
            }
            assert_eq!(clause.clock(), "model-steps");
            Some(fsl_package::temporal_clock_selection(
                graph.source().clone(),
                facts.span(),
                ClockConfiguration::EventPosition {
                    sequence_authority: "order-events".into(),
                },
            ))
        })
        .collect();
    for protocol in graph.checked().protocols() {
        for (at, awaited) in protocol.awaits().iter().enumerate() {
            if awaited.profile() != Some(TemporalProfile::EventPositionFalseExtension) {
                continue;
            }
            assert_eq!(awaited.clock(), "model-steps");
            selections.push(fsl_package::temporal_clock_selection(
                graph.source().clone(),
                crate::claims::protocol_facts(graph, protocol)
                    .await_span(at)
                    .expect("the await's span"),
                ClockConfiguration::EventPosition {
                    sequence_authority: "order-events".into(),
                },
            ));
        }
    }
    selections
}

/// [`package`] with the further header `profiles` lines.
pub(crate) fn package_with(profiles: &str, body: &str) -> CheckedPackage {
    package_with_name("package", profiles, body)
}

/// [`package_with`] checked under `mode`, for a function declaration whose
/// Kernel semantics differ from its enclosing clauses' linked semantics.
pub(crate) fn package_with_mode(profiles: &str, body: &str, mode: CheckMode) -> CheckedPackage {
    let graph = declarations_over(document(), "package", profiles, body)
        .check(
            mode,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// The checked package of `body` that keeps each refused protocol's refusal
/// beside the clean ones.
pub(crate) fn package_with_protocol_results(body: &str) -> CheckedPackage {
    let graph = declarations_over(document(), "package", "", body)
        .check_with_protocol_results(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// [`package_with`] with a distinct package identity.
pub(crate) fn package_with_name(package_name: &str, profiles: &str, body: &str) -> CheckedPackage {
    package_over(document(), package_name, profiles, body)
}

/// [`document`] without its `Idle` object type and `idles` population, so
/// `Cell` is the model's one object type: a `time` declaration needs the
/// model to have exactly one.
pub(crate) fn single_object_document() -> Vec<u8> {
    fn strip(value: &mut Json, removed: &[String]) {
        match value {
            Json::Array(items) => {
                items.retain(|item| {
                    item.get("identity")
                        .and_then(Json::as_str)
                        .is_none_or(|identity| !removed.iter().any(|name| name == identity))
                });
                items.iter_mut().for_each(|item| strip(item, removed));
            }
            Json::Object(members) => members.values_mut().for_each(|item| strip(item, removed)),
            _ => {}
        }
    }
    let mut value: Json = serde_json::from_slice(&document()).expect("the document is JSON");
    strip(&mut value, &[ident("Idle"), ident("idles")]);
    serde_json::to_vec(&value).expect("the document serializes")
}

/// [`package_with_name`] over the model `document`.
pub(crate) fn package_over(
    document: Vec<u8>,
    package_name: &str,
    profiles: &str,
    body: &str,
) -> CheckedPackage {
    package_over_with_mode(document, package_name, profiles, body, CheckMode::Linked)
}

/// [`package_over`] with the declared functions checked under `mode`.
pub(crate) fn package_over_with_mode(
    document: Vec<u8>,
    package_name: &str,
    profiles: &str,
    body: &str,
    mode: CheckMode,
) -> CheckedPackage {
    package_source_over(
        document,
        package_name,
        &unit_text_with(profiles, body),
        mode,
    )
}

/// Compile exact source bytes against the supplied domain package.
pub(crate) fn package_source_over(
    document: Vec<u8>,
    package_name: &str,
    text: &str,
    mode: CheckMode,
) -> CheckedPackage {
    let graph = declarations_from_source(document, package_name, text)
        .check(
            mode,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{text}: the unit checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// Compile a published vector's exact source without routing it through the
/// shared-world declaration fixture. The vector keys pin checked expression
/// identities from this local source pipeline.
pub(crate) fn package_source_over_local(
    document: Vec<u8>,
    package_name: &str,
    text: &str,
    mode: CheckMode,
) -> CheckedPackage {
    let fixture = FixtureContext::new();
    let packages = fsl_model_intake::package_input(
        [document.as_slice()],
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the model package admits");
    let context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &context,
        SourceIdentity::new("agent-ix", "counter"),
        "counter.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 parses the unit");
    assert!(
        parsed.is_admissible(),
        "S1: {text}: {:?}",
        parsed.diagnostics()
    );
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the model selection admits")
    .with_parsed_operation_clauses(|clause| {
        fsl_forms::parse_clause_form(
            &context,
            clause,
            fsl_cst::SyntaxLimits::default(),
            fixture.bounds().cancel(),
        )
    })
    .expect("the operation clauses parse");
    let graph = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        package_name.to_owned(),
        built,
        models,
        Vec::new(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the unit assembles")
    .check(
        mode,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("{text}: the unit checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// The S3 refusals of the unit with `body`, each with the source text it is
/// located at, when it has a source region.
pub(crate) fn check_refusals(
    body: &str,
) -> Vec<(fsl_semantics::check::SemanticCheckRefusal, Option<String>)> {
    let declarations = declarations_over(document(), "package", "", body);
    let regions = declarations.regions();
    let text = unit_text_with("", body);
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .err()
        .unwrap_or_else(|| panic!("{body}: the unit refuses"))
        .into_iter()
        .map(|refusal| {
            let at = regions.refusal_region(&refusal).map(|region| {
                let start = usize::try_from(region.start()).expect("a start");
                let end = usize::try_from(region.end()).expect("an end");
                text[start..end].to_owned()
            });
            (refusal, at)
        })
        .collect()
}

/// The assembled declarations of the unit with `body` over the model
/// `document`, not yet checked.
fn declarations_over(
    document: Vec<u8>,
    package_name: &str,
    profiles: &str,
    body: &str,
) -> PackageDeclarations {
    declarations_from_source(document, package_name, &unit_text_with(profiles, body))
}

fn declarations_from_source(
    document: Vec<u8>,
    package_name: &str,
    text: &str,
) -> PackageDeclarations {
    let packages =
        fsl_model_intake::package_input([document.as_slice()], fixture_bounds(), fixture_storage())
            .unwrap();
    declarations_from_packages(packages, package_name, text)
}

fn declarations_from_packages(
    packages: fsl_semantics::model::intake::ModelPackageInput,
    package_name: &str,
    text: &str,
) -> PackageDeclarations {
    shared_world::declarations(
        text,
        &UnitSource {
            authority: "agent-ix",
            identity: "counter",
            path: "counter.native",
        },
        package_name,
        &packages,
        OperationClauses::Parsed,
        Vec::new(),
    )
    .expect("the unit assembles")
}

/// A checked package whose model aliases may resolve against multiple input
/// documents, for protocol subject identity controls.
pub(crate) fn package_with_documents(
    profiles: &str,
    body: &str,
    documents: &[Vec<u8>],
) -> CheckedPackage {
    let packages = fsl_model_intake::package_input(
        documents.iter().map(Vec::as_slice),
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let graph = declarations_from_packages(packages, "package", &unit_text_with(profiles, body))
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// A package that declares the protocol profile but does not select it.
/// Runtime fixtures use this when they exercise interpreter behavior that
/// the finite-global wire profile does not emit.
pub(crate) fn package_without_protocol_profile_selection(body: &str) -> CheckedPackage {
    let mut declarations = declarations_over(document(), "package", PROTOCOL_PROFILE, body);
    declarations
        .profile_selections
        .retain(|selection| selection.selection.alias != "pp");
    declarations.protocol_profile = None;
    let graph = declarations
        .with_unwritten_refinements()
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// A protocol `name` over `k: M::Cell` with role `w`, `members` before
/// `run`, the run control `run` and the finish constraint `finish`.
pub(crate) fn protocol(name: &str, members: &str, run: &str, finish: &str) -> String {
    format!(
        "protocol {name} using pp over (k: M::Cell) on origin {{\n\
         role w on M::Cell;\n\
         {members}\n\
         run {run}\n\
         finish Done as (d: Boolean) {{ {finish} }};\n\
         }}\n"
    )
}

/// An attempt `node` of `operation` with `contracts`, binder `binder` and
/// constraint `constraint`.
pub(crate) fn attempt(
    node: &str,
    operation: &str,
    contracts: &str,
    binder: &str,
    constraint: &str,
) -> String {
    format!(
        "attempt {node} by w on M::Cell::{operation} contracts [{contracts}] \
         as ({binder}: Boolean) {{ {constraint} }};"
    )
}

/// ADR-027 §7's `run` control: `fork Both` of `A` (`inc`) and `B`
/// (`setTwo`), joined `all`.
pub(crate) fn fill_run() -> String {
    format!(
        "sequence Main {{ parallel Both {{ branch left {} branch right {} }} join all [left, right]; }}",
        attempt("A", "inc", "IncPre, IncPost", "a", "true"),
        attempt("B", "setTwo", "TwoPre, TwoPost", "b", "true"),
    )
}

/// ADR-027 §7's `Fill` unit with `TwoPre` as `two_pre` and `members`.
pub(crate) fn fill_unit(two_pre: &str, members: &str) -> String {
    contracts(two_pre) + &protocol("Fill", members, &fill_run(), "d")
}

/// The documents of a subject over [`document`].
pub(crate) fn documents() -> ModelDocuments {
    ModelDocuments::new(document())
}

/// The `cells` snapshots of a subject's documents.
pub(crate) trait CellStarts {
    /// An initialization snapshot named `name` of the cells `objects`, each
    /// `(key, v)` with `w = 0`, provisioned here.
    fn start(&mut self, name: &str, objects: &[(&str, i64)]) -> DocumentRef;

    /// An initialization snapshot named `name` of the cells `objects`, each
    /// `(key, v, w)`, provisioned here.
    fn start_cells(&mut self, name: &str, objects: &[(&str, i64, i64)]) -> DocumentRef;
}

impl CellStarts for ModelDocuments {
    fn start(&mut self, name: &str, objects: &[(&str, i64)]) -> DocumentRef {
        let cells: Vec<(&str, i64, i64)> = objects
            .iter()
            .map(|(key, value)| (*key, *value, 0))
            .collect();
        self.start_cells(name, &cells)
    }

    fn start_cells(&mut self, name: &str, objects: &[(&str, i64, i64)]) -> DocumentRef {
        let objects: Vec<Json> = objects
            .iter()
            .map(|(key, value, weight)| {
                json!({"key": key, "type": ident("Cell"),
                    "fields": {"v": {"integer": value.to_string()},
                        "w": {"integer": weight.to_string()}}})
            })
            .collect();
        self.write(
            name,
            PACKAGE,
            vec![
                json!({"population": ident("cells"), "complete": true, "objects": objects}),
                json!({"population": ident("idles"), "complete": true, "objects": []}),
            ],
        )
    }
}

/// The instance of the cell `key` of `cells`.
pub(crate) fn instance(key: &str) -> ModelInstance {
    ModelInstance {
        population: self::key("cells"),
        key: key.to_owned(),
    }
}

/// The universe `{keys}` of `cells`, and the empty universe of `idles`.
pub(crate) fn universe(keys: &[&str]) -> Vec<PopulationUniverse> {
    vec![
        PopulationUniverse {
            population: key("cells"),
            keys: keys.iter().map(|key| (*key).to_owned()).collect(),
        },
        PopulationUniverse {
            population: key("idles"),
            keys: Vec::new(),
        },
    ]
}

/// The model subject over `package` from `initial` with universe `keys`.
pub(crate) fn model_subject<'a>(
    package: &'a CheckedPackage,
    documents: &'a ModelDocuments,
    initial: Vec<DocumentRef>,
    keys: &[&str],
) -> ModelSubject<'a> {
    ModelSubject {
        simulation: ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(package),
            packages: &documents.packages,
            snapshots: &documents.snapshots,
            initial,
            universes: universe(keys),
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

/// The protocol subject of `protocol` over `package`, `over` bound to the
/// cell `over` and `w` bound to the model.
pub(crate) fn subject<'a>(
    package: &'a CheckedPackage,
    documents: &'a ModelDocuments,
    initial: Vec<DocumentRef>,
    protocol: &str,
    over: &str,
) -> ProtocolSubject<'a> {
    ProtocolSubject {
        model: model_subject(package, documents, initial, &["c"]),
        protocol: protocol.to_owned(),
        over: instance(over),
        roles: vec![RoleBinding {
            role: "w".to_owned(),
            model: PACKAGE.to_owned(),
        }],
        capacities: Vec::new(),
        memory: source_memory(package, protocol),
    }
}

/// The resolved memory models of `protocol` with no request selection:
/// each outermost `parallel` at its source default (FR-219).
pub(crate) fn source_memory(package: &CheckedPackage, protocol: &str) -> ResolvedMemory {
    package
        .checked()
        .protocol(protocol)
        .map(|checked| ResolvedMemory::resolve(checked, &[]).expect("no selection resolves"))
        .unwrap_or_default()
}

/// The concrete system of `subject` under `Sc`: its steps and post-state keys
/// are the concrete ones a counterexample carries (FR-205-AC-13).
pub(crate) fn concrete_sc_system<'a>(subject: &ProtocolSubject<'a>) -> ProtocolSystem<'a, Sc> {
    let root = TestRoot::new();
    let mut exec = root.exec();
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut exec,
    )
    .expect("the subject admits");
    ProtocolSystem::new(model, subject, Sc, &mut exec).expect("the protocol system builds")
}

/// The system of `subject` under `Sc`, using the checker's cycle keys, so an
/// exhaustive search closes over duplicate and lose loops.
pub(crate) fn sc_system<'a>(subject: &ProtocolSubject<'a>) -> ProtocolSystem<'a, Sc> {
    concrete_sc_system(subject).with_cycle_keys(BTreeSet::new())
}

/// The `v` of the cell `object` at `state`.
pub(crate) fn v(state: &ModelSimState, object: &str) -> i64 {
    match state.state().populations[&key("cells")][object]
        .fields
        .get(&key("Cell/v"))
        .map(|value| &**value)
    {
        Some(Value::Integer(value)) => value.fixture_to_string().parse().expect("a small value"),
        other => panic!("{object}.v is not an integer: {other:?}"),
    }
}

/// FR-098's compile of the unit with `body`.
pub(crate) fn compiled(body: &str) -> Result<fsl_replay::EmittedUnit, fsl_replay::ReplayRefusal> {
    compiled_with("", body)
}

/// [`compiled`] with the further header `profiles` lines.
pub(crate) fn compiled_with(
    profiles: &str,
    body: &str,
) -> Result<fsl_replay::EmittedUnit, fsl_replay::ReplayRefusal> {
    let document = document();
    let fixture = FixtureContext::new();
    let packages = fsl_model_intake::package_input(
        [document.as_slice()],
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("fixture model packages admit");
    fsl_replay::compile_package(
        fsl_replay::CompileRequest::new(
            fsl_replay::CompileUnit {
                source: SourceIdentity::new("agent-ix", "counter"),
                package_name: "package".to_owned(),
                path: "counter.native",
                bytes: unit_text_with(profiles, body).as_bytes(),
            },
            &packages,
            &fsl_replay::DependencyInput::default(),
            fsl_replay::StageLimits::default(),
            fsl_replay::ReplayLimits::default(),
        ),
        &fixture.exec(),
    )
}

/// One materialized reachable state for tests that inspect protocol payloads.
pub(crate) struct Reached<M: MemoryModel = Sc> {
    pub state: ProtocolState<M>,
    pub key: StateKey,
    pub steps: Vec<(ProtocolTransition, usize)>,
}

/// The terminal class of `state` (FR-124, ADR-027 PD-1, PD-2, AE-4), read
/// from its bounded expansion.
pub(crate) fn class_of<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    state: &ProtocolState<M>,
) -> TerminalClass {
    let root = TestRoot::new();
    let mut exec = root.exec();
    let (expansion, cut) = system
        .successors_bounded(state, &mut exec)
        .expect("the state expands");
    SubjectSystem::terminal_class(system, state, &expansion, cut, &mut exec).expect("a class")
}

/// A memory model whose protocol systems `fsl-eval` explores with
/// [`ProtocolSystem::reachable`].
pub(crate) trait Explored: MemoryModel + Sized {
    /// `system`'s reachable states with at most `worker_limit` workers per
    /// breadth-first level.
    fn reach(system: &ProtocolSystem<'_, Self>, worker_limit: NonZeroUsize) -> Reachable<Self>;
}

macro_rules! explored {
    ($($model:ty),+) => {$(
        impl Explored for $model {
            fn reach(
                system: &ProtocolSystem<'_, Self>,
                worker_limit: NonZeroUsize,
            ) -> Reachable<Self> {
                let root = TestRoot::new();
                system
                    .reachable(worker_limit, fsl_eval::simulation::ExplorationLimits::default().max_states, &|| root.exec())
                    .expect("the reachable states")
            }
        }
    )+};
}

explored!(Sc, Tso, Ra);

/// Every reachable state of `system`, breadth-first from its initial states,
/// each once by its state key, successors in transition-identity order, with
/// up to the available worker count per level.
pub(crate) fn reachable<M: Explored>(system: &ProtocolSystem<'_, M>) -> Vec<Reached<M>> {
    let workers = std::thread::available_parallelism()
        .unwrap_or_else(|_| NonZeroUsize::new(1).expect("one is nonzero"));
    reachable_with_workers(system, workers).0
}

/// Explore every reachable state using at most `worker_limit` workers per
/// breadth-first level. Returns the greatest number of workers spawned for
/// one level so callers can verify that the requested parallelism was used.
pub(crate) fn reachable_with_workers<M: Explored>(
    system: &ProtocolSystem<'_, M>,
    worker_limit: NonZeroUsize,
) -> (Vec<Reached<M>>, usize) {
    let reached = M::reach(system, worker_limit);
    let root = TestRoot::new();
    let states = reached
        .states
        .iter()
        .enumerate()
        .map(|(index, node)| Reached {
            state: reached
                .state_at(system, index, &root.exec())
                .expect("the retained protocol path replays"),
            key: node.key.clone(),
            steps: node.steps.clone(),
        })
        .collect();
    (states, reached.workers)
}

/// Every maximal behaviour's projection onto its event steps (ADR-027
/// CI-3: `attempt`, `event`, `send`, `receive` and `finish`), from each
/// initial state of an acyclic `reached`, by the nodes' names' last segment.
pub(crate) fn projections(reached: &[Reached]) -> std::collections::BTreeSet<Vec<String>> {
    fn walk(
        reached: &[Reached],
        at: usize,
        prefix: &mut Vec<String>,
        out: &mut std::collections::BTreeSet<Vec<String>>,
    ) {
        if reached[at].steps.is_empty() {
            out.insert(prefix.clone());
            return;
        }
        for (transition, next) in &reached[at].steps {
            let named = match transition.kind() {
                StepKind::Attempt
                | StepKind::Recommend
                | StepKind::Event
                | StepKind::Send
                | StepKind::Receive
                | StepKind::Finish => transition
                    .node()
                    .and_then(|node| node.rsplit('/').next())
                    .map(str::to_owned),
                StepKind::Fork
                | StepKind::Join
                | StepKind::Timeout
                | StepKind::Duplicate
                | StepKind::Lose
                | StepKind::Fence
                | StepKind::Memory
                | StepKind::CAttempt
                | StepKind::CEnd
                | StepKind::CFail
                | StepKind::CTimeout
                | StepKind::CExpire
                | StepKind::Activate
                | StepKind::Spawn
                | StepKind::Retire => None,
            };
            if let Some(name) = &named {
                prefix.push(name.clone());
            }
            walk(reached, *next, prefix, out);
            if named.is_some() {
                prefix.pop();
            }
        }
    }
    let mut out = std::collections::BTreeSet::new();
    walk(reached, 0, &mut Vec::new(), &mut out);
    out
}

/// The JSON of a canonical key or identity's bytes.
pub(crate) fn json_of(bytes: &[u8]) -> Json {
    serde_json::from_slice(bytes).expect("canonical bytes are JSON")
}
