// SPDX-License-Identifier: AGPL-3.0-or-later
#![allow(
    dead_code,
    reason = "shared timed fixture support spans split integration test binaries"
)]
//! A timed fixture for EN-6: the domain package `test/timed`, whose object
//! `Call` holds `phase: Int[0, 3]`, the Booleans `inflight`, `late` and
//! `retried`, and the clock fields a test names, with the operations it
//! names; and a unit over it whose body states the guards, resets, time
//! invariants and claims (ADR-026 §11's `Rpc` and the other FR-239 models).

use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeMap;

use super::{timed_fixture::Prepared, CheckedPackage, EmitLimits, V2ReadLimits};
use crate::shared_world::{self, write_snapshot, ModelDocuments, OperationClauses, UnitSource};
use filament_checked::key::DeclarationKey;
use filament_exact::ValueLimits;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_replay_base::test_support::fixture_bounds;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::meaning;
use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
use serde_json::{json, Value as Json};

pub(crate) const PACKAGE: &str = "test/timed";

fn fixture_context() -> fsl_eval::context::EvalContext<'static> {
    fsl_eval::context::EvalContext::route_root(
        fixture_bounds(),
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    )
}

fn package_input_or_panic<T, E: std::fmt::Debug>(
    result: Result<T, fsl_model_intake::ReadFailure<E>>,
) -> T {
    match result {
        Ok(input) => input,
        Err(fsl_model_intake::ReadFailure::Refused(refusal)) => {
            panic!("the timed fixture package input admits: {refusal:?}")
        }
        Err(fsl_model_intake::ReadFailure::Stopped(stop)) => std::panic::panic_any(stop),
    }
}

fn link_or_stop(result: Result<CheckedPackage, fsl_package::EmitRefusal>) -> CheckedPackage {
    match result {
        Ok(package) => package,
        Err(fsl_package::EmitRefusal::Stopped(stop)) => std::panic::panic_any(*stop),
        Err(refusal) => panic!("timed fixture source owner links: {refusal:?}"),
    }
}
pub(crate) fn ident(suffix: &str) -> String {
    format!("ix://{PACKAGE}/{suffix}")
}

fn origin(identity: &str) -> Json {
    json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
        "inputIdentities": [identity]}})
}

pub(crate) fn wire_type(identity: &str, kind: &str, extra: Json) -> Json {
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

pub(crate) fn wire_field(name: &str, type_ref: &str) -> Json {
    let identity = ident(&format!("Call/{name}"));
    let unique = type_ref != "ix://filament/native/Clock";
    json!({
        "identity": identity, "name": name, "typeRef": type_ref, "presence": "required",
        "nullable": false, "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": unique},
        "origin": origin(&identity),
    })
}

fn phase_type() -> Json {
    let identity = ident("Phase");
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
            "constraints": [constraint("min", "0"), constraint("max", "3")]}),
    )
}

/// With `scoped`, the frame modifies `modifies` on the receiver only
/// (`modifies_receiver`), as each object of a symmetric population needs.
fn operation(name: &str, modifies: &[&str], unbounded: bool, scoped: bool) -> Json {
    let identity = ident(&format!("Call/{name}"));
    // With `unbounded`, a parameter `n: Integer`, an unbounded root.
    let params: Vec<Json> = unbounded
        .then(|| {
            let parameter = format!("{identity}/n");
            json!({
                "identity": parameter, "name": "n", "typeRef": "ix://filament/native/Integer",
                "presence": "required", "nullable": false, "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": origin(&parameter),
            })
        })
        .into_iter()
        .collect();
    let fields: Vec<String> = modifies
        .iter()
        .map(|field| ident(&format!("Call/{field}")))
        .collect();
    json!({
        "identity": identity, "name": name, "params": params, "pre": [], "post": [],
        "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
            "startLine": 1, "startColumn": 1}},
        "frame": {
            "modifies": if scoped { Vec::new() } else { fields.clone() },
            "modifies_receiver": if scoped { fields } else { Vec::new() },
            "creates": [], "deletes": [],
        },
    })
}

/// The package with clock fields `clocks` and `operations` (name, the
/// fields it modifies).
pub(crate) fn document(clocks: &[&str], operations: &[(&str, &[&str])]) -> Vec<u8> {
    document_with(clocks, operations, false, false, false)
}

/// [`document`] whose frames modify the receiver only, over a population
/// that is not symmetric: a step of one object leaves the others as they are.
pub(crate) fn scoped_document(clocks: &[&str], operations: &[(&str, &[&str])]) -> Vec<u8> {
    document_with(clocks, operations, false, true, false)
}

/// [`document`] whose population is declared `symmetric` (FR-151).
pub(crate) fn symmetric_document(clocks: &[&str], operations: &[(&str, &[&str])]) -> Vec<u8> {
    document_with(clocks, operations, false, true, true)
}

/// [`document`] whose first operation also takes `n: Integer`, an
/// unbounded population root (FR-126).
pub(crate) fn document_unbounded(clocks: &[&str], operations: &[(&str, &[&str])]) -> Vec<u8> {
    document_with(clocks, operations, true, false, false)
}

fn document_with(
    clocks: &[&str],
    operations: &[(&str, &[&str])],
    unbounded: bool,
    scoped: bool,
    symmetric: bool,
) -> Vec<u8> {
    let call = ident("Call");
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
    let mut fields = vec![
        wire_field("phase", &ident("Phase")),
        wire_field("inflight", "ix://filament/native/Boolean"),
        wire_field("late", "ix://filament/native/Boolean"),
        wire_field("retried", "ix://filament/native/Boolean"),
    ];
    fields.extend(
        clocks
            .iter()
            .map(|name| wire_field(name, "ix://filament/native/Clock")),
    );
    let operations: Vec<Json> = operations
        .iter()
        .enumerate()
        .map(|(at, (name, modifies))| operation(name, modifies, unbounded && at == 0, scoped))
        .collect();
    let population = ident("calls");
    json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": ident("spec"), "version": "1.0.0", "dialect": "spec-bundle"},
        "package": {"identity": PACKAGE, "version": "1.0.0",
            "mappingVersions": [], "profileVersions": []},
        "occurrences": [], "extensions": [],
        "constructs": constructs,
        "types": [
            phase_type(),
            wire_type(&call, "object_type", json!({
                "supertypes": [], "fields": fields, "operations": operations,
                "relationships": [],
            })),
        ],
        "populations": [{
            "identity": population, "displayName": population,
            "kind": {"module": PACKAGE, "name": "population"},
            "members": [call], "extent": "closed", "origin": origin(&population),
            "symmetric": symmetric,
        }],
    })
    .to_string()
    .into_bytes()
}

/// [`document`] with the record `Timer { x: Clock; n: Phase }` and the
/// field `ts: Timer [0, max]`, a sequence (FR-230 "Clock collections").
pub(crate) fn timers_document(max: u64, operations: &[(&str, &[&str])]) -> Vec<u8> {
    let mut document: Json = serde_json::from_slice(&document(&[], operations)).expect("JSON");
    let timer = ident("Timer");
    let member = |name: &str, type_ref: &str| {
        let identity = format!("{timer}/{name}");
        json!({
            "identity": identity, "name": name, "typeRef": type_ref, "presence": "required",
            "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": origin(&identity),
        })
    };
    document["constructs"]
        .as_array_mut()
        .expect("constructs")
        .push(
            json!({"kind": {"module": PACKAGE, "name": "value_record"}, "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record", "members": {},
                "meaning": meaning::RECORD_VALUE_TYPE}}),
        );
    let types = document["types"].as_array_mut().expect("types");
    types.push(wire_type(
        &timer,
        "value_record",
        json!({"fields": [member("x", "ix://filament/native/Clock"), member("n", &ident("Phase"))]}),
    ));
    let mut ts = wire_field("ts", &timer);
    ts["multiplicity"] = json!({"lower": 0, "upper": max, "ordered": true, "unique": false});
    types[1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(ts);
    document.to_string().into_bytes()
}

/// The time units and a dense source for `M`, in ms.
pub(crate) const DENSE: &str = "dimension Time;\nunit s : Time = rational(1, 1);\n\
     unit ms : Time = rational(1, 1000) * s;\ntime M dense unit ms;\n";

/// Original immutable PM-2 shares, with an independent current activation draw.
pub(crate) fn general_original_share_world(each: bool, lower: &str, upper: &str) -> World {
    general_share_world(
        each,
        "self.x = 1 ms",
        "delay M::Call::a ~ discrete { 1 ms: 1 };\ndelay M::Call::b ~ discrete { 1 ms: 1 };\n",
        lower,
        upper,
    )
}

/// Two original identities distinguish forced ties from free proposal order.
pub(crate) fn general_free_share_world(open: bool, lower: &str, upper: &str) -> World {
    let package = document(
        &["x"],
        &[("a", &["late"]), ("b", &["phase", "inflight", "x"])],
    );
    let guard = if open {
        "self.x > 0 ms"
    } else {
        "self.x = 1 ms"
    };
    world(&package, "profile inf = \"filament.temporal.infinite-trace/v1\";\n", &format!("{}\
        pre A using v on M::Call::a {{ self.phase = 0 and {guard} }}\n\
        post TookA using v on M::Call::a {{ self.late = true }}\n\
        pre B using v on M::Call::b {{ self.phase = 0 and {guard} }}\n\
        post TookB using v on M::Call::b {{ self.phase = 1 and self.inflight = self.late and self.x = 2 ms }}\n\
        workload Shares on M {{ weight Call::a = 1; weight Call::b = 1; }}\n\
        time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
        probabilistic Lower using inf on M over (c: M::Call) under Shares on origin {{ \
        long_run_fraction holds(c.inflight and c.x >= 1 ms) weighted by delay {lower} }}\n\
        probabilistic Upper using inf on M over (c: M::Call) under Shares on origin {{ \
        long_run_fraction holds(c.inflight and c.x >= 1 ms) weighted by delay {upper} }}\n", DENSE))
}

fn general_share_world(each: bool, guard: &str, delays: &str, lower: &str, upper: &str) -> World {
    let mut package: Json = serde_json::from_slice(&document(
        &["x"],
        &[
            ("a", &["late", "retried"]),
            ("b", &["phase", "inflight", "x"]),
        ],
    ))
    .expect("the native fixture package");
    package["types"][1]["operations"][0]["params"] = json!([boolean_parameter("a", "which")]);
    package["types"][1]["operations"][1]["params"] = json!([boolean_parameter("b", "hit")]);
    let activation = if each {
        "on each (q: M::Call) when (q.phase = 1)"
    } else {
        "on origin"
    };
    let body = format!(
        "{}\
         pre A using v on M::Call::a {{ {guard} }}\n\
         post TookA using v on M::Call::a {{ \
         self.late = (pre(self.late) or not which) and \
         self.retried = (pre(self.retried) or which) }}\n\
         pre B using v on M::Call::b {{ self.phase = 0 and {guard} }}\n\
         post TookB using v on M::Call::b {{ \
         (if hit then self.phase = 1 else self.phase = 2) and \
         self.inflight = (self.late and self.retried) and self.x = 2 ms }}\n\
         random M::Call::b(hit) ~ {{ true: 1, false: 1 }};\n\
         {delays}\
         workload Shares on M {{ weight Call::a = 1; weight Call::b = 1; }}\n\
         time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
         probabilistic Lower using inf on M over (c: M::Call) under Shares {activation} {{ \
         long_run_fraction holds(c.inflight and c.x >= 1 ms) weighted by delay {lower} }}\n\
         probabilistic Upper using inf on M over (c: M::Call) under Shares {activation} {{ \
         long_run_fraction holds(c.inflight and c.x >= 1 ms) weighted by delay {upper} }}\n",
        DENSE,
    );
    world(
        &serde_json::to_vec(&package).unwrap(),
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        &body,
    )
}

/// The residual of `always[0, b] eventually[c, c] p` after position 0 has
/// been read: the outer `always` (occurrence 0) and the inner `eventually`
/// it started (occurrence 1), both at elapsed 0, in FR-196's normal form.
pub(crate) fn residual_at_origin() -> Json {
    json!([
        "and",
        ["always", "0", "0", "0"],
        ["eventually", "1", "0", "0"]
    ])
}

/// Whether `key` is the initial product key of such a claim over one clock:
/// [`residual_at_origin`] with that clock at 0.
pub(crate) fn is_window_origin(key: &[u8]) -> bool {
    let key: Json = serde_json::from_slice(key).expect("a canonical key");
    // The region state is `["region", discrete, unit, scale, clocks, ...]`,
    // each clock `[identity, integer, cap, fraction class]`.
    let clock = &key[4][1][4][0];
    key[5] == json!(["window", residual_at_origin()]) && clock[1] == "0" && clock[3] == "0"
}

/// What this file holds next to the shared world.
pub(crate) struct TimedExtra {
    keys: Vec<String>,
    /// The package identity the world's model and population are in.
    identity: String,
    /// The bytes of the world's unit.
    pub(crate) unit: Vec<u8>,
}

/// A checked package with its snapshot of `c` (`phase` 0, every Boolean
/// false).
pub(crate) type World = crate::shared_world::World<TimedExtra>;

/// `document` checked with `body` as its unit, under the model and the
/// complete temporal (`t`) profiles and the header lines `profiles`.
pub(crate) fn world(document: &[u8], profiles: &str, body: &str) -> World {
    world_over(document, profiles, body, &["c"])
}

/// The refusals the check returns for `document` with `body` as its unit
/// under `profiles` (the model profiles [`world`] selects).
pub(crate) fn refusals(
    document: &[u8],
    profiles: &str,
    body: &str,
) -> Vec<fsl_semantics::check::SemanticCheckRefusal> {
    try_refusals(document, profiles, body).expect_err("the unit is refused")
}

/// [`refusals`] as a result: `Ok` where the unit checks.
pub(crate) fn try_refusals(
    document: &[u8],
    profiles: &str,
    body: &str,
) -> Result<(), Vec<fsl_semantics::check::SemanticCheckRefusal>> {
    let ctx = fixture_context();
    let packages = package_input_or_panic(fsl_model_intake::package_input(
        [document],
        ctx.bounds(),
        ctx.builder(),
    ));
    let unit = unit_text(PACKAGE, profiles, body);
    let declarations = unit_declarations(&packages, &unit, true, "fr-239", "package");
    match Prepared::check(declarations, CheckMode::Linked, &ctx) {
        Ok(_prepared) => Ok(()),
        Err(fsl_semantics::check::ContextSourcePreparedCheckRefusal::Check(mut refusals)) => {
            if let Some(index) = refusals.iter().position(|refusal| {
                matches!(
                    refusal.cause.as_ref(),
                    fsl_semantics::check::CheckCause::Stopped(_)
                )
            }) {
                let refusal = refusals.swap_remove(index);
                let fsl_semantics::check::CheckCause::Stopped(stop) = *refusal.cause else {
                    unreachable!("the selected refusal carries a Stop")
                };
                std::panic::panic_any(stop);
            }
            Err(refusals)
        }
        Err(fsl_semantics::check::ContextSourcePreparedCheckRefusal::Source(
            fsl_semantics::check::SourceUseRefusal::Budget(fsl_package::EmitRefusal::Stopped(stop)),
        )) => std::panic::panic_any(*stop),
        Err(fsl_semantics::check::ContextSourcePreparedCheckRefusal::Source(refusal)) => {
            panic!("the fixture source capture is admitted: {refusal:?}")
        }
        Err(fsl_semantics::check::ContextSourcePreparedCheckRefusal::Stopped(stop)) => {
            std::panic::panic_any(stop)
        }
    }
}

/// [`world`] checked under a distinct source identity, for equal names in
/// separate checked packages.
pub(crate) fn world_with_source_identity(
    document: &[u8],
    profiles: &str,
    body: &str,
    source_identity: &str,
) -> World {
    world_built_in_with_protocol_selection_and_source(
        PACKAGE,
        &[document],
        profiles,
        body,
        &["c"],
        &[],
        &json!({}),
        true,
        CheckMode::Linked,
        source_identity,
        source_identity,
    )
}

/// [`world`] checked under `mode`, for runtime undefinedness fixtures.
pub(crate) fn world_with_mode(
    document: &[u8],
    profiles: &str,
    body: &str,
    mode: CheckMode,
) -> World {
    world_built_in_with_protocol_selection(
        PACKAGE,
        &[document],
        profiles,
        body,
        &["c"],
        &[],
        &json!({}),
        true,
        mode,
    )
}

/// [`world`] whose `c` also holds the fields `extra`.
pub(crate) fn world_holding(document: &[u8], profiles: &str, body: &str, extra: &Json) -> World {
    world_built(document, profiles, body, &["c"], &[], extra)
}

/// [`world`] over the universe `keys`, each object in the snapshot with
/// `phase` 0 and every Boolean false.
pub(crate) fn world_over(document: &[u8], profiles: &str, body: &str, keys: &[&str]) -> World {
    world_armed(document, profiles, body, keys, &[])
}

/// [`world_over`] whose objects `armed` start with `inflight` true.
pub(crate) fn world_armed(
    document: &[u8],
    profiles: &str,
    body: &str,
    keys: &[&str],
    armed: &[&str],
) -> World {
    world_built(document, profiles, body, keys, armed, &json!({}))
}

/// [`world_armed`] checked under `mode`, for runtime undefinedness over a
/// universe whose objects start differently.
pub(crate) fn world_armed_with_mode(
    document: &[u8],
    profiles: &str,
    body: &str,
    keys: &[&str],
    armed: &[&str],
    mode: CheckMode,
) -> World {
    world_built_in_with_protocol_selection(
        PACKAGE,
        &[document],
        profiles,
        body,
        keys,
        armed,
        &json!({}),
        true,
        mode,
    )
}

/// [`world_armed`] whose objects also hold the fields `extra`.
pub(crate) fn world_built(
    document: &[u8],
    profiles: &str,
    body: &str,
    keys: &[&str],
    armed: &[&str],
    extra: &Json,
) -> World {
    world_built_in(PACKAGE, document, profiles, body, keys, armed, extra)
}

/// The source text of a world's unit: the fixed header, `profiles`, the model
/// declaration over `package`, then `body`.
pub(crate) fn unit_text(package: &str, profiles: &str, body: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n{profiles}\
         model M = \"{package}\";\n{body}"
    )
}

/// [`world_built`] over `document` written for the package `package`
/// (`renamed_package`), for a second package of one run.
#[allow(clippy::too_many_arguments)] // one fixture's package, text and universe
pub(crate) fn world_built_in(
    package: &str,
    document: &[u8],
    profiles: &str,
    body: &str,
    keys: &[&str],
    armed: &[&str],
    extra: &Json,
) -> World {
    world_built_in_with_protocol_selection(
        package,
        &[document],
        profiles,
        body,
        keys,
        armed,
        extra,
        true,
        CheckMode::Linked,
    )
}

/// [`world_built_in`] with additional admitted domain packages available to
/// the unit's model selections.
pub(crate) fn world_built_with_packages(
    document: &[u8],
    additional_documents: &[&[u8]],
    profiles: &str,
    body: &str,
) -> World {
    let mut documents = Vec::with_capacity(additional_documents.len() + 1);
    documents.push(document);
    documents.extend_from_slice(additional_documents);
    world_built_in_with_protocol_selection(
        PACKAGE,
        &documents,
        profiles,
        body,
        &["c"],
        &[],
        &json!({}),
        true,
        CheckMode::Linked,
    )
}

/// [`world_built_in`] with a declared protocol alias that is absent from the
/// selected profiles, for route tests of FR-368's no-profile anchor.
#[allow(clippy::too_many_arguments)]
pub(crate) fn world_built_in_without_protocol_profile(
    package: &str,
    document: &[u8],
    profiles: &str,
    body: &str,
    keys: &[&str],
    armed: &[&str],
    extra: &Json,
) -> World {
    world_built_in_with_protocol_selection(
        package,
        &[document],
        profiles,
        body,
        keys,
        armed,
        extra,
        false,
        CheckMode::Linked,
    )
}

#[allow(clippy::too_many_arguments)]
fn world_built_in_with_protocol_selection(
    package: &str,
    documents: &[&[u8]],
    profiles: &str,
    body: &str,
    keys: &[&str],
    armed: &[&str],
    extra: &Json,
    select_protocol_profile: bool,
    mode: CheckMode,
) -> World {
    world_built_in_with_protocol_selection_and_source(
        package,
        documents,
        profiles,
        body,
        keys,
        armed,
        extra,
        select_protocol_profile,
        mode,
        "fr-239",
        "package",
    )
}

/// Assemble the same unit for the refusal and prepared-source paths.
fn unit_declarations(
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    unit: &str,
    select_protocol_profile: bool,
    source_identity: &str,
    checked_package: &str,
) -> fsl_semantics::check::PackageDeclarations {
    let mut declarations = shared_world::declarations(
        unit,
        &UnitSource {
            authority: "test",
            identity: source_identity,
            path: "fr-239.native",
        },
        checked_package,
        packages,
        OperationClauses::Parsed,
        Vec::new(),
    )
    .expect("the unit assembles");
    if !select_protocol_profile {
        declarations.profile_selections.retain(|selection| {
            selection.selection.identity != "filament.protocol.finite-global/v1"
        });
        declarations.protocol_profile = None;
    }
    declarations
}

#[allow(clippy::too_many_arguments)] // one fixture's package, text and universe
fn world_built_in_with_protocol_selection_and_source(
    package: &str,
    documents: &[&[u8]],
    profiles: &str,
    body: &str,
    keys: &[&str],
    armed: &[&str],
    extra: &Json,
    select_protocol_profile: bool,
    mode: CheckMode,
    source_identity: &str,
    checked_package: &str,
) -> World {
    let ctx = fixture_context();
    let packages = package_input_or_panic(fsl_model_intake::package_input(
        documents.iter().copied(),
        ctx.bounds(),
        ctx.builder(),
    ));
    let unit = unit_text(package, profiles, body);
    let declarations = unit_declarations(
        &packages,
        &unit,
        select_protocol_profile,
        source_identity,
        checked_package,
    );
    let prepared = Prepared::check(declarations, mode, &ctx)
        .unwrap_or_else(|failure| match failure {
            fsl_semantics::check::ContextSourcePreparedCheckRefusal::Check(mut refusals) => {
                if let Some(index) = refusals.iter().position(|refusal| {
                    matches!(
                        refusal.cause.as_ref(),
                        fsl_semantics::check::CheckCause::Stopped(_)
                    )
                }) {
                    let refusal = refusals.swap_remove(index);
                    let fsl_semantics::check::CheckCause::Stopped(stop) = *refusal.cause else {
                        unreachable!("the selected refusal carries a Stop")
                    };
                    std::panic::panic_any(stop);
                }
                panic!("the unit checks: {refusals:?}")
            }
            fsl_semantics::check::ContextSourcePreparedCheckRefusal::Source(
                fsl_semantics::check::SourceUseRefusal::Budget(
                    fsl_package::EmitRefusal::Stopped(stop),
                ),
            ) => {
                std::panic::panic_any(*stop)
            }
            fsl_semantics::check::ContextSourcePreparedCheckRefusal::Source(refusal) => {
                panic!("the explicit fixture capture allowance admits source: {refusal:?}")
            }
            fsl_semantics::check::ContextSourcePreparedCheckRefusal::Stopped(stop) => {
                std::panic::panic_any(stop)
            }
        });
    let mut fields = json!({"phase": {"integer": "0"}, "inflight": {"boolean": false},
        "late": {"boolean": false}, "retried": {"boolean": false}});
    for (name, value) in extra.as_object().expect("extra fields") {
        fields[name] = value.clone();
    }
    let model_document: Json = serde_json::from_slice(documents[0]).expect("domain JSON");
    let object_type = model_document["types"]
        .as_array()
        .expect("domain types")
        .iter()
        .find(|ty| ty["kind"]["name"] == "object_type")
        .and_then(|ty| ty["identity"].as_str())
        .expect("domain object type identity");
    let population = json!({"population": format!("ix://{package}/calls"), "complete": true,
        "objects": keys.iter().map(|key| {
            let mut fields = fields.clone();
            fields["inflight"] = json!({"boolean": armed.contains(key)});
            json!({"key": key, "type": object_type, "fields": fields})
        }).collect::<Vec<_>>()});
    let mut documents = ModelDocuments {
        document: documents[0].to_vec(),
        packages,
        snapshots: BTreeMap::new(),
    };
    let initial = vec![documents.write("s0", package, vec![population])];
    World {
        package: std::sync::Arc::new(link_or_stop(prepared.link())),
        documents,
        initial,
        extra: TimedExtra {
            keys: keys.iter().map(|key| (*key).to_owned()).collect(),
            identity: package.to_owned(),
            unit: unit.into_bytes(),
        },
    }
}

pub(crate) const VALUE_LIMITS: ValueLimits = ValueLimits {
    integer_bits: 1 << 20,
    decimal_digits: 1 << 20,
    scale_expansion: 1 << 20,
    text_input_bytes: 1 << 20,
    text_scalars: 1 << 20,
    normalized_scalars: 1 << 20,
    unit_edges: 1 << 20,
    value_occurrences: 1 << 20,
};

impl World {
    /// Replace the one initial snapshot with distinct timed model initials.
    /// Each tuple is `(phase, inflight, late, retried)` for every object.
    pub(crate) fn with_initial_states(mut self, states: &[(i64, bool, bool, bool)]) -> Self {
        let mut base: Json = serde_json::from_slice(
            self.documents
                .snapshots
                .values()
                .next()
                .expect("the world has an initial snapshot"),
        )
        .expect("the initial snapshot is JSON");
        self.documents.snapshots.clear();
        self.initial.clear();
        for (index, &(phase, inflight, late, retried)) in states.iter().enumerate() {
            base["identity"]["identity"] = json!(format!("s{index}"));
            for object in base["populations"][0]["objects"]
                .as_array_mut()
                .expect("snapshot objects")
            {
                object["fields"]["phase"] = json!({"integer": phase.to_string()});
                object["fields"]["inflight"] = json!({"boolean": inflight});
                object["fields"]["late"] = json!({"boolean": late});
                object["fields"]["retried"] = json!({"boolean": retried});
            }
            let bytes = base.to_string().into_bytes();
            let reference = fsl_semantics::model::observation::document_reference(&bytes)
                .expect("each snapshot names itself");
            self.documents.snapshots.insert(reference.clone(), bytes);
            self.initial.push(reference);
        }
        self
    }

    /// The reference of the object `key` of the world's `Call` type.
    pub(crate) fn reference(&self, key: &str) -> filament_exact::ObjectReference {
        let ctx = fixture_context();
        let declared = fsl_semantics::model::observation::declared_type_universe_for(
            self.package.checked().model_selections(),
            &self.documents.packages,
            ModelNormalizationLimits::default(),
            &DeclarationKey {
                package: self.extra.identity.clone(),
                node: format!("ix://{}/Call", self.extra.identity),
            },
            ctx.bounds(),
            ctx.builder(),
        );
        let (effective, universe) = match declared {
            Ok(Some(declared)) => declared,
            Ok(None) => panic!("Call is declared"),
            Err(fsl_semantics::model::observation::AdmissionFailure::Stopped(stop)) => {
                std::panic::panic_any(stop)
            }
            Err(failure) => panic!("the timed fixture universe derives: {failure}"),
        };
        filament_exact::ObjectReference::construct(
            universe,
            effective,
            filament_exact::ObjectId::construct(key.to_owned(), ctx.bounds(), ctx.builder())
                .unwrap_or_else(|stop| std::panic::panic_any(stop)),
            ctx.bounds(),
            ctx.builder(),
        )
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
    }

    /// The model system over the world's universe.
    pub(crate) fn system(&self) -> ModelSystem<'_> {
        match ModelSystem::new(self.request(), &mut fixture_context()) {
            Ok(system) => system,
            Err(fsl_semantics::model::observation::AdmissionFailure::Stopped(stop)) => {
                std::panic::panic_any(stop)
            }
            Err(failure) => panic!("timed fixture model admission succeeds: {failure}"),
        }
    }

    /// FR-120's request of [`Self::system`].
    pub(crate) fn request(&self) -> ModelSimulationRequest<'_> {
        ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(&self.package),
            packages: &self.documents.packages,
            snapshots: &self.documents.snapshots,
            initial: self.initial.clone(),
            universes: vec![PopulationUniverse {
                population: DeclarationKey {
                    package: self.extra.identity.clone(),
                    node: format!("ix://{}/calls", self.extra.identity),
                },
                keys: self.extra.keys.clone(),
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
}

/// `document` (a package of this fixture) as the package `package`: every
/// identity under `test/timed` moved under `package`, for a second model of
/// one unit.
pub(crate) fn renamed_package(document: &[u8], package: &str) -> Vec<u8> {
    String::from_utf8(document.to_vec())
        .expect("the fixture writes UTF-8")
        .replace(PACKAGE, package)
        .into_bytes()
}

/// A unit over two packages of this fixture and its snapshots: the model
/// `A` (`abstract_package`) and the model `M` (`test/timed`), each with the
/// one object `c` (`phase` 0, every Boolean false).
pub(crate) struct Refining {
    pub(crate) package: CheckedPackage,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    /// `M`'s initial states, in index order.
    concrete_initials: Vec<DocumentRef>,
    /// `A`'s initial state.
    pub(crate) abstract_initial: DocumentRef,
    /// `A`'s candidate initial states, including hidden-field valuations.
    pub(crate) abstract_initials: Vec<DocumentRef>,
}

/// The unit over the abstract model `A`, the package `abstract_document`
/// names, and the concrete model `M`, `concrete_document`, with `body`
/// under the model, temporal and infinite-trace (`inf`) profiles; its
/// refusals when S3 refuses it, each with the text at its region.
pub(crate) fn refining(
    abstract_document: &[u8],
    concrete_document: &[u8],
    body: &str,
) -> Result<Refining, Vec<(String, String, String)>> {
    refining_from(abstract_document, concrete_document, body, false)
}

/// [`refining`] whose abstract object `c` starts with `inflight` equal to
/// `abstract_inflight`.
pub(crate) fn refining_from(
    abstract_document: &[u8],
    concrete_document: &[u8],
    body: &str,
    abstract_inflight: bool,
) -> Result<Refining, Vec<(String, String, String)>> {
    refining_from_units(
        abstract_document,
        concrete_document,
        body,
        abstract_inflight,
        false,
    )
}

/// [`refining_from`] with a second native unit in the same checked package,
/// for source-map identity tests.
pub(crate) fn refining_with_secondary_source(
    abstract_document: &[u8],
    concrete_document: &[u8],
    body: &str,
) -> Result<Refining, Vec<(String, String, String)>> {
    refining_from_units(abstract_document, concrete_document, body, false, true)
}

fn refining_from_units(
    abstract_document: &[u8],
    concrete_document: &[u8],
    body: &str,
    abstract_inflight: bool,
    secondary_source: bool,
) -> Result<Refining, Vec<(String, String, String)>> {
    let packages = {
        let ctx = fixture_context();
        package_input_or_panic(fsl_model_intake::package_input(
            [abstract_document, concrete_document],
            ctx.bounds(),
            ctx.builder(),
        ))
    };
    let abstract_package = serde_json::from_slice::<Json>(abstract_document).expect("JSON")
        ["package"]["identity"]
        .as_str()
        .expect("an identity")
        .to_owned();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         model A = \"{abstract_package}\";\n\
         model M = \"{PACKAGE}\";\n{body}",
    );
    let declarations = if secondary_source {
        let secondary = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             profile t = \"filament.temporal.complete/v1\";\n\
             profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             model A = \"{abstract_package}\";\n\
             model M = \"{PACKAGE}\";\n\
             pre Secondary using v on A::Call::send {{ true }}\n"
        );
        let context = fsl_cst::ParserContext::new();
        let units = [
            (
                unit.as_str(),
                UnitSource {
                    authority: "test",
                    identity: "fr-430",
                    path: "fr-430.native",
                },
            ),
            (
                secondary.as_str(),
                UnitSource {
                    authority: "test",
                    identity: "fr-430-secondary",
                    path: "fr-430-secondary.native",
                },
            ),
        ]
        .into_iter()
        .map(|(text, source)| {
            shared_world::parse_unit(&context, text, &source).expect("each source unit parses")
        })
        .collect::<Vec<_>>();
        let selections = units
            .iter()
            .map(|(_, unit)| unit.selections().models.as_slice())
            .collect::<Vec<_>>();
        let models = {
            let ctx = fixture_context();
            let admitted = fsl_semantics::model::intake::admit_units(
                &selections,
                &packages,
                ModelNormalizationLimits::default(),
                ctx.bounds(),
                ctx.builder(),
            );
            let admitted = match admitted {
                Ok(models) => models,
                Err(fsl_semantics::model::intake::UnitIntakeRefusal {
                    cause: fsl_semantics::model::intake::UnitIntakeCause::Stopped(stop),
                    ..
                }) => std::panic::panic_any(stop),
                Err(refusal) => panic!("both units select admitted models: {refusal:?}"),
            };
            admitted
                .with_parsed_operation_clauses(|text| {
                    fsl_forms::parse_clause_form(
                        &context,
                        text,
                        fsl_cst::SyntaxLimits::default(),
                        &filament_exact::Cancel::new(),
                    )
                })
                .expect("the model operations parse")
        };
        drop(selections);
        let unit_inputs = units
            .into_iter()
            .map(|(parsed, unit)| (parsed.source().reference().clone(), unit))
            .collect();
        let declarations = {
            let ctx = fixture_context();
            let assembled = fsl_semantics::check::PackageDeclarations::assemble_units(
                "package".to_owned(),
                unit_inputs,
                models,
                Vec::new(),
                fsl_semantics::check::AssemblyLimits::default(),
                ctx.bounds(),
                ctx.builder(),
            );
            match assembled {
                Ok(declarations) => declarations,
                Err(refusal) => {
                    if let Some(stop) = refusal.errors().iter().find_map(|error| {
                        match &error.cause {
                            fsl_semantics::check::AssemblyCause::Stopped(stop) => {
                                Some(stop.clone())
                            }
                            _ => None,
                        }
                    }) {
                        std::panic::panic_any(stop);
                    }
                    panic!("the timed fixture source units assemble: {refusal:?}");
                }
            }
        };
        declarations
    } else {
        shared_world::declarations(
            &unit,
            &UnitSource {
                authority: "test",
                identity: "fr-430",
                path: "fr-430.native",
            },
            "package",
            &packages,
            OperationClauses::Parsed,
            Vec::new(),
        )
        .expect("the unit assembles")
    }
    .with_unwritten_timed_members()
    .with_unwritten_refinements();
    let regions = declarations.regions();
    let ctx = fixture_context();
    let prepared = Prepared::check(declarations, CheckMode::Linked, &ctx)
        .map_err(|failure| match failure {
            fsl_semantics::check::ContextSourcePreparedCheckRefusal::Check(mut refusals) => {
                if let Some(index) = refusals.iter().position(|refusal| {
                    matches!(
                        refusal.cause.as_ref(),
                        fsl_semantics::check::CheckCause::Stopped(_)
                    )
                }) {
                    let refusal = refusals.swap_remove(index);
                    let fsl_semantics::check::CheckCause::Stopped(stop) = *refusal.cause else {
                        unreachable!("the selected refusal carries a Stop")
                    };
                    std::panic::panic_any(stop);
                }
                refusals
            }
            fsl_semantics::check::ContextSourcePreparedCheckRefusal::Source(
                fsl_semantics::check::SourceUseRefusal::Budget(fsl_package::EmitRefusal::Stopped(
                    stop,
                )),
            ) => std::panic::panic_any(*stop),
            fsl_semantics::check::ContextSourcePreparedCheckRefusal::Source(refusal) => {
                panic!("the explicit fixture capture allowance admits source: {refusal:?}")
            }
            fsl_semantics::check::ContextSourcePreparedCheckRefusal::Stopped(stop) => {
                std::panic::panic_any(stop)
            }
        })
        .map_err(|refusals| {
            refusals
                .into_iter()
                .map(|refusal| {
                    let at = regions
                        .refusal_region(&refusal)
                        .map_or_else(String::new, |region| {
                            let start = usize::try_from(region.start()).expect("a start");
                            let end = usize::try_from(region.end()).expect("an end");
                            unit[start..end].to_owned()
                        });
                    (
                        refusal.cause.code().as_str().to_owned(),
                        refusal.cause.cause().unwrap_or_default().to_owned(),
                        at,
                    )
                })
                .collect::<Vec<_>>()
        })?;
    let mut snapshots = BTreeMap::new();
    let abstract_has_hidden = serde_json::from_slice::<Json>(abstract_document)
        .ok()
        .and_then(|document| document["types"].as_array().cloned())
        .is_some_and(|types| {
            types.iter().any(|ty| {
                ty["fields"]
                    .as_array()
                    .is_some_and(|fields| fields.iter().any(|field| field["name"] == "h"))
            })
        });
    let abstract_initial = snapshot(
        &mut snapshots,
        (&abstract_package, abstract_document),
        "a0",
        [abstract_inflight, false, false],
        abstract_has_hidden.then_some(false),
    );
    let concrete_initial = snapshot(
        &mut snapshots,
        (PACKAGE, concrete_document),
        "m0",
        [false; 3],
        None,
    );
    Ok(Refining {
        package: link_or_stop(prepared.link()),
        packages,
        snapshots,
        concrete_initials: vec![concrete_initial],
        abstract_initials: vec![abstract_initial.clone()],
        abstract_initial,
    })
}

/// The snapshot `name` of the model `package` (its `document`) whose one
/// object `c` has `phase` 0 and `inflight`, `late` and `retried` as
/// `flags` gives them, stored in `snapshots`.
fn snapshot(
    snapshots: &mut fsl_semantics::model::observation::DocumentProvision,
    (package, _document): (&str, &[u8]),
    name: &str,
    [inflight, late, retried]: [bool; 3],
    hidden: Option<bool>,
) -> DocumentRef {
    let identity = |suffix: &str| format!("ix://{package}/{suffix}");
    let mut fields = json!({
        "phase": {"integer": "0"}, "inflight": {"boolean": inflight},
        "late": {"boolean": late}, "retried": {"boolean": retried}
    });
    if let Some(hidden) = hidden {
        fields["h"] = json!({"boolean": hidden});
    }
    write_snapshot(
        snapshots,
        name,
        package,
        vec![json!({"population": identity("calls"), "complete": true,
            "objects": [{"key": "c", "type": identity("Call"),
                "fields": fields}]})],
    )
}

impl Refining {
    /// This world with abstract initial candidates for each hidden `h`
    /// valuation, preserving the package and other initial flags.
    pub(crate) fn with_abstract_hidden_initials(
        mut self,
        abstract_document: &[u8],
        values: &[bool],
    ) -> Self {
        let abstract_package = serde_json::from_slice::<Json>(abstract_document).expect("JSON")
            ["package"]["identity"]
            .as_str()
            .expect("an identity")
            .to_owned();
        self.abstract_initials = values
            .iter()
            .enumerate()
            .map(|(index, &hidden)| {
                snapshot(
                    &mut self.snapshots,
                    (&abstract_package, abstract_document),
                    &format!("a{index}"),
                    [false; 3],
                    Some(hidden),
                )
            })
            .collect();
        if let Some(initial) = self.abstract_initials.first() {
            self.abstract_initial = initial.clone();
        }
        self
    }

    /// This world with one abstract initial candidate per entry of
    /// `candidates`: the `inflight`, `late` and `retried` flags and the
    /// hidden `h` of each.
    pub(crate) fn with_abstract_candidates(
        mut self,
        abstract_document: &[u8],
        candidates: &[([bool; 3], Option<bool>)],
    ) -> Self {
        let abstract_package = serde_json::from_slice::<Json>(abstract_document).expect("JSON")
            ["package"]["identity"]
            .as_str()
            .expect("an identity")
            .to_owned();
        self.abstract_initials = candidates
            .iter()
            .enumerate()
            .map(|(index, &(flags, hidden))| {
                snapshot(
                    &mut self.snapshots,
                    (&abstract_package, abstract_document),
                    &format!("c{index}"),
                    flags,
                    hidden,
                )
            })
            .collect();
        if let Some(initial) = self.abstract_initials.first() {
            self.abstract_initial = initial.clone();
        }
        self
    }

    /// This world with `M`'s initial states replaced by one per entry of
    /// `states`, in order: `c`'s `inflight`, `late` and `retried`.
    /// `concrete_document` is `M`'s package.
    pub(crate) fn with_concrete_initials(
        mut self,
        concrete_document: &[u8],
        states: &[[bool; 3]],
    ) -> Self {
        self.concrete_initials = states
            .iter()
            .enumerate()
            .map(|(index, &state)| {
                snapshot(
                    &mut self.snapshots,
                    (PACKAGE, concrete_document),
                    &format!("m{index}"),
                    state,
                    None,
                )
            })
            .collect();
        self
    }

    /// FR-120's request of the concrete model `M` over the universe `{c}`.
    pub(crate) fn concrete_request(&self) -> ModelSimulationRequest<'_> {
        ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(&self.package),
            packages: &self.packages,
            snapshots: &self.snapshots,
            initial: self.concrete_initials.clone(),
            universes: vec![PopulationUniverse {
                population: DeclarationKey {
                    package: PACKAGE.to_owned(),
                    node: ident("calls"),
                },
                keys: vec!["c".to_owned()],
            }],
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: ModelNormalizationLimits::default(),
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 1_000_000,
                },
                emit: EmitLimits::fixture().with_read(V2ReadLimits::fixture()),
            },
        }
    }
}

/// A dense world whose `c` holds one `Timer` in each of `collections`, each
/// a sequence with no declared maximum, so every guard quantifier over one
/// is a quantifier family (FR-230 "Family parts"), and the clock fields
/// `clocks` of its own.
pub(crate) fn family_world(
    collections: &[&str],
    clocks: &[&str],
    operations: &[(&str, &[&str])],
    profiles: &str,
    body: &str,
) -> World {
    let mut document: Json = serde_json::from_slice(&timers_document(1, operations)).expect("JSON");
    let fields = document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields");
    fields.retain(|field| field["name"] != "ts");
    let mut holding = serde_json::Map::new();
    for name in collections {
        let mut field = wire_field(name, &ident("Timer"));
        field["multiplicity"] = json!({"lower": 0, "ordered": true, "unique": false});
        fields.push(field);
        let timer = json!({"record": {
            "type": ident("Timer"), "fields": {"n": {"integer": "0"}}}});
        holding.insert((*name).to_owned(), json!({"sequence": [timer]}));
    }
    fields.extend(
        clocks
            .iter()
            .map(|name| wire_field(name, "ix://filament/native/Clock")),
    );
    world_holding(
        document.to_string().as_bytes(),
        profiles,
        &format!("{DENSE}{body}"),
        &Json::Object(holding),
    )
}
/// One stochastic root, with an active idle branch and a waiting global lock.
/// Ending the latter before activation excludes that attempt, not its lawful
/// continuing activation. This is the Every conditional optimum, not a chain.
pub(crate) fn general_waiting_lock_world(lower: &str, upper: &str) -> World {
    waiting_lock_world(false, 0, true, None, 0, lower, upper)
}

/// TC374 DG19, including its original initial-position and physical-lock controls.
pub(crate) fn general_workload_waiting_lock_world(
    initial_phase: u8,
    waiting_bound: bool,
    lower: &str,
    upper: &str,
) -> World {
    waiting_lock_world(true, initial_phase, waiting_bound, None, 0, lower, upper)
}

/// The same Given source under Every, keeping physical end independent of zero-time payoff.
pub(crate) fn general_given_waiting_lock_world(
    waiting_bound: bool,
    lower: &str,
    upper: &str,
) -> World {
    waiting_lock_world(
        true,
        0,
        waiting_bound,
        Some("every scheduler"),
        0,
        lower,
        upper,
    )
}

/// The same waiting source with an explicit branch delay for selected-law refusals.
pub(crate) fn general_workload_waiting_lock_with_branch_delay_world(
    branch_delay: u64,
    lower: &str,
    upper: &str,
) -> World {
    waiting_lock_world(true, 0, true, None, branch_delay, lower, upper)
}

fn waiting_lock_world(
    workload: bool,
    initial_phase: u8,
    waiting_bound: bool,
    scheduler_override: Option<&str>,
    branch_delay: u64,
    lower: &str,
    upper: &str,
) -> World {
    let mut package: Json = serde_json::from_slice(&document(
        &["x"],
        &[
            ("branch", &["phase", "inflight", "x"]),
            ("activate", &["phase"]),
        ],
    ))
    .expect("native package");
    package["types"][1]["operations"][0]["params"] = json!([boolean_parameter("branch", "hit")]);
    let (scheduler, branch_guard, branch_post, activate_guard, invariants, delays) = if workload {
        (
            "W",
            "self.phase = 0",
            "(if hit then self.phase = 1 else self.phase = 2) and self.inflight = hit",
            "self.phase = 2",
            format!(
                "time invariant LockedTime when {{ {} }} {{ self.x <= 0 ms }}",
                if waiting_bound {
                    "self.phase >= 2"
                } else {
                    "self.phase = 3"
                }
            ),
            format!(
                "delay M::Call::branch ~ discrete {{ {branch_delay} ms: 1 }};\n\
             delay M::Call::activate ~ discrete {{ 0 ms: 1 }};\n\
             workload W on M {{ weight Call::branch = 1; weight Call::activate = 1; }}"
            ),
        )
    } else {
        (
            "every scheduler",
            "self.phase = 0 and self.x = 1 ms",
            "(if hit then self.phase = 1 else self.phase = 2) and self.inflight = hit and self.x = 0 ms",
            "self.phase = 2 and self.x < 1 ms",
            "time invariant BranchTime when { self.phase = 0 } { self.x <= 1 ms }\n\
             time invariant LockedTime when { self.phase >= 2 } { self.x <= 1 ms }".to_owned(),
            String::new(),
        )
    };
    let scheduler = scheduler_override.unwrap_or(scheduler);
    let body = format!(
        "{DENSE}\n\
         pre BranchReady using v on M::Call::branch {{ {branch_guard} }}\n\
         post Branched using v on M::Call::branch {{ {branch_post} }}\n\
         pre ActivateReady using v on M::Call::activate {{ {activate_guard} }}\n\
         post Activated using v on M::Call::activate {{ self.phase = 3 }}\n\
         random M::Call::branch(hit) ~ {{ true: 1, false: 1 }};\n\
         {invariants}\n{delays}\n\
         probabilistic Lower using inf on M over (c: M::Call) under {scheduler} \
         on each (q: M::Call) when (q.phase = 1 or q.phase = 3) {{ \
         long_run_fraction holds(q.inflight) weighted by delay {lower} }}\n\
         probabilistic Upper using inf on M over (c: M::Call) under {scheduler} \
         on each (q: M::Call) when (q.phase = 1 or q.phase = 3) {{ \
         long_run_fraction holds(q.inflight) weighted by delay {upper} }}\n",
    );
    world_holding(
        &serde_json::to_vec(&package).unwrap(),
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        &body,
        &json!({"phase":{"integer":initial_phase.to_string()}}),
    )
}

/// The existing Boolean parameter schema shared by timed stochastic fixtures.
pub(crate) fn boolean_parameter(operation: &str, name: &str) -> Json {
    let identity = ident(&format!("Call/{operation}/{name}"));
    json!({
        "identity": identity, "name": name,
        "typeRef": "ix://filament/native/Boolean", "presence": "required",
        "nullable": false, "defaultKind": "none",
        "multiplicity": {"lower":1,"upper":1,"ordered":false,"unique":true},
        "origin": {"source": {"sourceIdentity":ident("spec"),
            "path":"spec.fspec","startLine":1,"startColumn":1}}
    })
}

pub(crate) fn mixed_elapsed_race_world(profiles: &str, claims: &str, b_from: u32) -> World {
    world(
        &document(
            &["x"],
            &[
                ("start", &["phase", "inflight", "x"]),
                ("a", &["phase", "late"]),
                ("b", &["phase", "late"]),
            ],
        ),
        profiles,
        &format!("{}{}{}", DENSE, "pre Start using v on M::Call::start { self.phase = 0 }\n\
         post Started using v on M::Call::start { self.phase = 1 and self.inflight = true and self.x = 0 ms }\n\
         delay M::Call::start ~ discrete { 0 ms: 1 };\n\
         pre A using v on M::Call::a { self.phase = 1 }\n\
         post AFinished using v on M::Call::a { self.phase = 2 and self.late = true }\n\
         delay M::Call::a ~ discrete { 1 ms: 1, 3 ms: 1 };\n\
         pre B using v on M::Call::b { self.phase = 1 and self.x >= 1 ms }\n\
         post BFinished using v on M::Call::b { self.phase = 2 and self.late = true }\n\
         time invariant Racing when { self.phase = 1 } { self.x <= 3 ms }\n\
         workload All on M { weight Call::start = 1; weight Call::a = 1; weight Call::b = 1; }\n"
             .replace("self.x >= 1 ms", &format!("self.x >= {b_from} ms")),
        claims),
    )
}

pub(crate) fn mixed_due_draw_world(profiles: &str, reset: bool) -> World {
    mixed_due_draw_world_with(
        profiles,
        reset,
        1,
        "delay M::Call::a ~ discrete { 1 ms: 1 };\n\
         delay M::Call::b ~ discrete { 1 ms: 1 };\n\
         delay M::Call::c ~ discrete { 1 ms: 1 };\n",
    )
}

pub(crate) fn mixed_due_draw_world_with(
    profiles: &str,
    reset: bool,
    legal_until: u64,
    delays: &str,
) -> World {
    let b_modifies: &[&str] = if reset { &["phase", "x"] } else { &["phase"] };
    let mut document: serde_json::Value = serde_json::from_slice(&document(
        &["x"],
        &[("a", &["phase"]), ("b", b_modifies), ("c", &["late"])],
    ))
    .unwrap();
    document["types"][1]["operations"][1]["params"] =
        serde_json::json!([boolean_parameter("b", "hit")]);
    let clock_post = if reset { " and self.x = 0 ms" } else { "" };
    let body = format!("{}\
            pre A using v on M::Call::a {{ self.phase = 0 }}\n\
            post APost using v on M::Call::a {{ self.phase = 1 }}\n\
            pre B using v on M::Call::b {{ true }}\n\
            post BPost using v on M::Call::b {{ (if pre(self.late) then self.phase = 3 else (if pre(self.phase) = 0 or hit then self.phase = 2 else self.phase = 3)){clock_post} }}\n\
            pre C using v on M::Call::c {{ true }}\n\
            post CSame using v on M::Call::c {{ self.late = true }}\n\
            time invariant Good when {{ self.phase = 2 }} {{ self.x <= {legal_until} ms }}\n\
            time invariant Blocked when {{ self.phase = 3 }} {{ self.x <= 0 ms }}\n\
            {delays}\
            random M::Call::b(hit) ~ {{ true: 1, false: 1 }};\n\
            workload W on M {{ weight Call::a = 1; weight Call::b = 1; weight Call::c = 1; }}\n\
            workload Quiet on M {{ weight Call::a = 1; weight Call::b = 0; weight Call::c = 1; }}\n\
            probabilistic Law using inf on M under W on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            DENSE);
    world(&serde_json::to_vec(&document).unwrap(), profiles, &body)
}

pub fn ready_zero_share_world(outside_positive: bool, toggle: bool) -> self::World {
    let mut operations: Vec<(&str, &[&str])> = vec![("a", &["late", "retried"]), ("b", &["phase"])];
    if outside_positive {
        operations.push(("later", &[]));
    }
    if toggle {
        operations.push(("c", &["late"]));
    }
    let mut document: serde_json::Value =
        serde_json::from_slice(&self::document(&["x"], &operations)).unwrap();
    document["types"][1]["operations"][0]["params"] =
        serde_json::json!([self::boolean_parameter("a", "which")]);
    let later = if outside_positive {
        "pre Later using v on M::Call::later { self.phase = 0 }\n\
         post Same using v on M::Call::later { true }\n\
         delay M::Call::later ~ discrete { 2 ms: 1 };\n"
    } else {
        ""
    };
    let later_weight = if outside_positive {
        "weight Call::later = 7;"
    } else {
        ""
    };
    let toggle_body = if toggle {
        "pre C using v on M::Call::c { self.phase = 0 and not self.late and not self.retried }\n\
         post DisableB using v on M::Call::c { self.late = true }\n\
         delay M::Call::c ~ discrete { 1 ms: 1 };\n"
    } else {
        ""
    };
    let toggle_weight = if toggle { "weight Call::c = 1;" } else { "" };
    let a_post = if toggle {
        "self.late = false and self.retried = true"
    } else {
        "self.late = (pre(self.late) or not which) and self.retried = (pre(self.retried) or which)"
    };
    let b_guard = if toggle {
        "self.phase = 0 and not self.late"
    } else {
        "self.phase = 0"
    };
    let b_weight = if toggle { 1 } else { 0 };
    let body = format!("{}\
        pre A using v on M::Call::a {{ self.phase = 0 }}\n\
        post TookA using v on M::Call::a {{ {a_post} }}\n\
        pre B using v on M::Call::b {{ {b_guard} }}\n\
        post TookB using v on M::Call::b {{ self.phase = 1 }}\n\
        delay M::Call::a ~ discrete {{ 1 ms: 1 }};\n\
        delay M::Call::b ~ discrete {{ 1 ms: 1 }};\n\
        {later}{toggle_body}\
        workload Zero on M {{ weight Call::a = 0; weight Call::b = {b_weight}; {later_weight}{toggle_weight} }}\n\
        workload Unit on M {{ weight Call::a = 1; weight Call::b = 1; {later_weight}{toggle_weight} }}\n\
        probabilistic ZeroLaw using inf on M under Zero on origin {{ long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n\
        probabilistic UnitLaw using inf on M under Unit on origin {{ long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
        self::DENSE);
    self::world(
        &serde_json::to_vec(&document).unwrap(),
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        &body,
    )
}
