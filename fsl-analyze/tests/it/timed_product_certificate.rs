// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-920, FR-921, FR-922, FR-923, FR-924 and FR-877 (TC-2489 to TC-2494;
//! FSpec FR-725, FR-751, FR-752, FR-753): EN-5's timed-product certificate
//! over ADR-028 §15.5's `Retx`, and the core checker that rebuilds the
//! digital or region product itself.

use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine as _;
use filament_exact::{Cancel, Rational};
use fsl_analyze::analyze::claim_identity;
use fsl_analyze::analyze::{
    analyze_items, exact_probabilistic_item, exact_probabilistic_item_tampered, AnalysisSettlement,
    AnalyzeRecord, DispositionKind, Engines,
};
use fsl_analyze::exact_probabilistic::{ExactProbLimits, ItemExec, ProductRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::{evidence::EvidenceMode, RequestIndex};
use fsl_replay::{
    CertificateRule, Certification, ExactProbabilityCertificate, ExactProbabilityCertificateCheck,
    IncompleteCause, InconclusiveCause, ModelCheckLimit, ProbabilityCertificateLocus,
    ProbabilityCertificateRule, ProbabilityDocumentError, ProofBasis, TerminalValue,
};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::long_run_support::limits;
use crate::timed_world::{self, World};

mod bounded_monitor_profile;
mod elapsed_region;
mod general_source_oracles;
mod region_idle;
mod region_successor;
mod region_tails;
mod region_walks;
mod reset_long_run;
mod tie_elapsed;
mod window_delay;
mod window_witness;
mod witness_delays;
mod witness_run;
mod witness_ties;
mod workload_mean;

const PROFILES: &str = "profile ev = \"filament.temporal.timed/v1\";\n\
     profile inf = \"filament.temporal.infinite-trace/v1\";\n";

const GUARD: &str = " and self.x >= 1 ms";
const STRICT: &str = " and self.x > 1 ms";
const TWO_DELAYS: &str = "delay M::Call::send ~ discrete { 1 ms: 1, 2 ms: 1 };\n";
const TOGGLE: &str = "pre Toggle using v on M::Call::toggle { true }\n\
     post Toggled using v on M::Call::toggle { self.retried = not self.retried }\n";
const ELAPSED: &str = "elapsed from holds(not c.late) until holds(c.late) within 4 ms";

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

/// Copy an exact engine identity through the fixture bounds and storage owner.
pub(super) fn copy_object_reference(
    reference: &filament_exact::ObjectReference,
) -> filament_exact::ObjectReference {
    use filament_exact::{
        EffectiveId, ObjectId, ObjectReference, OriginalDeclarationKey, UniverseId,
    };

    let bounds = fsl_replay_base::test_support::fixture_bounds();
    let storage = fsl_replay_base::test_support::fixture_storage();
    let universe = UniverseId::construct(reference.universe().root_type().clone(), bounds, storage)
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    let mut object_type = None;
    for part in reference.object_type().owner_chain() {
        bounds
            .poll()
            .unwrap_or_else(|stop| std::panic::panic_any(stop));
        let package = copy_identity_text(part.package(), bounds, storage);
        let node = copy_identity_text(part.node(), bounds, storage);
        let declaration = OriginalDeclarationKey::construct(package, node, bounds, storage)
            .unwrap_or_else(|stop| std::panic::panic_any(stop));
        object_type = Some(
            EffectiveId::construct(object_type.as_ref(), declaration, bounds, storage)
                .unwrap_or_else(|stop| std::panic::panic_any(stop)),
        );
    }
    let object_type = object_type.expect("an effective identity has an owner chain");
    let object = ObjectId::construct(
        copy_identity_text(reference.object().as_str(), bounds, storage),
        bounds,
        storage,
    )
    .unwrap_or_else(|stop| std::panic::panic_any(stop));
    ObjectReference::construct(universe, object_type, object)
}

fn copy_identity_text(
    value: &str,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> String {
    bounds
        .poll()
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    let bytes = u64::try_from(value.len()).expect("fixture identity length fits u64");
    bounds
        .check(filament_exact::LimitKind::TextInputBytes, bytes)
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    let _lease = storage
        .reserve(bytes)
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    let mut copied = String::new();
    copied
        .try_reserve_exact(value.len())
        .expect("fixture identity allocation fits");
    copied.push_str(value);
    copied
}

fn deadline(name: &str, scheduler: &str, bound: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) {scheduler} on origin {{ \
         probability {bound} [ eventually[0 ms, 4 ms] holds(c.late) ] }}\n"
    )
}

fn every_deadlines() -> String {
    format!(
        "{}{}{}",
        deadline("Deadline", "under every scheduler", ">= 0.99"),
        deadline("Max", "under every scheduler", "<= 0.9999"),
        deadline("Strict", "under every scheduler", ">= 0.995"),
    )
}

fn quantile(name: &str, q: &str, comparison: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) under every scheduler on origin \
         {{ quantile {q} of ({ELAPSED}) {comparison} }}\n"
    )
}

/// `Retx` over the operations `operations` (`send` first): `late` is
/// `delivered`, `send(lost)` needs `x` past `guard`, resets `x` when
/// `reset`, loses with `1/10`, and the invariant `x <= 2 ms` holds until
/// delivery.
fn retx_with(
    operations: &[(&str, &[&str])],
    guard: &str,
    reset: bool,
    declarations: &str,
    claims: &str,
) -> World {
    retx_over(&["x"], operations, guard, reset, declarations, claims)
}

/// [`retx_with`] over the clocks `clocks`, `x` first.
fn retx_over(
    clocks: &[&str],
    operations: &[(&str, &[&str])],
    guard: &str,
    reset: bool,
    declarations: &str,
    claims: &str,
) -> World {
    retx_over_named(
        "Call",
        clocks,
        operations,
        guard,
        reset,
        declarations,
        claims,
    )
}

fn retx_over_named(
    object: &str,
    clocks: &[&str],
    operations: &[(&str, &[&str])],
    guard: &str,
    reset: bool,
    declarations: &str,
    claims: &str,
) -> World {
    retx_over_named_bound(
        object,
        clocks,
        operations,
        guard,
        reset,
        declarations,
        claims,
        "2 ms",
    )
}

#[allow(clippy::too_many_arguments)]
fn retx_over_named_bound(
    object: &str,
    clocks: &[&str],
    operations: &[(&str, &[&str])],
    guard: &str,
    reset: bool,
    declarations: &str,
    claims: &str,
    bound: &str,
) -> World {
    let mut document: Value =
        serde_json::from_slice(&timed_world::document(clocks, operations)).expect("JSON");
    if object != "Call" {
        fn replace_identity(value: &mut Value, object: &str) {
            match value {
                Value::String(text) => *text = text.replace("/Call", &format!("/{object}")),
                Value::Array(values) => values
                    .iter_mut()
                    .for_each(|value| replace_identity(value, object)),
                Value::Object(values) => values
                    .values_mut()
                    .for_each(|value| replace_identity(value, object)),
                _ => {}
            }
        }
        replace_identity(&mut document, object);
    }
    document["types"][1]["operations"][0]["params"] = json!([{
        "identity": timed_world::ident(&format!("{object}/send/lost")),
        "name": "lost",
        "typeRef": "ix://filament/native/Boolean",
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"source": {"sourceIdentity": timed_world::ident("spec"),
            "path": "spec.fspec", "startLine": 1, "startColumn": 1}},
    }]);
    let reset = if reset { " and self.x = 0 ms" } else { "" };
    let body = format!(
        "{}\
         pre Send using v on M::{object}::send {{ not self.late{guard} }}\n\
         post Sent using v on M::{object}::send {{ self.late = not lost{reset} }}\n\
         random M::{object}::send(lost) ~ {{ true: 1, false: 9 }};\n\
         time invariant Deadline when {{ not self.late }} {{ self.x <= {bound} }}\n\
         {declarations}{claims}",
        timed_world::DENSE.replace("Call", object),
    );
    timed_world::world(
        &serde_json::to_vec(&document).expect("serializes"),
        PROFILES,
        &body,
    )
}

fn retx(guard: &str, reset: bool, declarations: &str, claims: &str) -> World {
    retx_with(
        &[("send", &["late", "x"])],
        guard,
        reset,
        declarations,
        claims,
    )
}

pub(crate) fn request<'a>(world: &'a World, claim: &str) -> ProductRequest<'a> {
    ProductRequest {
        subject: ModelSubject {
            simulation: world.request(),
            proof_bounds: Vec::new(),
        },
        claim: crate::claims::claim_ref(world.package.checker_record(), claim),
        limits: ExactProbLimits::default(),
    }
}

pub(crate) fn settle(world: &World, claim: &str) -> AnalyzeRecord {
    settle_in_mode(request(world, claim), EvidenceMode::Checked)
}

fn settle_in_mode(analysis_request: ProductRequest<'_>, mode: EvidenceMode) -> AnalyzeRecord {
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = fsl_analyze::analyze::exact_probabilistic_item_with_evidence(
        RequestIndex::new(0),
        analysis_request,
        crate::route::value_limits(),
        mode,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    analyze_items(
        &engines,
        vec![item],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .unwrap_or_else(|error| std::panic::panic_any(error))
    .remove(0)
}

fn settle_tampered(
    world: &World,
    claim: &str,
    tamper: impl Fn(&mut ExactProbabilityCertificate) + 'static,
) -> AnalyzeRecord {
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let item = exact_probabilistic_item_tampered(
        RequestIndex::new(0),
        request(world, claim),
        tamper,
        crate::route::value_limits(),
    );
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    analyze_items(
        &engines,
        vec![item],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .unwrap_or_else(|error| std::panic::panic_any(error))
    .remove(0)
}

/// The exact value of a `proved` record.
pub(crate) fn proved_value(record: &AnalyzeRecord) -> Rational {
    let terminal = record
        .terminal()
        .unwrap_or_else(|| panic!("expected a terminal record, got {record:#?}"));
    match terminal.value() {
        TerminalValue::Proved {
            basis: ProofBasis::ExactValue { value, .. },
            ..
        } => value.value().fixture_copy(),
        other => panic!("expected an exact proof, got {other:?}"),
    }
}

pub(crate) fn is_refuted(record: &AnalyzeRecord) -> bool {
    matches!(
        record.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Refuted)
    )
}

/// The exact initial value in an independently replayed reset-ratio subsystem.
pub(crate) fn refuted_ratio_value(record: &AnalyzeRecord) -> Rational {
    let replayed = record
        .probabilistic_counterexample
        .as_ref()
        .expect("an independently replayed refutation");
    // Subsystem coverage is the whole probability space; its ratio is a
    // separate value row and is not the path-set probability mass.
    assert_eq!(replayed.mass(), Some(&ratio(1, 1)));
    let evidence = replayed.found.evidence();
    let root = crate::route::TestRoot::new();
    let document = fsl_replay::read_reset_long_run_probability_certificate(
        evidence.subsystem.as_ref().expect("subsystem").as_bytes(),
        limits(),
        root.bounds().cancel(),
    )
    .expect("the reproduced typed certificate");
    document
        .certificate
        .values
        .iter()
        .find(|row| row.state == evidence.initial_key)
        .expect("the checked actual initial row")
        .value
        .fixture_copy()
}

/// The `timed-product/v1` document a proof retains.
pub(crate) fn document(record: &AnalyzeRecord) -> Value {
    let bytes = record
        .terminal()
        .and_then(|terminal| terminal.exact_certificate_document())
        .expect("every timed proof retains its certificate document");
    let document: Value = serde_json::from_slice(bytes).expect("a JSON document");
    assert_eq!(
        document["objective"]["profile"],
        "filament.probability-objective/timed-product/v1"
    );
    document
}

pub(crate) fn check(
    world: &World,
    claim: &str,
    document: &Value,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    check_over(
        world,
        world.package.checked().probabilistic_model().claims(),
        claim,
        document,
    )
}

/// [`check`] with `claims` given to `world`'s checker in place of its own.
fn check_over(
    world: &World,
    claims: &[filament_checked::model::probabilistic::CheckedProbabilisticClaim],
    claim: &str,
    document: &Value,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    check_over_under(world, claims, claim, document, crate::route::value_limits())
}

/// [`check_over`] under the caller's explicit value limits.
fn check_over_under(
    world: &World,
    claims: &[filament_checked::model::probabilistic::CheckedProbabilisticClaim],
    claim: &str,
    document: &Value,
    value: filament_exact::ValueLimits,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let identity = claim_identity(crate::claims::claim_ref(
        world.package.checker_record(),
        claim,
    ))
    .expect("an identity");
    let root = crate::route::TestRoot::with_limits(value, &Cancel::new());
    world.checker().check_document(
        claims,
        &identity,
        &serde_json::to_vec(document).expect("serializes"),
        // The two-clock region product of FR-924-AC-6 has 217 states, more
        // than the 128 the shared document limits admit.
        fsl_replay::ProbabilityDocumentLimits {
            states: 4096,
            edges: 65_536,
            ..limits()
        },
        root.bounds().cancel(),
    )
}

/// The timed world's value limits, with all document ceilings unchanged.
fn check_in_timed_scope(
    world: &World,
    claim: &str,
    document: &Value,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    check_over_under(
        world,
        world.package.checked().probabilistic_model().claims(),
        claim,
        document,
        timed_world::VALUE_LIMITS,
    )
}

pub(crate) fn accepted(world: &World, claim: &str, document: &Value) -> bool {
    matches!(
        check(world, claim, document),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
    )
}

fn rejected_rule(world: &World, claim: &str, document: &Value) -> ProbabilityCertificateRule {
    match check(world, claim, document) {
        Ok(ExactProbabilityCertificateCheck::Rejected(rejection)) => rejection.rule,
        other => panic!("expected a rejection, got {other:?}"),
    }
}

/// The certificate rule an item settled `inconclusive` with.
fn rejected_item_rule(record: &AnalyzeRecord) -> CertificateRule {
    match record.terminal().map(|terminal| terminal.value()) {
        Some(TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
            rule, ..
        })) => *rule,
        other => panic!("expected CertificateRejected, got {other:?}"),
    }
}

fn first_value_altered(document: &Value) -> Value {
    let mut altered = document.clone();
    altered["values"][0]["value"] = json!({"numerator": "1", "denominator": "7"});
    altered
}

/// Every value strictly between 0 and 1 set to `to`.
fn set_interior_values(to: Rational) -> impl Fn(&mut ExactProbabilityCertificate) {
    move |certificate| {
        for entry in &mut certificate.values {
            if fixture_less(&ratio(0, 1), &entry.value) && fixture_less(&entry.value, &ratio(1, 1))
            {
                entry.value = to.fixture_copy();
            }
        }
    }
}

// --- FR-920 (TC-2489) -------------------------------------------------------

/// FR-920-AC-1: the digital document names its route, unit, scale and form,
/// spans the clock ranges and is accepted.
#[trace("TC-2489", "FR-920-AC-1")]
#[trace("FSpec-TC-1767", "FSpec-FR-725-AC-1")]
#[test]
fn digital_document_names_route_scale_and_clocks() {
    let world = retx(GUARD, true, "", &every_deadlines());
    let record = settle(&world, "Deadline");
    assert_eq!(proved_value(&record), ratio(99, 100));
    let doc = document(&record);
    let timed = &doc["objective"]["timed"];
    assert_eq!(timed["route"], "digital");
    assert_eq!(timed["scale"], "1");
    assert_eq!(timed["form"], "deadline");
    assert!(accepted(&world, "Deadline", &doc));
}

/// FR-1051-AC-24: the timed value-certificate route takes only the claim
/// list the subject's system was built from. An equal list from a separately
/// checked package is another list: the document the subject accepts is
/// refused over it as an identity mismatch.
#[trace("FR-1051-AC-24")]
#[test]
fn a_timed_value_certificate_over_a_foreign_claim_list_is_refused() {
    let world = retx(GUARD, true, "", &every_deadlines());
    let foreign = retx(GUARD, true, "", &every_deadlines());
    let doc = document(&settle(&world, "Deadline"));
    assert!(accepted(&world, "Deadline", &doc));
    let claims = foreign.package.checked().probabilistic_model().claims();
    assert!(matches!(
        check_over(&world, claims, "Deadline", &doc),
        Err(ProbabilityDocumentError::IdentityMismatch)
    ));
}

/// FR-920-AC-2: a strict guard gives a region document whose keys carry a
/// fraction member.
#[trace("TC-2489", "FR-920-AC-2")]
#[trace("FSpec-TC-1767", "FSpec-FR-725-AC-2")]
#[test]
fn region_document_keeps_fraction_order() {
    let world = retx(STRICT, true, "", &every_deadlines());
    let doc = document(&settle(&world, "Deadline"));
    assert_eq!(doc["objective"]["timed"]["route"], "region");
    let rows = doc["values"].as_array().expect("values");
    let keys = rows
        .iter()
        .map(|row| {
            let encoded = row["state"].as_str().expect("encoded product key");
            let bytes = URL_SAFE_NO_PAD.decode(encoded).expect("base64 product key");
            serde_json::from_slice::<Value>(&bytes).expect("canonical product key")
        })
        .collect::<Vec<_>>();
    let unique: std::collections::BTreeSet<String> =
        keys.iter().map(serde_json::Value::to_string).collect();
    assert_eq!(unique.len(), rows.len());
    assert!(keys.iter().all(|key| key[4][1][0] == "region"));
    assert!(keys.iter().all(|key| {
        key[4][1][4].as_array().is_some_and(|clocks| {
            clocks.iter().all(|clock| {
                clock
                    .as_array()
                    .is_some_and(|parts| parts.len() == 4 && parts[3].as_str().is_some())
            })
        })
    }));
    assert!(accepted(&world, "Deadline", &doc));
}

/// FR-920-AC-3: a document has no component member; adding one rejects.
#[trace("TC-2489", "FR-920-AC-3")]
#[trace("FSpec-TC-1767", "FSpec-FR-725-AC-3")]
#[test]
fn timed_document_has_no_component_member() {
    let world = retx(GUARD, true, "", &every_deadlines());
    let mut doc = document(&settle(&world, "Deadline"));
    doc["components"] = json!([]);
    assert!(!accepted(&world, "Deadline", &doc));
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
            .through_original_operation(),
    )
    .expect("S4 emits the Retx unit");
    let text = String::from_utf8_lossy(emission.package().bytes()).into_owned();
    assert!(!text.contains("timed-product/v1"));
}

// --- FR-921 (TC-2490) -------------------------------------------------------

/// FR-921-AC-1: an altered value rejects `InequalityFails`; another identity
/// refuses before the rebuild.
#[trace("TC-2490", "FR-921-AC-1")]
#[trace("FSpec-TC-1768", "FSpec-FR-751-AC-1")]
#[test]
fn altered_timed_value_is_rejected() {
    let world = retx(GUARD, true, "", &every_deadlines());
    let doc = document(&settle(&world, "Deadline"));
    assert_eq!(
        rejected_rule(&world, "Deadline", &first_value_altered(&doc)),
        ProbabilityCertificateRule::InequalityFails
    );
    assert!(matches!(
        check(&world, "Max", &doc),
        Err(ProbabilityDocumentError::IdentityMismatch)
    ));
}

/// FR-921-AC-2: the stated route and scale are compared, never used; a
/// wrong cap is malformed.
#[trace("TC-2490", "FR-921-AC-2")]
#[trace("FSpec-TC-1768", "FSpec-FR-751-AC-2")]
#[test]
fn stated_route_and_scale_are_compared() {
    let world = retx(GUARD, true, "", &every_deadlines());
    let doc = document(&settle(&world, "Deadline"));
    for (member, value) in [("route", "region"), ("scale", "2")] {
        let mut changed = doc.clone();
        changed["objective"]["timed"][member] = json!(value);
        assert!(
            matches!(
                check(&world, "Deadline", &changed),
                Err(ProbabilityDocumentError::ObjectiveMismatch)
            ),
            "{member}"
        );
    }
}

/// FR-921-AC-3: rows cover exactly the rebuilt product.
#[trace("TC-2490", "FR-921-AC-3")]
#[trace("FSpec-TC-1768", "FSpec-FR-751-AC-3")]
#[test]
fn timed_rows_cover_exactly_the_rebuilt_product() {
    let world = retx(GUARD, true, "", &every_deadlines());
    let doc = document(&settle(&world, "Deadline"));
    let mut missing = doc.clone();
    missing["values"].as_array_mut().expect("values").pop();
    assert_eq!(
        rejected_rule(&world, "Deadline", &missing),
        ProbabilityCertificateRule::Malformed
    );
    // A row from the strict-guard product names a key this product never reaches.
    let strict = retx(STRICT, true, "", &every_deadlines());
    let foreign = document(&settle(&strict, "Deadline"))["values"][0].clone();
    let mut extra = doc.clone();
    extra["values"]
        .as_array_mut()
        .expect("values")
        .push(foreign);
    assert!(!accepted(&world, "Deadline", &extra));
}

// --- FR-922 (TC-2491) -------------------------------------------------------

/// FR-922-AC-1: a strict guard is proved over regions at both extrema.
#[trace("TC-2491", "FR-922-AC-1")]
#[trace("FSpec-TC-1769", "FSpec-FR-752-AC-1")]
#[test]
fn strict_guard_is_certified_over_regions() {
    let world = retx(STRICT, true, "", &every_deadlines());
    for (claim, value) in [("Deadline", ratio(99, 100)), ("Max", ratio(999, 1000))] {
        let record = settle(&world, claim);
        assert_eq!(proved_value(&record), value, "{claim}");
        let doc = document(&record);
        assert_eq!(doc["objective"]["timed"]["route"], "region");
        assert!(accepted(&world, claim, &doc), "{claim}");
    }
}

/// FR-922-AC-2: a digital route is refused, and the closed guard's values
/// are rejected, for a strict guard.
#[trace("TC-2491", "FR-922-AC-2")]
#[trace("FSpec-TC-1769", "FSpec-FR-752-AC-2")]
#[test]
fn digital_values_for_a_strict_guard_are_rejected() {
    let world = retx(STRICT, true, "", &every_deadlines());
    let mut doc = document(&settle(&world, "Deadline"));
    doc["objective"]["timed"]["route"] = json!("digital");
    assert!(matches!(
        check(&world, "Deadline", &doc),
        Err(ProbabilityDocumentError::ObjectiveMismatch)
    ));
    // The closed guard's maximum 9999/10000 stated at the initial state.
    let record = settle_tampered(&world, "Max", |certificate| {
        for entry in &mut certificate.values {
            if entry.value == ratio(999, 1000) {
                entry.value = ratio(9999, 10000);
            }
        }
    });
    assert_eq!(
        rejected_item_rule(&record),
        CertificateRule::InequalityFails
    );
}

/// FR-922-AC-3: expected elapsed time over a strict guard is certified over
/// boundary regions.
#[trace("TC-2491", "FR-922-AC-3")]
#[test]
fn strict_mean_time_is_certified_over_boundary_regions() {
    let world = retx(
        STRICT,
        true,
        "",
        "probabilistic MeanTime using inf on M over (c: M::Call) under every scheduler on origin \
         { expected elapsed until holds(c.late) <= 3 ms }\n",
    );
    let record = settle(&world, "MeanTime");
    assert_eq!(proved_value(&record), ratio(20, 9));
    let doc = document(&record);
    assert_eq!(doc["objective"]["timed"]["form"], "expected-elapsed");
    let encoded = doc["values"][0]["state"]
        .as_str()
        .expect("encoded boundary-region key");
    let bytes = URL_SAFE_NO_PAD.decode(encoded).expect("base64 ProductKey");
    let key: Value = serde_json::from_slice(&bytes).expect("canonical ProductKey");
    assert_eq!(key[4][1][0], "boundary-region");
    assert!(accepted(&world, "MeanTime", &doc));
}

/// FR-922-AC-3: the expected-time threshold is no clock constant, so `<= 3 ms`
/// and `<= 3.01 ms` over the same strict guard state one document scale and
/// one set of states (hand: the constants are 1 ms and the guard's, so the
/// unit stays 1 ms and the value is `20/9` in both).
#[trace("TC-2491", "FR-922-AC-3")]
#[test]
fn an_expected_time_threshold_leaves_the_certificate_scale_alone() {
    let documents: Vec<Value> = ["<= 3 ms", "<= 3.01 ms"]
        .into_iter()
        .map(|bound| {
            let world = retx(
                STRICT,
                true,
                "",
                &format!(
                    "probabilistic MeanTime using inf on M over (c: M::Call) under every scheduler \
                     on origin {{ expected elapsed until holds(c.late) {bound} }}\n"
                ),
            );
            let record = settle(&world, "MeanTime");
            assert_eq!(proved_value(&record), ratio(20, 9), "{bound}");
            document(&record)
        })
        .collect();
    assert_eq!(
        documents[0]["objective"]["timed"]["scale"],
        documents[1]["objective"]["timed"]["scale"]
    );
    assert_eq!(
        documents[0]["values"].as_array().map(Vec::len),
        documents[1]["values"].as_array().map(Vec::len)
    );
}

/// FR-198-AC-6: strong send fairness retains the fair extrema and objective
/// in independently checked expected-elapsed documents.
#[trace("TC-633", "FR-198-AC-6")]
#[test]
fn fair_expected_elapsed_certifies_both_extrema() {
    let claims = concat!(
        "probabilistic MeanLow using inf on M over (c: M::Msg) under every scheduler fair strong Msg::send on origin { expected elapsed until holds(c.late) >= 1 ms }\n",
        "probabilistic MeanHigh using inf on M over (c: M::Msg) under every scheduler fair strong Msg::send on origin { expected elapsed until holds(c.late) <= 3 ms }\n",
    );
    let world = retx_over_named(
        "Msg",
        &["x"],
        &[("send", &["late", "x"])],
        GUARD,
        true,
        "",
        claims,
    );
    for (name, value, optimization) in [
        ("MeanLow", ratio(10, 9), "minimum"),
        ("MeanHigh", ratio(20, 9), "maximum"),
    ] {
        let record = settle(&world, name);
        assert!(
            matches!(
                record.terminal().map(|terminal| terminal.value()),
                Some(TerminalValue::Proved { .. })
            ),
            "{name} did not prove: {record:#?}"
        );
        assert_eq!(proved_value(&record), value);
        let doc = document(&record);
        assert_eq!(
            doc["objective"]["profile"],
            "filament.probability-objective/timed-product/v1"
        );
        assert_eq!(doc["objective"]["optimization"], optimization);
        assert_eq!(doc["objective"]["fairness"].as_array().unwrap().len(), 1);
        assert_eq!(doc["objective"]["fairness"][0]["fairness_kind"], "strong");
        assert_eq!(doc["objective"]["fairness"][0]["granularity"], "whole");
        assert_eq!(
            doc["objective"]["fairness"][0]["target"]["kind"],
            "operation"
        );
        assert_eq!(doc["objective"]["fairness"][0]["target"]["name"], "send");
        assert_eq!(doc["objective"]["timed"]["form"], "expected-elapsed");
        assert!(
            accepted(&world, name, &doc),
            "fair {name} document is independently accepted"
        );
        let mut without_fairness = doc;
        without_fairness["objective"]["fairness"] = json!([]);
        assert!(matches!(
            check(&world, name, &without_fairness),
            Err(ProbabilityDocumentError::ObjectiveMismatch)
        ));
    }
}

/// A send that sets `late` and a toggle that sets `retried`, each disabling
/// the other, both drawing their delay: under `One` (weight 1 each) the one
/// that draws the lower delay fires, and a tie is ordered by the weights.
fn race(toggle_delay: u32) -> World {
    let declarations = format!(
        "pre Send using v on M::Call::send {{ not self.late and not self.retried }}\n\
         post Sent using v on M::Call::send {{ self.late }}\n\
         pre Give using v on M::Call::toggle {{ not self.late and not self.retried }}\n\
         post Gave using v on M::Call::toggle {{ self.retried }}\n\
         delay M::Call::send ~ discrete {{ 1 ms: 1 }};\n\
         delay M::Call::toggle ~ discrete {{ {toggle_delay} ms: 1 }};\n\
         workload One on M {{ weight Call::send = 1; weight Call::toggle = 1; }}\n\
         time invariant Deadline when {{ not self.late and not self.retried }} {{ self.x <= 2 ms }}\n\
         probabilistic MeanTime using inf on M over (c: M::Call) under One on origin \
         {{ expected elapsed until holds(c.late) >= 3 ms }}\n"
    );
    timed_world::world(
        &timed_world::document(&["x"], &[("send", &["late"]), ("toggle", &["retried"])]),
        PROFILES,
        &format!("{}{declarations}", timed_world::DENSE),
    )
}

fn is_certified_infinite(world: &World, claim: &str) -> Value {
    let record = settle(world, claim);
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Certified,
            })
        ),
        "{record:#?}"
    );
    assert!(record.exact_probabilistic.is_none());
    let doc = document(&record);
    assert_eq!(doc["objective"]["timed"]["form"], "expected-elapsed");
    assert_eq!(doc["objective"]["optimization"], "workload");
    assert_eq!(doc["values"], json!([]));
    assert_eq!(doc["ranking"], json!([]));
    assert!(matches!(
        check(world, claim, &doc),
        Ok(ExactProbabilityCertificateCheck::AcceptedInfinite(_))
    ));
    doc
}

/// FR-204-AC-24, over `Retx`: no scheduler reaches `false`, so the workload
/// does not either; the proof is certified, and a row added is rejected.
#[trace("TC-639", "FR-204-AC-24")]
#[trace("TC-2490", "FR-921-AC-7")]
#[test]
fn workload_infinite_mean_time_is_certified() {
    let world = retx(
        GUARD,
        true,
        "workload One on M { weight Call::send = 1; }\n",
        "probabilistic MeanTime using inf on M over (c: M::Call) under One on origin { expected elapsed until holds(false) >= 3 ms }\n",
    );
    let mut doc = is_certified_infinite(&world, "MeanTime");
    assert_eq!(doc["objective"]["targets"], json!([]));
    // A key of the product, taken from a finite proof over the same model.
    let finite = retx(
        GUARD,
        true,
        "",
        "probabilistic MeanTime using inf on M over (c: M::Call) under every scheduler on origin { expected elapsed until holds(c.late) >= 1 ms }\n",
    );
    let key = document(&settle(&finite, "MeanTime"))["values"][0]["state"].clone();
    assert!(key.is_string(), "{key}");
    doc["values"] = json!([{"state": key, "value": {"numerator": "3", "denominator": "1"}}]);
    let checked = check(&world, "MeanTime", &doc);
    assert!(
        matches!(
            &checked,
            Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
                if rejection.rule == fsl_replay::ProbabilityCertificateRule::Malformed
                    && matches!(
                        rejection.at,
                        fsl_replay::ProbabilityCertificateLocus::ProductState(_)
                    )
        ),
        "an extra value row is malformed: {checked:?}"
    );
}

/// FR-204-AC-24: a scheduler could always pick `send`, so only the workload
/// makes the expected time infinite: both draw 1 ms, and `toggle` goes first
/// with probability 1/2, after which `late` never holds and no clock bound is
/// left, so the checker's delay search must end at that state. With `toggle`
/// drawing 2 ms, `send` fires first on every run at 1 ms, so the same
/// document claims an infinity the checker's workload graph denies.
#[trace("TC-639", "FR-204-AC-24")]
#[trace("TC-2490", "FR-921-AC-7")]
#[trace("FR-203-AC-42")]
#[test]
fn a_workload_alone_makes_a_mean_time_infinite() {
    let ordinary = |world| {
        let mut request = request(world, "MeanTime");
        request.limits.document.bytes = 1;
        settle_in_mode(request, EvidenceMode::Off)
    };
    let tie = race(1);
    let record = ordinary(&tie);
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Uncertified,
            })
        ),
        "{record:#?}"
    );
    assert!(record.exact_probabilistic.is_none());
    assert!(record
        .terminal()
        .and_then(|terminal| terminal.exact_certificate_document())
        .is_none());
    let doc = is_certified_infinite(&tie, "MeanTime");
    assert_eq!(
        doc["objective"]["targets"]
            .as_array()
            .expect("targets")
            .len(),
        1
    );

    let sure = race(2);
    // The document is bound to its world's identity: against the finite
    // world the checker refuses it before any rule runs.
    assert!(matches!(
        check(&sure, "MeanTime", &doc),
        Err(ProbabilityDocumentError::IdentityMismatch)
    ));
    for record in [ordinary(&sure), settle(&sure, "MeanTime")] {
        let fsl_analyze::analyze::AnalysisSettlement::Disposed(disposed) = &record.settlement else {
            panic!("expected the unsupported finite workload verdict: {record:#?}");
        };
        assert_eq!(disposed.kind, DispositionKind::Unsupported);
    }
}

/// The all-free infinity control remains independently checked. A digital
/// document cannot certify the mixed close-window subject.
#[trace("TC-2490", "FR-204-AC-24", "FR-921-AC-7")]
#[test]
fn workload_infinite_mean_checker_keeps_mixed_shapes_on_the_region_route() {
    for (send_guard, toggle_guard, delays, target) in [
        (
            "",
            " and self.x <= 0 ms",
            "delay M::Call::send ~ discrete { 1 ms: 1 };\n",
            "holds(c.late)",
        ),
        (
            " and self.x >= 1 ms",
            " and self.x >= 1 ms",
            "",
            "holds(false)",
        ),
    ] {
        let target_world = free_delay_mean_world(
            send_guard,
            toggle_guard,
            delays,
            "under One",
            target,
            ">= 3 ms",
        );
        let source = race(1);
        let source_record = settle(&source, "MeanTime");
        let source_bytes = source_record
            .terminal()
            .and_then(|terminal| terminal.exact_certificate_document())
            .expect("the source claim retains its certificate");
        let root = crate::route::TestRoot::new();
        let mut typed = fsl_replay::read_probability_certificate(
            source_bytes,
            limits(),
            root.bounds().cancel(),
        )
        .expect("source certificate parses");
        let target_claim =
            crate::claims::claim_ref(target_world.package.checker_record(), "MeanTime");
        typed.identity = claim_identity(target_claim).expect("target identity");
        typed.targets.clear();
        let doc: Value = serde_json::from_slice(
            &fsl_replay::write_probability_certificate(&typed, limits(), root.bounds().cancel())
                .expect("rewritten source certificate"),
        )
        .expect("rewritten document parses");
        let checked = check(&target_world, "MeanTime", &doc);
        if !delays.is_empty() {
            assert!(
                matches!(checked, Err(ProbabilityDocumentError::ObjectiveMismatch)),
                "a digital document cannot certify a mixed subject: {checked:?}"
            );
            is_unbuilt_mixed_mean(&target_world);
            continue;
        }
        assert!(
            matches!(
                checked,
                Ok(ExactProbabilityCertificateCheck::AcceptedInfinite(_))
            ),
            "{checked:?}"
        );
    }
}

/// `send` and `toggle`, each disabling the other, with the guards and delay
/// distributions given, under `One`: MeanTime until `late`, which `send`
/// alone sets, so some scheduler reaches it and the workload may not.
fn free_delay_mean_world(
    send: &str,
    toggle: &str,
    delays: &str,
    scheduler: &str,
    target: &str,
    bound: &str,
) -> World {
    let declarations = format!(
        "pre Send using v on M::Call::send {{ not self.late and not self.retried{send} }}\n\
         post Sent using v on M::Call::send {{ self.late }}\n\
         pre Give using v on M::Call::toggle {{ not self.late and not self.retried{toggle} }}\n\
         post Gave using v on M::Call::toggle {{ self.retried }}\n\
         {delays}\
         workload One on M {{ weight Call::send = 1; weight Call::toggle = 1; }}\n\
         time invariant Deadline when {{ not self.late and not self.retried }} {{ self.x <= 2 ms }}\n\
         probabilistic MeanTime using inf on M over (c: M::Call) {scheduler} on origin \
         {{ expected elapsed until {target} {bound} }}\n"
    );
    timed_world::world(
        &timed_world::document(&["x"], &[("send", &["late"]), ("toggle", &["retried"])]),
        PROFILES,
        &format!("{}{declarations}", timed_world::DENSE),
    )
}

fn uncertified_race(send: &str, toggle: &str, delays: &str) -> World {
    free_delay_mean_world(
        send,
        toggle,
        delays,
        "under One",
        "holds(c.late)",
        ">= 3 ms",
    )
}

fn is_not_yet_certifiable(world: &World) {
    is_unsupported_with(world, "not-yet-implemented");
}

fn is_unbuilt_mixed_mean(world: &World) {
    let record = settle(world, "MeanTime");
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Incomplete(
                IncompleteCause::RouteUnavailableRegionMdp
            ))
        ),
        "{record:#?}"
    );
    assert_eq!(
        record.region_cause,
        Some(fsl_eval::simulation::model::RegionCause::MixedDelays)
    );
    assert!(record.exact_probabilistic.is_none());
    assert!(record.probabilistic_counterexample.is_none());
}

fn is_unsupported_with(world: &World, cause: &str) {
    let record = settle(world, "MeanTime");
    assert_eq!(unsupported_cause(&record), cause);
    assert!(record.terminal().is_none());
}

const UNIT_DELAYS: &str = "delay M::Call::send ~ discrete { 1 ms: 1 };\n\
                           delay M::Call::toggle ~ discrete { 1 ms: 1 };\n";

/// FR-204-AC-24, not yet certifiable: strict guards put the workload infinity
/// on the region route. `send` goes first only half the time, so the expected
/// time is infinite, and no checker rederives it there.
#[trace("TC-639", "FR-204-AC-24")]
#[test]
fn a_region_route_workload_infinity_is_not_yet_certified() {
    is_not_yet_certifiable(&uncertified_race(
        " and self.x < 3 ms",
        " and self.x < 3 ms",
        UNIT_DELAYS,
    ));
}

/// FR-204-AC-24: a reachable target under the free-delay workload still has a
/// finite, scheduler-dependent mean and remains unsupported.
#[trace("TC-639", "FR-204-AC-24")]
#[test]
fn a_workload_infinity_with_a_reachable_free_delay_target_is_not_certified() {
    let world = uncertified_race(" and self.x >= 1 ms", " and self.x >= 1 ms", "");
    is_unsupported_with(&world, "not-yet-implemented");
}

/// FR-204-AC-24: over a mixed subject (`send` given, `toggle` free) a
/// reachable target keeps a finite, scheduler-dependent mean, so it needs
/// the unbuilt priced mixed-region process and emits no numeric result.
#[trace("TC-639", "FR-204-AC-24")]
#[test]
fn a_finite_workload_mean_time_over_mixed_delays_stays_incomplete() {
    let world = uncertified_race(
        "",
        " and self.x >= 1 ms",
        "delay M::Call::send ~ discrete { 1 ms: 1 };\n",
    );
    is_unbuilt_mixed_mean(&world);
}

/// FR-204-AC-24: the checker rederives target nonreachability across both
/// scheduler-chosen free delays.
#[trace("TC-639", "FR-204-AC-24")]
#[trace("TC-2490", "FR-921-AC-7")]
#[test]
fn a_workload_infinity_with_racing_free_delays_and_no_target_is_certified() {
    let world = free_delay_mean_world(
        " and self.x >= 1 ms",
        " and self.x >= 1 ms",
        "",
        "under One",
        "holds(false)",
        ">= 3 ms",
    );
    is_certified_infinite(&world, "MeanTime");
}

/// An infinite value does not exempt a mixed subject from its required
/// region process.
#[trace("TC-639", "FR-204-AC-24")]
#[trace("TC-2490", "FR-921-AC-7")]
#[test]
fn a_mixed_workload_infinity_with_a_closing_free_window_stays_incomplete() {
    let world = uncertified_race(
        "",
        " and self.x <= 0 ms",
        "delay M::Call::send ~ discrete { 1 ms: 1 };\n",
    );
    is_unbuilt_mixed_mean(&world);
}

const NEVER: &str = "probabilistic MeanTime using inf on M over (c: M::Call) under every scheduler on origin { expected elapsed until holds(false) >= 3 ms }\n";

/// FR-204-AC-25, FR-920-AC-5: every scheduler misses `false`, so the least
/// expected time is infinite; the proof is certified by a document with no
/// value and no rank, and a row added to it is rejected.
#[trace("TC-639", "FR-204-AC-25")]
#[trace("TC-2489", "FR-920-AC-5")]
#[test]
fn every_scheduler_infinite_mean_time_is_certified() {
    let world = retx(GUARD, true, "", NEVER);
    let record = settle(&world, "MeanTime");
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Certified,
            })
        ),
        "{record:#?}"
    );
    assert!(record.exact_probabilistic.is_none());
    let doc = document(&record);
    assert_eq!(doc["objective"]["timed"]["form"], "expected-elapsed");
    assert_eq!(doc["objective"]["optimization"], "minimum");
    assert_eq!(doc["objective"]["targets"], json!([]));
    assert_eq!(doc["values"], json!([]));
    assert_eq!(doc["ranking"], json!([]));
    assert!(matches!(
        check(&world, "MeanTime", &doc),
        Ok(ExactProbabilityCertificateCheck::AcceptedInfinite(_))
    ));

    // A key of the product, taken from a finite proof over the same model.
    let finite = retx(
        GUARD,
        true,
        "",
        "probabilistic MeanTime using inf on M over (c: M::Call) under every scheduler on origin { expected elapsed until holds(c.late) >= 1 ms }\n",
    );
    let key = fsl_replay::ProbabilityProductKey::from_canonical_bytes(
        URL_SAFE_NO_PAD
            .decode(
                document(&settle(&finite, "MeanTime"))["values"][0]["state"]
                    .as_str()
                    .expect("a key"),
            )
            .expect("base64url"),
    );
    let tampered = settle_tampered(&world, "MeanTime", move |certificate| {
        certificate.values.push(fsl_replay::ExactProbabilityValue {
            state: key.clone(),
            value: ratio(3, 1),
        });
    });
    assert_eq!(rejected_item_rule(&tampered), CertificateRule::Malformed);
}

#[trace("TC-639", "FR-203-AC-24", "FR-203-AC-42", "FR-204-AC-2")]
#[test]
fn ordinary_complete_mean_time_retains_the_digital_extrema() {
    let claims = format!(
        "{}{}",
        mean_claim("MeanLow", false, ">= 1 ms"),
        mean_claim("MeanHigh", false, "<= 3 ms")
    );
    let world = retx(GUARD, true, "", &claims);
    for (claim, expected, extremum) in [
        ("MeanLow", ratio(10, 9), fsl_replay::Extremum::Min),
        ("MeanHigh", ratio(20, 9), fsl_replay::Extremum::Max),
    ] {
        let mut request = request(&world, claim);
        request.limits.document.bytes = 1;
        let ordinary = settle_in_mode(request, EvidenceMode::Off);
        let checked = settle(&world, claim);
        let TerminalValue::Proved {
            basis: basis @ ProofBasis::ExactValue { value, entries, .. },
            certification: Certification::Uncertified,
        } = ordinary
            .terminal()
            .expect("ordinary terminal")
            .value()
            .native_value()
        else {
            panic!("{claim}: ordinary settlement {ordinary:?}");
        };
        let TerminalValue::Proved {
            basis: checked_basis,
            certification: Certification::Certified,
        } = checked
            .terminal()
            .expect("checked terminal")
            .value()
            .native_value()
        else {
            panic!("{claim}: checked settlement {checked:?}");
        };
        assert_eq!(value.value(), &expected);
        assert_eq!(basis, checked_basis);
        assert!(matches!(
            entries.as_slice(),
            [entry] if entry.initial == 0 && entry.binding.is_some()
                && entry.extremum == Some(extremum)
        ));
        assert_eq!(document(&checked)["objective"]["timed"]["route"], "digital");
        assert!(ordinary.exact_probabilistic.is_none());
    }
}

#[trace("TC-639", "FR-203-AC-8", "FR-203-AC-24", "FR-203-AC-42", "FR-204-AC-2")]
#[test]
fn ordinary_initial_mean_time_proves_zero_before_any_timed_race() {
    let claims = format!(
        "{}{}",
        mean_claim("MeanMin", false, ">= 0 ms"),
        mean_claim("MeanMax", false, "<= 1 ms")
    );
    let world = retx(GUARD, true, TWO_DELAYS, &claims)
        .with_initial_states(&[(0, false, true, false)]);
    for (claim, extremum) in [
        ("MeanMin", fsl_replay::Extremum::Min),
        ("MeanMax", fsl_replay::Extremum::Max),
    ] {
        let mut request = request(&world, claim);
        request.limits.document.bytes = 1;
        let ordinary = settle_in_mode(request, EvidenceMode::Off);
        let terminal = ordinary.terminal().expect("an ordinary elapsed proof");
        let TerminalValue::Proved {
            basis: basis @ ProofBasis::ExactValue { value, entries, .. },
            certification: Certification::Uncertified,
        } = terminal.value().native_value()
        else {
            panic!("{extremum:?}: {ordinary:#?}");
        };
        assert_eq!(value.value(), &ratio(0, 1));
        assert!(matches!(
            entries.as_slice(),
            [entry] if entry.initial == 0 && entry.binding.is_some()
                && entry.extremum == Some(extremum)
        ));
        assert!(ordinary.exact_probabilistic.is_none());
        assert!(terminal.exact_certificate_document().is_none());

        let checked = settle(&world, claim);
        let TerminalValue::Proved {
            basis: checked_basis,
            certification: Certification::Certified,
        } = checked
            .terminal()
            .unwrap_or_else(|| panic!("{extremum:?}: {checked:#?}"))
            .value()
            .native_value()
        else {
            panic!("{extremum:?}: {checked:#?}");
        };
        assert_eq!(basis, checked_basis);
        assert_eq!(document(&checked)["objective"]["timed"]["route"], "digital");
    }
}

/// The omitted clock successor retains the cost of reaching its horizon.
#[trace("TC-639", "FR-1042-AC-11", "FR-201-AC-88")]
#[test]
fn ordinary_partial_mean_time_retains_the_elapsed_edge_cost() {
    let world = timed_world::world(
        &timed_world::document(&["x"], &[]),
        PROFILES,
        &format!(
            "{}probabilistic MeanTime using inf on M over (c: M::Call) under every scheduler on origin \
             {{ expected elapsed until holds(c.x >= 1 ms) >= 1 ms }}\n",
            timed_world::DENSE
        ),
    );
    let mut analysis_request = request(&world, "MeanTime");
    analysis_request.limits.max_clock_cap = 2;
    analysis_request.limits.model.limits = analysis_request.limits.model.limits.with_max_states(1);
    analysis_request.limits.document.bytes = 1;
    let record = settle_in_mode(analysis_request, EvidenceMode::Off);
    let terminal = record
        .terminal()
        .expect("the partial elapsed claim settles");
    let TerminalValue::Proved {
        basis:
            ProofBasis::ValueBounds {
                lower,
                upper: fsl_replay::ExactBound::Infinity,
                exploration: fsl_replay::BoundsExploration::Partial,
                ..
            },
        certification: Certification::Uncertified,
    } = terminal.value().native_value()
    else {
        panic!("ordinary partial elapsed claim: {terminal:?}");
    };
    assert_eq!(lower.value(), &ratio(1, 1));
    assert!(terminal.exact_certificate_document().is_none());
}

#[trace("TC-639", "FR-203-AC-2", "FR-203-AC-42", "FR-1042-AC-11")]
#[test]
fn ordinary_partial_mean_elapsed_misses_preserve_the_state_limit() {
    let world = timed_world::world(
        &timed_world::document(&["x"], &[]),
        PROFILES,
        &format!(
            "{}probabilistic MeanMin using inf on M over (c: M::Call) under every scheduler on origin \
             {{ expected elapsed until holds(c.x >= 1 ms) >= 2 ms }}\n\
             probabilistic MeanMax using inf on M over (c: M::Call) under every scheduler on origin \
             {{ expected elapsed until holds(c.x >= 1 ms) <= 3 ms }}\n",
            timed_world::DENSE
        ),
    );
    for claim in ["MeanMin", "MeanMax"] {
        for mode in [EvidenceMode::Off, EvidenceMode::Checked] {
            let mut analysis = request(&world, claim);
            analysis.limits.max_clock_cap = 2;
            analysis.limits.model.limits = analysis.limits.model.limits.with_max_states(1);
            analysis.limits.document.bytes = 1;
            let record = settle_in_mode(analysis, mode);
            let terminal = record
                .terminal()
                .unwrap_or_else(|| panic!("{claim}, {mode:?}: {record:#?}"));
            assert!(
                matches!(
                    terminal.value().native_value(),
                    TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                        if stop.setting == Some(ModelCheckLimit::ExactProbMaxStates.setting())
                            && stop.bound == Some(1)
                ),
                "{claim}, {mode:?}: {terminal:?}"
            );
            assert!(terminal.exact_certificate_document().is_none());
            assert!(record.probabilistic_counterexample.is_none());
        }
    }
}

/// FR-204-AC-22 / FR-201-AC-81: a finite maximum-side Lower policy is
/// replayed as the counterexample to the cap-2 no-operation oracle.
#[trace("TC-639", "FR-201-AC-81", "FR-204-AC-22")]
#[test]
fn cap_two_no_operation_oracle_replays_finite_lower_certificate() {
    let world = timed_world::world(
        &timed_world::document(&["x"], &[]),
        PROFILES,
        &format!(
            "{}probabilistic MeanTime using inf on M over (c: M::Call) under every scheduler on origin \
             {{ expected elapsed until holds(c.x >= 1 ms) <= 3 ms }}\n",
            timed_world::DENSE
        ),
    );
    let mut request = request(&world, "MeanTime");
    request.limits.max_clock_cap = 2;
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let analysis_request = request;
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item(
        RequestIndex::new(0),
        analysis_request,
        crate::route::value_limits(),
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = analyze_items(
        &engines,
        vec![item],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .unwrap_or_else(|error| std::panic::panic_any(error))
    .remove(0);

    assert!(is_refuted(&record), "{record:#?}");
    assert!(matches!(
        record.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Refuted)
    ));
    let counterexample = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the finite Lower document replays as witness evidence");
    assert!(counterexample.evidence().paths.is_empty());
    let lower = counterexample
        .evidence()
        .subsystem
        .as_ref()
        .expect("the witness carries its finite Lower subsystem")
        .as_bytes();
    let root = crate::route::TestRoot::new();
    let decoded = fsl_replay::read_value_bounds_probability_proof_document(
        lower,
        limits(),
        root.bounds().cancel(),
    )
    .unwrap_or_else(|error| std::panic::panic_any(error));
    assert_eq!(decoded.side, fsl_replay::SubsystemBoundKind::Lower);
    assert_eq!(
        decoded.document.document().optimization,
        fsl_replay::ProbabilityObjective::Maximum
    );
    let values: Vec<Rational> = decoded
        .document
        .document()
        .values
        .iter()
        .map(|row| row.value.fixture_copy())
        .collect();
    assert_eq!(values, [ratio(5, 1), ratio(4, 1), ratio(3, 1)]);
    assert!(record
        .terminal()
        .and_then(|terminal| terminal.exact_certificate_document())
        .is_none());
}

/// FR-921-AC-6: a row in an infinite document is rejected, and a document with
/// no row does not make a finite expected time infinite.
#[trace("TC-2490", "FR-921-AC-6")]
#[test]
fn an_infinite_expected_time_is_rederived_not_claimed() {
    let world = retx(GUARD, true, "", NEVER);
    let infinite = document(&settle(&world, "MeanTime"));
    let finite = retx(
        GUARD,
        true,
        "",
        "probabilistic MeanTime using inf on M over (c: M::Call) under every scheduler on origin { expected elapsed until holds(c.late) >= 1 ms }\n",
    );
    let proof = document(&settle(&finite, "MeanTime"));
    for member in ["values", "ranking"] {
        let mut altered = infinite.clone();
        altered[member] = json!([proof[member][0].clone()]);
        assert_eq!(
            rejected_rule(&world, "MeanTime", &altered),
            ProbabilityCertificateRule::Malformed,
            "{member}"
        );
    }
    assert!(accepted(&finite, "MeanTime", &proof));
    let mut emptied = proof;
    emptied["values"] = json!([]);
    emptied["ranking"] = json!([]);
    assert_eq!(
        rejected_rule(&finite, "MeanTime", &emptied),
        ProbabilityCertificateRule::Malformed
    );
}

/// `send` sets `late` once `x >= 1 ms`; no time invariant applies and nothing
/// is urgent, so the initial state is quiescent (FR-231) yet `send` fires
/// there. The least expected time until `late` is exactly 1 ms.
fn quiescent_send(claim: &str) -> World {
    timed_world::world(
        &timed_world::document(&["x"], &[("send", &["late"])]),
        PROFILES,
        &format!(
            "{}pre Send using v on M::Call::send {{ not self.late and self.x >= 1 ms }}\n\
             post Sent using v on M::Call::send {{ self.late }}\n\
             probabilistic MeanTime using inf on M over (c: M::Call) under every scheduler on origin \
             {{ expected elapsed until {claim} }}\n",
            timed_world::DENSE,
        ),
    )
}

/// FR-921-AC-6, FR-231: a quiescent state keeps its enabled steps, so a
/// target the steps never reach is still accepted as infinite. This is the
/// control half only. The false half (a value-free infinity document for a
/// target the quiescent `send` does reach) cannot be built from outside: the
/// producer yields no document for a finite value over a quiescent state, and
/// a forged one must carry the checker's own target keys. The checker rejects
/// it `Malformed` (`check_expected_elapsed`, fsl-replay document/timed.rs),
/// and the in-crate test
/// `a_value_free_infinity_over_a_quiescent_state_that_reaches_the_target_is_malformed`
/// (fsl-replay `quiescent_infinity_tests`) asserts that rejection.
#[trace("TC-2490", "FR-921-AC-6")]
#[test]
fn a_quiescent_state_target_no_step_reaches_is_accepted_as_infinite() {
    let never = quiescent_send("holds(false) >= 100 ms");
    let control = document(&settle(&never, "MeanTime"));
    assert_eq!(control["values"], json!([]));
    assert!(matches!(
        check(&never, "MeanTime", &control),
        Ok(ExactProbabilityCertificateCheck::AcceptedInfinite(_))
    ));
}

#[trace("TC-639", "FR-203-AC-42", "FR-204-AC-25", "FR-921-AC-6")]
#[test]
fn ordinary_quiescent_mean_time_proves_infinite_minimum_without_certificate_bytes() {
    let mut package: Value =
        serde_json::from_slice(&timed_world::document(&["x"], &[("send", &["late", "retried"])]))
            .expect("a timed package");
    package["types"][1]["operations"][0]["params"] =
        json!([timed_world::boolean_parameter("send", "lost")]);
    let world = timed_world::world(
        &serde_json::to_vec(&package).expect("the package writes"),
        PROFILES,
        &format!(
            "{}pre Send using v on M::Call::send {{ not self.retried and self.x >= 1 ms }}\n\
             post Sent using v on M::Call::send {{ self.retried and self.late = not lost }}\n\
             random M::Call::send(lost) ~ {{ true: 1, false: 1 }};\n{}",
            timed_world::DENSE,
            mean_claim("MeanTime", false, ">= 100 ms")
        ),
    );
    // Send can reach late, but a loss runs into a quiescent continuation
    // where the source has no new send. No scheduler reaches late a.s.
    let mut request = request(&world, "MeanTime");
    request.limits.document.bytes = 1;
    let ordinary = settle_in_mode(request, EvidenceMode::Off);
    assert!(
        matches!(
            ordinary.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Uncertified,
            })
        ),
        "{ordinary:#?}"
    );
    assert!(ordinary.exact_probabilistic.is_none());
    assert!(ordinary
        .terminal()
        .and_then(|terminal| terminal.exact_certificate_document())
        .is_none());

    let checked = settle(&world, "MeanTime");
    let document = document(&checked);
    assert_eq!(document["objective"]["timed"]["route"], "digital");
    assert!(
        !document["objective"]["targets"]
            .as_array()
            .expect("target rows")
            .is_empty()
    );
    assert_eq!(document["values"], json!([]));
    assert!(matches!(
        check(&world, "MeanTime", &document),
        Ok(ExactProbabilityCertificateCheck::AcceptedInfinite(_))
    ));
}

// --- FR-923 (TC-2492) -------------------------------------------------------

/// A `discrete` delay over every scheduler leaves no choice: minimum and
/// maximum are the workload's value. This is the proof half of FR-923-AC-1,
/// whose refutation half is the ignored test below, so the criterion is
/// tagged there.
#[trace("TC-2492")]
#[trace("FSpec-TC-1769", "FSpec-FR-752-AC-3")]
#[test]
fn every_scheduler_discrete_delay_is_certified() {
    let world = retx(GUARD, true, TWO_DELAYS, &every_deadlines());
    let record = settle(&world, "Deadline");
    assert_eq!(proved_value(&record), ratio(159_129, 160_000));
    let doc = document(&record);
    assert!(accepted(&world, "Deadline", &doc));
}

/// FR-923-AC-1: a bound above the discrete delay's exact value is refuted.
#[trace("TC-2492", "FR-923-AC-1")]
#[test]
fn every_scheduler_discrete_delay_refutes() {
    let world = retx(GUARD, true, TWO_DELAYS, &every_deadlines());
    let record = settle(&world, "Strict");
    assert!(is_refuted(&record), "{record:#?}");
    let mass = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the refutation carries its witness")
        .mass()
        .expect("replayed path-set mass")
        .fixture_copy();
    assert_eq!(mass, ratio(871, 160_000));
}

/// FSpec FR-421-AC-2 / TC-374: two losses at 2 ms and 4 ms form the one
/// replayed counterexample path. After the second send resets `x` at the
/// 4 ms horizon, the next send's `x >= 1 ms` guard cannot be met in-window.
#[trace("FSpec-TC-374", "FSpec-FR-421-AC-2")]
#[test]
fn deadline_at_995_refutes_with_two_losses_at_the_horizon() {
    let world = retx(
        GUARD,
        true,
        "",
        &deadline("Deadline", "under every scheduler", ">= 0.995"),
    );
    let record = settle(&world, "Deadline");
    assert!(is_refuted(&record), "{record:#?}");
    let counterexample = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the refutation has reproduced path evidence");
    assert_eq!(
        counterexample.mass().expect("replayed path-set mass"),
        &ratio(1, 100)
    );
    let evidence = counterexample.evidence();
    assert_eq!(evidence.paths.len(), 1);
    let path = &evidence.paths[0];
    let mut elapsed = ratio(0, 1);
    let mut loss_times = Vec::new();
    for step in &path.steps {
        elapsed = fixture_add(&elapsed, &step.elapsed);
        if step
            .transition
            .as_ref()
            .is_some_and(|transition| transition.operation().contains("Call/send"))
        {
            let draw = step.draw.as_ref().expect("send carries its loss draw");
            assert!(matches!(
                draw.as_slice(),
                [filament_exact::Value::Boolean(true)]
            ));
            loss_times.push(elapsed.fixture_copy());
        }
    }
    assert_eq!(loss_times, [ratio(2, 1), ratio(4, 1)]);
    assert!(
        path.steps
            .last()
            .is_some_and(|step| { matches!(&step.choice, fsl_replay::ProductAction::UnitDelay) }),
        "after the second loss at 4 ms, the witness advances past the horizon"
    );
    assert_eq!(elapsed, ratio(5, 1));
    let root = crate::route::TestRoot::new();
    let exec = root.exec();
    let (_, counterexamples) =
        fsl_analyze::analyze::split_records(vec![record], &world.package, &exec);
    let wire = counterexamples[0]
        .wire
        .as_ref()
        .expect("the timed witness has an FR-413 spelling");
    assert_eq!(
        wire["bound"],
        json!({
            "type": "probability",
            "comparison": "greater-or-equal",
            "threshold": {"numerator": "199", "denominator": "200"}
        })
    );
}

/// FR-923-AC-1: a refutation is evidence only when the checker's own replay of
/// the timed product reproduces it, so a witness whose path does not end in the
/// forbidden decided state does not settle `refuted`.
#[trace("TC-2492", "FR-923-AC-1")]
#[test]
fn altered_timed_witness_is_not_refuted() {
    let world = retx(GUARD, true, TWO_DELAYS, &every_deadlines());
    let record = settle_witness_tampered(&world, "Strict", |witness| {
        let initial = witness.initial_key.clone();
        for path in &mut witness.paths {
            path.steps.last_mut().expect("a step").post_key = initial.clone();
        }
    });
    assert!(!is_refuted(&record), "{record:#?}");
    assert!(record.probabilistic_counterexample.is_none());
}

/// FR-202-AC-47: a timed deadline witness names the claim's binding and no
/// instance. One with no binding, another object or an instance is refused.
#[trace("TC-637", "FR-202-AC-47")]
#[test]
fn a_timed_witness_with_another_binding_is_refused() {
    use fsl_replay::{ProbabilityWitnessError, ProbabilityWitnessReplay};
    use fsl_replay_base::test_support::fixture_object_reference;

    // `send` draws nothing. A scheduler may take it by 2 ms, so `late` is
    // reached with maximum probability 1 and `<= 0.9999` is refuted. The
    // package route reads no deadline claim, so only the source replay is here.
    let body = format!(
        "{}\
         pre Send using v on M::Call::send {{ not self.late }}\n\
         post Sent using v on M::Call::send {{ self.late = true }}\n\
         {}",
        timed_world::DENSE,
        deadline("Max", "under every scheduler", "<= 0.9999"),
    );
    let world = timed_world::world(
        &timed_world::document(&["x"], &[("send", &["late"])]),
        PROFILES,
        &body,
    );
    let limits = ExactProbLimits::default();
    let source = world.checker();
    let root = crate::route::TestRoot::new();
    let from_source = |witness: &fsl_replay::ProbabilisticCounterexample| {
        source.replay_witness(&witness.item, witness, &limits, root.bounds().cancel())
    };
    let record = settle_witness_tampered(&world, "Max", |witness| {
        let token = match from_source(witness) {
            Ok(ProbabilityWitnessReplay::Reproduced(token)) => token,
            Err(fsl_replay::ProbabilityWitnessError::Stopped(stop)) => std::panic::panic_any(stop),
            Err(fsl_replay::ProbabilityWitnessError::Kernel(stop)) => std::panic::panic_any(stop),
            Err(error) => std::panic::panic_any(error),
            Ok(other) => panic!("the produced witness reproduces: {other:?}"),
        };
        assert_eq!(token.mass().expect("replayed path-set mass"), &ratio(1, 1));
        let refused =
            |name, altered: &fsl_replay::ProbabilisticCounterexample| match from_source(altered) {
                Err(ProbabilityWitnessError::Refused) => {}
                Err(ProbabilityWitnessError::Stopped(stop)) => std::panic::panic_any(stop),
                Err(ProbabilityWitnessError::Kernel(stop)) => std::panic::panic_any(stop),
                Err(error) => std::panic::panic_any(error),
                Ok(other) => panic!("{name}: {other:?}"),
            };
        let bound = witness.binding.take().expect("the claim binds `c`");
        assert_eq!(bound.object().as_str(), "c");
        refused("unbound", witness);
        let fixture = FixtureContext::new();
        let declared = bound.object_type();
        let owner = declared
            .checked_owner_effective_type(fixture.bounds(), fixture.storage())
            .unwrap_or_else(|stop| std::panic::panic_any(stop));
        let declared = filament_exact::EffectiveId::construct(
            owner.as_ref(),
            declared.original().clone(),
            fixture.bounds(),
            fixture.storage(),
        )
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
        let universe = filament_exact::UniverseId::construct(
            bound.universe().root_type().clone(),
            fixture.bounds(),
            fixture.storage(),
        )
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
        witness.binding = Some(fixture_object_reference(universe, declared, "other"));
        refused("other object", witness);
        witness.instance = Some(copy_object_reference(&bound));
        witness.binding = Some(bound);
        refused("named instance", witness);
        witness.instance = None;
    });
    assert!(is_refuted(&record), "{record:#?}");
}

/// FR-196-AC-9: a timed model key retains every declared digital clock and the
/// claim's deadline fact, and the two clocks of the world differ in some key.
/// (The order-independent placement of clocks is covered in the crate by
/// `digital_key_clock_tests`, which has no owning AC.)
#[trace("FR-196-AC-9")]
#[test]
fn a_timed_digital_key_retains_every_clock_and_the_deadline_fact() {
    let world = retx_over(
        &["x", "a"],
        &[("send", &["late", "x", "a"])],
        " and self.x >= 1 ms and self.a >= 0 ms",
        true,
        TWO_DELAYS,
        &every_deadlines(),
    );
    let doc = document(&settle(&world, "Deadline"));
    assert_eq!(doc["objective"]["timed"]["route"], "digital");
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Deadline");
    let system = world.system();
    let timed = fsl_eval::simulation::model::TimedSystem::new(
        &system,
        &claim.subject().alias,
        &crate::route::TestRoot::new().exec(),
    )
    .unwrap_or_else(|error| std::panic::panic_any(error));
    let places: Vec<String> = timed
        .places()
        .iter()
        .map(|place| {
            timed
                .model()
                .clock(place.clock())
                .expect("a clock")
                .name()
                .to_string()
        })
        .collect();
    let mut distinct = false;
    for entry in doc["values"].as_array().expect("values") {
        let encoded = entry["state"].as_str().expect("encoded key");
        let bytes = URL_SAFE_NO_PAD.decode(encoded).expect("base64 key");
        let key: Value = serde_json::from_slice(&bytes).expect("canonical key");
        let clocks = key[4][1][4].as_array().expect("clocks").clone();
        assert_eq!(
            clocks.len(),
            places.len(),
            "every declared digital clock is retained"
        );
        let deadline = key[4][1][5]
            .as_array()
            .expect("the timed claim's deadline fact");
        assert_eq!(deadline[0], "deadline");
        let deadline_bound: i64 = deadline[1]
            .as_str()
            .expect("scaled closed deadline bound")
            .parse()
            .expect("canonical deadline integer");
        let elapsed: i64 = deadline[2]
            .as_str()
            .expect("elapsed deadline clock")
            .parse()
            .expect("canonical elapsed integer");
        assert_eq!(
            deadline_bound, 4,
            "the claim's 4 ms deadline is retained at scale 1"
        );
        assert!(
            (0..=5).contains(&elapsed),
            "deadline clock is capped at D + 1"
        );
        assert!(matches!(
            key[4][1][6].as_str(),
            Some("running" | "idle-ready" | "idle-delayed")
        ));
        let scale: i64 = key[4][1][3]
            .as_str()
            .expect("scale")
            .parse()
            .expect("number");
        assert_eq!(scale, 1, "the least common denominator is retained");
        let whole = |name: &str| -> i64 {
            clocks
                .iter()
                .find(|clock| clock[0][1] == name)
                .and_then(|clock| clock[1].as_str())
                .expect("the clock is keyed")
                .parse()
                .expect("whole ticks")
        };
        distinct |= whole("x") != whole("a");
    }
    assert!(distinct, "some state must tell the two clocks apart");
}

fn settle_witness_tampered(
    world: &World,
    claim: &str,
    tamper: impl Fn(&mut fsl_replay::ProbabilisticCounterexample),
) -> AnalyzeRecord {
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let analysis_request = request(world, claim);
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = fsl_analyze::analyze::exact_probabilistic_item_witness_tampered(
        RequestIndex::new(0),
        analysis_request,
        tamper,
        crate::route::value_limits(),
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    analyze_items(
        &engines,
        vec![item],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .unwrap_or_else(|error| std::panic::panic_any(error))
    .remove(0)
}

/// Move a real refuting path-set into the fixture for a different claim.
fn transplant_witness(world: &World, donor_claim: &str, target_claim: &str) -> AnalyzeRecord {
    use fsl_replay::{ProbabilisticCounterexample, ProbabilityWitnessReplay};
    use std::cell::RefCell;

    let captured = RefCell::new(None);
    let source = world.checker();
    let limits = ExactProbLimits::default();
    let root = crate::route::TestRoot::new();
    let system = world.system();
    let exec = root.exec();
    let _ = settle_witness_tampered(world, donor_claim, |witness| {
        assert!(matches!(
            source.replay_witness(&witness.item, witness, &limits, root.bounds().cancel()),
            Ok(ProbabilityWitnessReplay::Reproduced(_))
        ));
        let donor = ProbabilisticCounterexample {
            item: witness.item.clone(),
            binding: witness.binding.take(),
            instance: witness.instance.take(),
            initial: system
                .clone_state_within(
                    &witness.initial,
                    limits.model.identity,
                    exec.bounds(),
                    exec.builder(),
                )
                .unwrap_or_else(|error| match error {
                    fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => {
                        std::panic::panic_any(stop)
                    }
                    other => panic!("the donor's original initial state copies: {other:?}"),
                }),
            initial_key: witness.initial_key.clone(),
            scheduler: std::mem::take(&mut witness.scheduler),
            paths: std::mem::take(&mut witness.paths),
            subsystem: witness.subsystem.take(),
        };
        assert!(captured.borrow_mut().replace(donor).is_none());
    });
    settle_witness_tampered(world, target_claim, |witness| {
        let mut donor = captured
            .borrow_mut()
            .take()
            .expect("the donor witness is captured");
        donor.item = witness.item.clone();
        *witness = donor;
    })
}

/// FR-923-AC-1: a forged path into a decided state the chosen choice has no
/// outcome to is not reported: the mass is the checker graph's own and the
/// evidence keeps only the paths the checker validated.
#[trace("TC-2492", "FR-923-AC-1")]
#[test]
fn a_forged_decided_target_is_neither_counted_nor_reported() {
    let world = retx(GUARD, true, TWO_DELAYS, &every_deadlines());
    let honest = settle(&world, "Strict");
    let honest_witness = honest
        .probabilistic_counterexample
        .as_ref()
        .expect("the refutation carries its witness");
    let paths = honest_witness.evidence().paths.len();
    assert!(paths >= 2, "the forgery needs a second honest path");
    // Replace the decided end of one honest path by the decided end of another.
    // Where the new end is no outcome of the chosen choice the path leaves the
    // evidence; wherever the witness still refutes, the mass is the honest one.
    let mut dropped_one = false;
    for victim in 0..paths {
        for source in 0..paths {
            let forged = settle_witness_tampered(&world, "Strict", |witness| {
                let other = witness.paths[source]
                    .steps
                    .last()
                    .expect("a step")
                    .post_key
                    .clone();
                witness.paths[victim]
                    .steps
                    .last_mut()
                    .expect("a step")
                    .post_key = other;
            });
            if let Some(reproduced) = forged.probabilistic_counterexample.as_ref() {
                assert_eq!(
                    reproduced.mass().expect("replayed path-set mass"),
                    honest_witness.mass().expect("producer path-set mass")
                );
                assert!(reproduced.evidence().paths.len() <= paths);
                dropped_one |= reproduced.evidence().paths.len() < paths;
            }
        }
    }
    assert!(dropped_one, "some forged end must leave the evidence");
}

/// FR-923-AC-3: a witness that takes the tie's NON-failing ordering does not
/// reach the bound, whatever claim it is replayed against.
#[trace("TC-2492", "FR-923-AC-3")]
#[test]
fn a_witness_of_the_non_failing_choice_is_not_refuted() {
    let claim = |name: &str, comparison: &str| {
        format!(
            "probabilistic {name} using ev on M over (c: M::Call) under every scheduler on origin \
             {{ probability {comparison} [ eventually[0 ms, 5 ms] holds(c.retried) ] }}\n"
        )
    };
    let world = retx_with(
        &[("send", &["late", "x"]), ("tick", &["retried"])],
        GUARD,
        true,
        "delay M::Call::send ~ discrete { 2 ms: 1 };\n\
         pre Tick using v on M::Call::tick { not self.late and not self.retried and self.x >= 2 ms }\n\
         post Ticked using v on M::Call::tick { self.retried = true }\n",
        &format!("{}{}", claim("Most", "<= 0.6"), claim("Least", ">= 0.9")),
    );
    let most = settle(&world, "Most");
    assert!(is_refuted(&most), "{most:#?}");
    // The `Least` witness runs the ordering that never retries.
    let transplanted = transplant_witness(&world, "Least", "Most");
    assert!(!is_refuted(&transplanted), "{transplanted:#?}");
    assert!(transplanted.probabilistic_counterexample.is_none());
}

/// FR-923-AC-2: values that read the drawn delay as a free choice are
/// rejected.
#[trace("TC-2492", "FR-923-AC-2")]
#[trace("FSpec-TC-1769", "FSpec-FR-752-AC-4")]
#[test]
fn distribution_free_values_are_rejected() {
    let world = retx(GUARD, true, TWO_DELAYS, &every_deadlines());
    let record = settle_tampered(&world, "Deadline", |certificate| {
        for entry in &mut certificate.values {
            if entry.value == ratio(159_129, 160_000) {
                entry.value = ratio(99, 100);
            }
        }
    });
    assert_eq!(
        rejected_item_rule(&record),
        CertificateRule::InequalityFails
    );
}

/// FR-923-AC-3: over every scheduler a tie at the least delay is the
/// scheduler's choice, so the maximum is 1 and a bound of `<= 0.6` is refuted.
#[trace("TC-2492", "FR-923-AC-3")]
#[test]
fn every_scheduler_tie_is_the_schedulers_choice() {
    // `send` is drawn at 2 ms; `tick` is free but can only fire at x = 2 ms.
    let claim = |name: &str, scheduler: &str| {
        format!(
            "probabilistic {name} using ev on M over (c: M::Call) {scheduler} on origin \
             {{ probability <= 0.6 [ eventually[0 ms, 5 ms] holds(c.retried) ] }}\n"
        )
    };
    let world = retx_with(
        &[("send", &["late", "x"]), ("tick", &["retried"])],
        GUARD,
        true,
        "delay M::Call::send ~ discrete { 2 ms: 1 };\n\
         pre Tick using v on M::Call::tick { not self.late and not self.retried and self.x >= 2 ms }\n\
         post Ticked using v on M::Call::tick { self.retried = true }\n\
         workload Both on M { weight Call::send = 1; weight Call::tick = 1; }\n",
        &format!(
            "{}{}",
            claim("Every", "under every scheduler"),
            claim("Weighted", "under Both")
        ),
    );
    let record = settle(&world, "Every");
    assert!(is_refuted(&record), "{record:#?}");
}

/// FR-923-AC-3: the same tie under the workload `Both` is resolved by its
/// weights and gives `21/40`.
#[trace("TC-2492", "FR-923-AC-3")]
#[test]
fn a_workload_resolves_a_timed_tie_by_its_weights() {
    let claim = |name: &str, scheduler: &str| {
        format!(
            "probabilistic {name} using ev on M over (c: M::Call) {scheduler} on origin \
             {{ probability <= 0.6 [ eventually[0 ms, 5 ms] holds(c.retried) ] }}\n"
        )
    };
    let world = retx_with(
        &[("send", &["late", "x"]), ("tick", &["retried"])],
        GUARD,
        true,
        "delay M::Call::send ~ discrete { 2 ms: 1 };\n\
         pre Tick using v on M::Call::tick { not self.late and not self.retried and self.x >= 2 ms }\n\
         post Ticked using v on M::Call::tick { self.retried = true }\n\
         workload Both on M { weight Call::send = 1; weight Call::tick = 1; }\n",
        &format!(
            "{}{}",
            claim("Every", "under every scheduler"),
            claim("Weighted", "under Both")
        ),
    );
    let record = settle(&world, "Weighted");
    assert_eq!(proved_value(&record), ratio(21, 40));
    // The independent checker accepts the document under the workload's own
    // spelling of the objective.
    let doc = document(&record);
    let optimization = doc["objective"]["optimization"].as_str().expect("text");
    // The tie leaves the scheduler a choice (free tick against send, then
    // unit against idle delay), so a `<=` bound is spelled by the maximum.
    assert_eq!(optimization, "workload-maximum");
    assert!(accepted(&world, "Weighted", &doc));
    for other in ["workload", "workload-minimum"] {
        assert!(
            objective_mismatch(&world, "Weighted", &relabelled(&doc, other)),
            "{other}"
        );
    }
}

/// The FR-923-AC-3 world with a workload claim of bound `bound`.
fn weighted_tie(bound: &str) -> World {
    retx_with(
        &[("send", &["late", "x"]), ("tick", &["retried"])],
        GUARD,
        true,
        "delay M::Call::send ~ discrete { 2 ms: 1 };\n\
         pre Tick using v on M::Call::tick { not self.late and not self.retried and self.x >= 2 ms }\n\
         post Ticked using v on M::Call::tick { self.retried = true }\n\
         workload Both on M { weight Call::send = 1; weight Call::tick = 1; }\n",
        &format!(
            "probabilistic Weighted using ev on M over (c: M::Call) under Both on origin \
             {{ probability {bound} [ eventually[0 ms, 5 ms] holds(c.retried) ] }}\n"
        ),
    )
}

/// FR-923-AC-3: a workload bound its value `21/40` misses is refuted with the
/// checker's own exact mass of the forbidden outcome.
#[trace("TC-2492", "FR-923-AC-3")]
#[test]
fn a_workload_refutes_a_timed_deadline_with_its_exact_mass() {
    let world = weighted_tie("<= 0.5");
    let record = settle(&world, "Weighted");
    assert!(is_refuted(&record), "{record:#?}");
    let mass = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the refutation carries its witness")
        .mass()
        .expect("replayed path-set mass")
        .fixture_copy();
    assert_eq!(mass, ratio(21, 40));
}

/// FR-923-AC-3: a workload value altered in the certificate is rejected.
#[trace("TC-2492", "FR-923-AC-3")]
#[test]
fn a_tampered_workload_certificate_is_rejected() {
    let world = weighted_tie("<= 0.6");
    let record = settle_tampered(&world, "Weighted", |certificate| {
        for entry in &mut certificate.values {
            if entry.value == ratio(21, 40) {
                entry.value = ratio(1, 2);
            }
        }
    });
    assert_eq!(
        rejected_item_rule(&record),
        CertificateRule::InequalityFails
    );
    let doc = document(&settle(&world, "Weighted"));
    assert!(!accepted(&world, "Weighted", &first_value_altered(&doc)));
}

/// FR-923-AC-3: a witness altered after production cannot change a workload
/// refutation: the mass is the checker graph's own, so a path that no longer
/// ends in the forbidden state is not reported.
#[trace("TC-2492", "FR-923-AC-3")]
#[test]
fn an_altered_workload_witness_is_not_refuted() {
    let world = weighted_tie("<= 0.5");
    let record = settle_witness_tampered(&world, "Weighted", |witness| {
        let initial = witness.initial_key.clone();
        for path in &mut witness.paths {
            path.steps.last_mut().expect("a step").post_key = initial.clone();
        }
    });
    assert!(!is_refuted(&record), "{record:#?}");
    assert!(record.probabilistic_counterexample.is_none());
}

/// `doc` with its optimization spelled `spelling`.
fn relabelled(doc: &Value, spelling: &str) -> Value {
    let mut altered = doc.clone();
    altered["objective"]["optimization"] = json!(spelling);
    altered
}

/// Whether the checker rejects `doc` for the spelling of its optimization.
fn objective_mismatch(world: &World, claim: &str, doc: &Value) -> bool {
    matches!(
        check(world, claim, doc),
        Err(ProbabilityDocumentError::OptimizationMismatch)
    )
}

/// The spelling a proof's document states.
fn spelling(record: &AnalyzeRecord) -> String {
    document(record)["objective"]["optimization"]
        .as_str()
        .expect("text")
        .to_owned()
}

/// The mass of a refutation's witness.
fn witness_mass(record: &AnalyzeRecord) -> Rational {
    record
        .probabilistic_counterexample
        .as_ref()
        .expect("the refutation carries its witness")
        .mass()
        .expect("replayed path-set mass")
        .fixture_copy()
}

/// `tick` is free and guarded `self.x >= 1 ms` (window 1 to 2 ms) while `send`
/// is given `delays`, under `Both`: the scheduler picks tick at 1 or at 2, so
/// the minimum is below the maximum. `claims` are `(name, bound)` pairs over
/// `eventually[0 ms, 5 ms] holds(c.retried)`.
fn free_tick_world(delays: &str, claims: &[(&str, &str)]) -> World {
    let claims: String = claims
        .iter()
        .map(|(name, bound)| {
            format!(
                "probabilistic {name} using ev on M over (c: M::Call) under Both on origin \
                 {{ probability {bound} [ eventually[0 ms, 5 ms] holds(c.retried) ] }}\n"
            )
        })
        .collect();
    retx_with(
        &[("send", &["late", "x"]), ("tick", &["retried"])],
        GUARD,
        true,
        &format!(
            "delay M::Call::send ~ discrete {delays};\n\
             pre Tick using v on M::Call::tick {{ not self.late and not self.retried and self.x >= 1 ms }}\n\
             post Ticked using v on M::Call::tick {{ self.retried = true }}\n\
             workload Both on M {{ weight Call::send = 1; weight Call::tick = 1; }}\n"
        ),
        &claims,
    )
}

/// FR-920-AC-4: over a workload that leaves the scheduler a delay choice, a
/// `>=` bound is spelled and decided by the minimum and a `<=` bound by the
/// maximum, and the other spellings are not the checker's own. With `send`
/// given 1 or 2 ms the minimum is `8641/32000` and the maximum
/// `7876923/10240000`.
#[trace("TC-2489", "FR-920-AC-4")]
#[test]
fn a_workload_with_a_delay_choice_is_decided_on_its_extremum() {
    let world = free_tick_world(
        "{ 1 ms: 1, 2 ms: 1 }",
        &[
            ("AtLeastMin", ">= 0.27003125"),
            ("AtMostMax", "<= 0.76923076171875"),
        ],
    );
    let least = settle(&world, "AtLeastMin");
    assert_eq!(proved_value(&least), ratio(8641, 32000));
    assert_eq!(spelling(&least), "workload-minimum");
    let checked = check_in_timed_scope(&world, "AtLeastMin", &document(&least));
    assert!(
        matches!(checked, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "{checked:?}"
    );
    let most = settle(&world, "AtMostMax");
    assert_eq!(proved_value(&most), ratio(7_876_923, 10_240_000));
    assert_eq!(spelling(&most), "workload-maximum");
    let checked = check_in_timed_scope(&world, "AtMostMax", &document(&most));
    assert!(
        matches!(checked, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "{checked:?}"
    );
    for other in ["workload", "workload-maximum"] {
        let checked =
            check_in_timed_scope(&world, "AtLeastMin", &relabelled(&document(&least), other));
        assert!(
            matches!(checked, Err(ProbabilityDocumentError::OptimizationMismatch)),
            "{other}: {checked:?}"
        );
    }
    for other in ["workload", "workload-minimum"] {
        let checked =
            check_in_timed_scope(&world, "AtMostMax", &relabelled(&document(&most), other));
        assert!(
            matches!(checked, Err(ProbabilityDocumentError::OptimizationMismatch)),
            "{other}: {checked:?}"
        );
    }
}

/// The world where `send` is given 2 ms: the minimum is `21/40` (tick at 2,
/// the tie) and the maximum 1 (tick at 1).
fn between_world() -> World {
    free_tick_world(
        "{ 2 ms: 1 }",
        &[("AtLeastBetween", ">= 0.8"), ("AtMostBetween", "<= 0.8")],
    )
}

/// FR-920-AC-4: a bound strictly between the extrema is refuted with the mass
/// the checker recomputes for the extremum's scheduler: `>= 0.8` over the
/// minimum `21/40` fails with `19/40` (not retrying), `<= 0.8` under the
/// maximum 1 fails with 1.
#[trace("TC-2489", "FR-920-AC-4")]
#[test]
fn a_bound_between_the_extrema_is_refuted_with_the_recomputed_mass() {
    let world = between_world();
    let below = settle(&world, "AtLeastBetween");
    assert!(is_refuted(&below), "{below:#?}");
    // The witness scheduler's failing mass, recomputed by the checker, is
    // above the bound's `1 - 0.8` and never above the best a scheduler does.
    let mass = witness_mass(&below);
    assert!(
        fixture_less(&ratio(1, 5), &mass) && !fixture_less(&ratio(19, 40), &mass),
        "{mass:?}"
    );
    let above = settle(&world, "AtMostBetween");
    assert!(is_refuted(&above), "{above:#?}");
    assert_eq!(witness_mass(&above), ratio(1, 1));
}

/// FR-920-AC-4: a witness that picks tick at 2 (the minimising choice)
/// cannot refute the bound the maximum fails.
#[trace("TC-2489", "FR-920-AC-4")]
#[test]
fn a_witness_of_the_other_extremum_settles_parity() {
    let world = between_world();
    let transplanted = transplant_witness(&world, "AtLeastBetween", "AtMostBetween");
    assert!(transplanted.probabilistic_counterexample.is_none());
    assert!(
        matches!(
            transplanted.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Inconclusive(
                InconclusiveCause::ReplayParity(_)
            ))
        ),
        "{transplanted:#?}"
    );
}

/// FR-920-AC-4: a workload whose product has one choice at every state is
/// spelled `workload`, and a residual spelling is not its own.
#[trace("TC-2489", "FR-920-AC-4")]
#[test]
fn a_workload_with_no_choice_is_spelled_workload() {
    let world = retx_with(
        &[("send", &["late", "x"])],
        GUARD,
        true,
        TWO_DELAYS,
        &format!(
            "workload Both on M {{ weight Call::send = 1; }}\n{}",
            deadline("Chain", "under Both", ">= 0.5")
        ),
    );
    let record = settle(&world, "Chain");
    let doc = document(&record);
    assert_eq!(spelling(&record), "workload");
    assert!(accepted(&world, "Chain", &doc));
    for other in ["workload-minimum", "workload-maximum"] {
        assert!(
            objective_mismatch(&world, "Chain", &relabelled(&doc, other)),
            "{other}"
        );
    }
}

/// The unsupported cause an item settled with.
fn unsupported_cause(record: &AnalyzeRecord) -> String {
    let fsl_analyze::analyze::AnalysisSettlement::Disposed(disposed) = &record.settlement else {
        panic!("expected a disposition, got {record:#?}");
    };
    assert_eq!(disposed.kind, DispositionKind::Unsupported);
    disposed
        .diagnostic
        .as_ref()
        .expect("a cause")
        .code
        .cause()
        .to_owned()
}

/// The free-delay refusal names the actual digital state and complete draw identity.
fn assert_not_stochastic(
    world: &World,
    record: &AnalyzeRecord,
    operation: &str,
    arguments: &[&str],
    clock: &str,
) {
    let terminal = record.terminal().expect("unsupported is terminal");
    let TerminalValue::Unsupported(fsl_replay::UnavailabilityCause::NotStochastic {
        state: fsl_replay::NotStochasticState::Product(state),
        identity,
    }) = terminal.value()
    else {
        panic!("the free-delay refusal names its product state and transition: {record:#?}");
    };
    let key: Value = serde_json::from_slice(state.as_bytes()).expect("a canonical product key");
    assert_eq!(key[0], "filament.probability-product-key/v1");
    assert_eq!(key[4][1][0], "digital");
    assert_eq!(key[4][1][4][0][1], clock);
    let actual_operation: Value =
        serde_json::from_str(identity.operation()).expect("a canonical operation identity");
    assert_eq!(
        actual_operation,
        json!({"node": format!("ix://test/timed/Call/{operation}"), "package": "test/timed"})
    );
    let receiver = fsl_eval::simulation::model::reference_canonical_text(&world.reference("c"))
        .expect("the actual receiver has a canonical identity");
    assert_eq!(identity.receiver(), Some(receiver.as_str()));
    assert_eq!(identity.arguments(), arguments);
    assert!(record.exact_probabilistic.is_none());
    assert!(record.probabilistic_counterexample.is_none());
}

/// FR-204 remaining scope: free `send` and `tick` are both enabled now and
/// `tick` disables `send`. FR-204 read literally (a unit delay and one
/// weighted resolution) proves `<= 0.6` with maximum 1/2; ADR-026 SD-3 (the
/// scheduler picks each free delay) refutes it with maximum 1. The engine
/// refuses, naming the cause, and the checker does the same on a document it
/// is given.
#[trace("TC-2492", "FR-203-AC-17")]
#[test]
fn several_free_identities_enabled_now_are_refused_not_decided() {
    let world = |scheduler: &str| {
        retx_with(
            &[("send", &["late", "x"]), ("tick", &["retried"])],
            " and self.x >= 1 ms and not self.retried",
            true,
            "pre Tick using v on M::Call::tick { not self.late and not self.retried and self.x >= 1 ms }\n\
             post Ticked using v on M::Call::tick { self.retried = true }\n\
             workload Both on M { weight Call::send = 1; weight Call::tick = 1; }\n",
            &format!(
                "probabilistic W using ev on M over (c: M::Call) {scheduler} on origin \
                 {{ probability <= 0.9999 [ eventually[0 ms, 4 ms] holds(c.late) ] }}\n"
            ),
        )
    };
    let workload_world = world("under Both");
    let record = settle(&workload_world, "W");
    assert_not_stochastic(
        &workload_world,
        &record,
        "send",
        &[r#"{"type":"boolean","value":false}"#],
        "1",
    );
    // The checker, given a document of the same claim under the workload.
    let mut doc = document(&settle(&world("under every scheduler"), "W"));
    doc["objective"]["optimization"] = json!("workload-maximum");
    let workload = r#"{"ordinal":0,"package":"package","path":["probabilistic","workload",{"ordinal":0,"package":"test/timed","path":["model","object_type","ix://test/timed/Call"]},"Both","send*1,tick*1"]}"#;
    doc["identity"] = serde_json::from_str(&doc["identity"].to_string().replace(
        r#""scheduler","every""#,
        &format!(r#""scheduler",{workload}"#),
    ))
    .expect("identity JSON");
    let result = check(&world("under Both"), "W", &doc);
    assert!(
        matches!(
            result,
            Err(ProbabilityDocumentError::WorkloadFreeDelays(
                fsl_replay::WorkloadFreeDelayRefusal::ManyFreeEnabled
            ))
        ),
        "{result:?}"
    );
}

/// FR-204 remaining scope: the one free identity enabled now is disabled by
/// the unit delay, which FR-204's resolution and ADR-026 SD-3 read differently.
#[trace("TC-2492", "FR-203-AC-17")]
#[test]
fn a_free_identity_the_unit_delay_disables_is_refused_not_decided() {
    let world = retx_with(
        &[("send", &["late", "x"]), ("tick", &["retried"])],
        GUARD,
        true,
        "pre Tick using v on M::Call::tick { not self.late and not self.retried and self.x <= 0 ms }\n\
         post Ticked using v on M::Call::tick { self.retried = true }\n\
         workload Both on M { weight Call::send = 1; weight Call::tick = 1; }\n",
        "probabilistic W using ev on M over (c: M::Call) under Both on origin \
         { probability <= 0.6 [ eventually[0 ms, 4 ms] holds(c.retried) ] }\n",
    );
    let record = settle(&world, "W");
    assert_not_stochastic(&world, &record, "tick", &[], "0");
}

/// FR-204: one free identity that stays enabled through the unit delay is
/// still decided, by the minimum over its choices.
#[trace("TC-2492")]
#[test]
fn one_free_identity_that_stays_enabled_is_decided() {
    let world = retx_with(
        &[("send", &["late", "x"])],
        GUARD,
        true,
        "workload Both on M { weight Call::send = 1; }\n",
        &deadline("Free", "under Both", ">= 0.5"),
    );
    let record = settle(&world, "Free");
    assert!(proved_value_of(&record).is_some(), "{record:#?}");
    assert_eq!(spelling(&record), "workload-minimum");
    assert!(accepted(&world, "Free", &document(&record)));
}

// --- FR-924 (TC-2493) -------------------------------------------------------

fn toggling() -> World {
    retx_with(
        &[("send", &["late", "x"]), ("toggle", &["retried"])],
        GUARD,
        true,
        TOGGLE,
        &every_deadlines(),
    )
}

/// FR-924-AC-1: zero-time toggle components take their best exit.
#[trace("TC-2493", "FR-924-AC-1")]
#[trace("FSpec-TC-1820", "FSpec-FR-753-AC-1")]
#[test]
fn zero_time_components_take_their_best_exit() {
    let world = toggling();
    let record = settle(&world, "Deadline");
    assert_eq!(proved_value(&record), ratio(99, 100));
    assert!(accepted(&world, "Deadline", &document(&record)));
    assert_eq!(proved_value(&settle(&world, "Max")), ratio(9999, 10000));
}

/// FR-924-AC-2: the toggle-forever (Zeno) values are rejected.
#[trace("TC-2493", "FR-924-AC-2")]
#[trace("FSpec-TC-1820", "FSpec-FR-753-AC-2")]
#[test]
fn zeno_values_are_rejected() {
    let world = toggling();
    let record = settle_tampered(&world, "Deadline", set_interior_values(ratio(0, 1)));
    assert_eq!(
        rejected_item_rule(&record),
        CertificateRule::InequalityFails
    );
}

/// FR-924-AC-3: a retry cycle holds delays and is not collapsed.
#[trace("TC-2493", "FR-924-AC-3")]
#[trace("FSpec-TC-1820", "FSpec-FR-753-AC-3")]
#[test]
fn delay_cycles_are_not_collapsed() {
    let world = retx(
        GUARD,
        true,
        "",
        "probabilistic MeanLow using inf on M over (c: M::Call) under every scheduler on origin \
         { expected elapsed until holds(c.late) >= 1 ms }\n",
    );
    let record = settle(&world, "MeanLow");
    assert_eq!(proved_value(&record), ratio(10, 9));
    assert!(accepted(&world, "MeanLow", &document(&record)));
    let tampered = settle_tampered(&world, "MeanLow", |certificate| {
        for entry in &mut certificate.values {
            if entry.value == ratio(10, 9) {
                entry.value = ratio(1, 1);
            }
        }
    });
    assert_eq!(
        rejected_item_rule(&tampered),
        CertificateRule::InequalityFails
    );
}

/// FR-924-AC-4: a zero-time cycle every action leaves is no end component.
#[trace("TC-2493", "FR-924-AC-4")]
#[test]
fn zero_time_cycle_without_end_component_is_certified() {
    let world = retx("", false, "", &every_deadlines());
    let record = settle(&world, "Deadline");
    assert_eq!(proved_value(&record), ratio(1, 1));
    assert!(accepted(&world, "Deadline", &document(&record)));
}

/// A leaking zero-time cycle needs policy evaluation even with a finite
/// deadline. The timed expectation also needs a dense reward solve.
#[trace("TC-638", "FR-203-AC-28")]
#[test]
fn timed_dense_working_bytes_limit_settles_incomplete() {
    let deadline_world = retx(
        "",
        false,
        "",
        &deadline("Deadline", "under every scheduler", ">= 0.99"),
    );
    let mean_world = retx(
        STRICT,
        true,
        "",
        "probabilistic MeanTime using inf on M over (c: M::Call) under every scheduler on origin \
         { expected elapsed until holds(c.late) <= 3 ms }\n",
    );
    let engines = Engines::fsl().expect("the linked engines are admitted");
    for (world, claim) in [(&deadline_world, "Deadline"), (&mean_world, "MeanTime")] {
        let mut request = request(world, claim);
        request.limits.document.storage_bytes = 1;
        let analysis_request = request;
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
            crate::route::value_limits(),
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let records = analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            &crate::route::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        let terminal = records[0].terminal().unwrap_or_else(|| {
            panic!(
                "{claim} must settle incomplete: {:?}",
                records[0].settlement
            )
        });
        assert!(
            matches!(
                terminal.value(),
                TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                    if stop.setting == Some(ModelCheckLimit::CertificateMaxWorkingBytes.setting())
                        && stop.bound == Some(1)
            ),
            "{claim}"
        );
    }
}

/// Policy evaluation of the leaking zero-time cycle propagates its stop
/// through the finite-horizon adapter.
#[trace("TC-638", "FR-203-AC-28")]
#[test]
fn timed_deadline_solve_cancellation_settles_incomplete() {
    let world = retx(
        "",
        false,
        "",
        &deadline("Deadline", "under every scheduler", ">= 0.99"),
    );
    crate::prob_world::assert_exact_solve_cancelled(request(&world, "Deadline"));
}

/// Expected elapsed time uses the unbounded solver fallback too, and must
/// preserve its dense-elimination cancellation instead of turning it into an
/// engine failure.
#[trace("TC-638", "FR-203-AC-28")]
#[test]
fn timed_mean_solve_cancellation_settles_incomplete() {
    let world = retx(
        STRICT,
        true,
        "",
        "probabilistic MeanTime using inf on M over (c: M::Call) under every scheduler on origin \
         { expected elapsed until holds(c.late) <= 3 ms }\n",
    );
    crate::prob_world::assert_exact_solve_cancelled(request(&world, "MeanTime"));
}

/// FR-924-AC-5: a time-locked initial state is terminal.
#[trace("TC-2493", "FR-924-AC-5")]
#[trace("FSpec-TC-1820", "FSpec-FR-753-AC-6")]
#[test]
fn time_locked_state_is_certified_terminal() {
    let world = retx(
        GUARD,
        true,
        "delay M::Call::send ~ discrete { 5 ms: 1 };\nworkload One on M { weight Call::send = 1; }\n",
        &deadline("UnderMax", "under One", "<= 0.999"),
    );
    let record = settle(&world, "UnderMax");
    assert_eq!(proved_value(&record), ratio(0, 1));
    assert!(accepted(&world, "UnderMax", &document(&record)));
    let tampered = settle_tampered(&world, "UnderMax", |certificate| {
        for entry in &mut certificate.values {
            entry.value = ratio(1, 1);
        }
    });
    assert_eq!(
        rejected_item_rule(&tampered),
        CertificateRule::InequalityFails
    );
}

/// QSL-3468 (ADR-038 RL-7): an `always` window at a time-locked initial state
/// holds (value 1, FSpec FR-416 "How claims read a time-lock"); the checker,
/// reading the lock from its own enumeration, rejects a certificate that
/// gives it the `eventually` reading's value 0. Tagged to FR-924-AC-5, the
/// time-lock fixture; the `always` reading itself is a Behavior bullet with
/// no criterion of its own.
#[trace("TC-2493", "FR-924-AC-5")]
#[test]
fn time_locked_always_is_certified_one_and_a_forged_zero_is_rejected() {
    let world = retx(
        GUARD,
        true,
        "delay M::Call::send ~ discrete { 5 ms: 1 };\nworkload One on M { weight Call::send = 1; }\n",
        "probabilistic AlwaysAtLock using ev on M over (c: M::Call) under One on origin { \
         probability >= 0.999 [ always[0 ms, 4 ms] holds(not c.late) ] }\n",
    );
    let record = settle(&world, "AlwaysAtLock");
    assert_eq!(proved_value(&record), ratio(1, 1));
    assert!(accepted(&world, "AlwaysAtLock", &document(&record)));
    let forged = settle_tampered(&world, "AlwaysAtLock", |certificate| {
        for entry in &mut certificate.values {
            entry.value = ratio(0, 1);
        }
    });
    assert_eq!(
        rejected_item_rule(&forged),
        CertificateRule::InequalityFails
    );
}

// --- FR-877 (TC-2494) -------------------------------------------------------

fn quantiles() -> World {
    retx(
        GUARD,
        true,
        "",
        &[
            quantile("AtMostTwo", "0.5", "<= 2 ms"),
            quantile("AtMostOne", "0.5", "<= 1 ms"),
            quantile("AtLeastOne", "0.5", ">= 1 ms"),
            quantile("Tight", "0.9", ">= 2 ms"),
        ]
        .concat(),
    )
}

#[trace("FR-877-AC-1", "FR-877-AC-3", "FR-203-AC-27")]
#[test]
fn ordinary_elapsed_quantiles_retain_signed_root_values_without_certificate_bytes() {
    let world = quantiles();
    for (claim, expected) in [("AtMostTwo", ratio(2, 5)), ("AtLeastOne", ratio(-1, 2))] {
        let mut analysis_request = request(&world, claim);
        analysis_request.limits.document.bytes = 1;
        let record = settle_in_mode(analysis_request, EvidenceMode::Off);
        let terminal = record.terminal().expect("the elapsed quantile settles");
        let TerminalValue::Proved {
            basis: ProofBasis::ExactValue { value, entries, .. },
            certification: Certification::Uncertified,
        } = terminal.value().native_value()
        else {
            panic!("ordinary elapsed quantile {claim}: {terminal:?}");
        };
        assert_eq!(value.value(), &expected);
        assert_eq!(entries.len(), 1);
        assert!(terminal.exact_certificate_document().is_none());
    }
}

/// FR-877-AC-1: `<= 2 ms` is proved with the transform's minimum `2/5`.
#[trace("TC-2494", "FR-877-AC-1")]
#[trace("FSpec-TC-1820", "FSpec-FR-753-AC-4")]
#[test]
fn elapsed_quantile_at_most_is_certified() {
    let world = quantiles();
    let record = settle(&world, "AtMostTwo");
    assert!(matches!(
        record.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Proved { .. })
    ));
    let doc = document(&record);
    assert_eq!(doc["objective"]["timed"]["form"], "elapsed-quantile");
    assert_eq!(doc["objective"]["timed"]["route"], "digital");
    assert_eq!(proved_value(&record), ratio(2, 5));
    assert_eq!(doc["kind"], "exact");
    assert!(accepted(&world, "AtMostTwo", &doc));
}

/// FR-203-AC-27: an elapsed quantile keeps one checked value for every
/// admitted model initial state, and replay accepts the complete document.
#[trace("FR-203-AC-27")]
#[test]
fn elapsed_quantile_checks_every_initial_product_root() {
    let world =
        quantiles().with_initial_states(&[(0, false, false, false), (1, false, false, false)]);
    let record = settle(&world, "AtMostTwo");
    assert!(matches!(
        record.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Proved { .. })
    ));
    let doc = document(&record);
    assert!(accepted(&world, "AtMostTwo", &doc));

    let system = ModelSystem::new(world.request(), &mut crate::route::TestRoot::new().exec())
        .unwrap_or_else(|error| std::panic::panic_any(error));
    let initial_semantics = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_iter()
        .map(|state| {
            let bytes = system
                .state_key(
                    &state,
                    Default::default(),
                    &crate::route::TestRoot::new().exec(),
                )
                .unwrap_or_else(|error| std::panic::panic_any(error))
                .0;
            let value: Value = serde_json::from_slice(&bytes).expect("model key JSON");
            value["semantic"].clone()
        })
        .collect::<Vec<_>>();
    assert_eq!(initial_semantics.len(), 2);
    assert_ne!(initial_semantics[0], initial_semantics[1]);

    fn contains_json(root: &Value, wanted: &Value) -> bool {
        root == wanted
            || match root {
                Value::Array(values) => values.iter().any(|value| contains_json(value, wanted)),
                Value::Object(values) => values.values().any(|value| contains_json(value, wanted)),
                _ => false,
            }
    }

    let value_rows = doc["values"].as_array().expect("document value rows");
    let represented_model_keys = value_rows
        .iter()
        .map(|row| {
            let encoded = row["state"].as_str().expect("product key text");
            let bytes = URL_SAFE_NO_PAD.decode(encoded).expect("product key base64");
            let key: Value = serde_json::from_slice(&bytes).expect("product key JSON");
            key
        })
        .collect::<Vec<_>>();
    for initial in initial_semantics {
        assert!(
            represented_model_keys
                .iter()
                .any(|key| contains_json(key, &initial)),
            "elapsed document omitted initial semantic state: {initial}"
        );
    }
}

/// FR-877-AC-2 (certificate half): AC-1's item with its initial value set to
/// `1/2` is rejected `InequalityFails` by the checker's own enumeration.
#[trace("TC-2494", "FR-877-AC-2")]
#[test]
fn elapsed_quantile_altered_transform_value_is_rejected() {
    let world = quantiles();
    let tampered = settle_tampered(&world, "AtMostTwo", |certificate| {
        for entry in &mut certificate.values {
            if entry.value == ratio(2, 5) {
                entry.value = ratio(1, 2);
            }
        }
    });
    assert_eq!(
        rejected_item_rule(&tampered),
        CertificateRule::InequalityFails
    );
}

/// FR-877-AC-2: `<= 1 ms` is refuted.
#[trace("TC-2494", "FR-877-AC-2")]
#[trace("FSpec-TC-1820", "FSpec-FR-753-AC-4")]
#[test]
fn elapsed_quantile_at_most_refutes() {
    let world = quantiles();
    assert!(is_refuted(&settle(&world, "AtMostOne")));
}

#[trace("FR-877-AC-2", "FR-877-AC-4", "FR-877-AC-9", "FR-203-AC-42")]
#[test]
fn ordinary_elapsed_quantile_finite_witnesses_refute_both_bound_directions() {
    let world = quantiles();
    for claim in ["AtMostOne", "Tight"] {
        let mut analysis = request(&world, claim);
        analysis.limits.document.bytes = 1;
        let record = settle_in_mode(analysis, EvidenceMode::Off);
        assert!(is_refuted(&record), "{claim}: {record:#?}");
        assert!(record.terminal().unwrap().exact_certificate_document().is_none());
    }
}

#[trace("FR-203-AC-42", "FR-877-AC-9", "FR-877-AC-20")]
#[test]
fn ordinary_given_elapsed_quantile_refutes_with_zero_steps() {
    let world = retx(
        GUARD,
        true,
        TWO_DELAYS,
        "probabilistic Probe using ev on M over (c: M::Call) under every scheduler on origin \
         { quantile 0.5 of (elapsed from holds(true) until holds(c.late) within 4 ms) >= 1 ms }",
    )
    .with_initial_states(&[(0, false, true, false)]);
    let mut analysis = request(&world, "Probe");
    analysis.limits.document.bytes = 1;
    let ordinary = settle_in_mode(analysis, EvidenceMode::Off);
    assert!(is_refuted(&ordinary), "{ordinary:#?}");
    assert!(!ordinary.probabilistic_replay_completed());
    let finding = ordinary
        .native_probabilistic_witness()
        .expect("the initial measurement refutes the claim");
    assert!(matches!(finding.paths.as_slice(), [path] if path.steps.is_empty()));
    assert!(finding.scheduler.is_empty());
    assert!(finding.subsystem.is_none());
    assert!(ordinary
        .terminal()
        .unwrap()
        .exact_certificate_document()
        .is_none());

    let checked = settle(&world, "Probe");
    assert!(is_refuted(&checked), "{checked:#?}");
    let independent = checked
        .probabilistic_counterexample
        .as_ref()
        .expect("checked subsystem refutation");
    assert_eq!(independent.evidence().initial_key, finding.initial_key);
    assert_eq!(independent.evidence().binding, finding.binding);
    assert!(independent.evidence().subsystem.is_some());
}

/// FR-877-AC-3: `>= 1 ms` is proved by a region `upper` document of `-1/2`.
#[trace("TC-2494", "FR-877-AC-3")]
#[trace("FSpec-TC-1820", "FSpec-FR-753-AC-5")]
#[test]
fn elapsed_quantile_at_least_is_certified_over_regions() {
    let world = quantiles();
    let record = settle(&world, "AtLeastOne");
    assert!(matches!(
        record.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Proved { .. })
    ));
    let doc = document(&record);
    assert_eq!(doc["objective"]["timed"]["route"], "region");
    assert_eq!(doc["kind"], "upper");
    assert_eq!(proved_value(&record), ratio(-1, 2));
    assert!(accepted(&world, "AtLeastOne", &doc));
}

/// FR-877-AC-3 (certificate half): an `upper` document whose values are
/// lowered below the checker's own enumeration is rejected `InequalityFails`,
/// and one raised to a non-negative initial value misses the strict threshold.
#[trace("TC-2494")]
#[trace("FR-877-AC-3")]
#[test]
fn elapsed_quantile_altered_upper_value_is_rejected() {
    let world = quantiles();
    let lowered = settle_tampered(&world, "AtLeastOne", |certificate| {
        for entry in &mut certificate.values {
            if entry.value == ratio(-1, 2) {
                entry.value = ratio(-1, 1);
            }
        }
    });
    assert_eq!(
        rejected_item_rule(&lowered),
        CertificateRule::InequalityFails
    );
    let raised = settle_tampered(&world, "AtLeastOne", |certificate| {
        for entry in &mut certificate.values {
            if entry.value == ratio(-1, 2) {
                entry.value = ratio(1, 2);
            }
        }
    });
    assert_eq!(
        rejected_item_rule(&raised),
        CertificateRule::ThresholdMissed
    );
}

/// FR-877-AC-4: at a transform maximum of exactly 0 the tight search reaches
/// the activated initial state, so the claim is refuted, never proved.
#[trace("TC-2494", "FR-877-AC-4")]
#[test]
fn elapsed_quantile_tight_search_refutes() {
    let world = quantiles();
    let record = settle(&world, "Tight");
    assert!(is_refuted(&record), "{record:#?}");
    let mass = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the refutation carries its witness")
        .mass()
        .expect("replayed path-set mass")
        .fixture_copy();
    assert_eq!(mass, ratio(9, 10));
}

/// FR-877-AC-2: the refutation of `<= 1 ms` is a path set the checker prices
/// itself: every run exceeds 1 ms under the scheduler that delays the first
/// send, so the counted mass is 1.
#[trace("TC-2494", "FR-877-AC-2")]
#[test]
fn elapsed_quantile_at_most_refutation_carries_its_replayed_mass() {
    let world = quantiles();
    let record = settle(&world, "AtMostOne");
    assert!(is_refuted(&record), "{record:#?}");
    let mass = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the refutation carries its witness")
        .mass()
        .expect("replayed path-set mass")
        .fixture_copy();
    assert_eq!(mass, ratio(1, 1));
}

/// FR-877-AC-2, AC-4: a refutation is evidence only when the checker's own
/// replay of the elapsed product reproduces it, so a witness whose paths do
/// not end in a decided measure the refutation counts settles nothing, for the
/// digital `<=` claim and for the region `>=` claim.
#[trace("TC-2494", "FR-877-AC-2")]
#[trace("TC-2494", "FR-877-AC-4")]
#[test]
fn altered_elapsed_quantile_witness_is_not_refuted() {
    let world = quantiles();
    for claim in ["AtMostOne", "Tight"] {
        let record = settle_witness_tampered(&world, claim, |witness| {
            let initial = witness.initial_key.clone();
            for path in &mut witness.paths {
                path.steps.last_mut().expect("a step").post_key = initial.clone();
            }
        });
        assert!(!is_refuted(&record), "{claim}: {record:#?}");
        assert!(record.probabilistic_counterexample.is_none());
    }
}

/// FR-921-AC-2: a key whose cap of `x` is changed is malformed.
#[trace("TC-2490", "FR-921-AC-2", "FR-196-AC-9")]
#[test]
fn a_wrong_clock_cap_is_malformed() {
    let world = retx(GUARD, true, "", &every_deadlines());
    let doc = document(&settle(&world, "Deadline"));
    let mut changed = doc.clone();
    let mut lowered_caps = 0;
    for row in changed["values"].as_array_mut().expect("values") {
        let encoded = row["state"].as_str().expect("encoded ProductKey");
        let bytes = URL_SAFE_NO_PAD.decode(encoded).expect("base64 ProductKey");
        let mut key: Value = serde_json::from_slice(&bytes).expect("canonical ProductKey");
        let clocks = key[4][1][4].as_array_mut().expect("digital clocks");
        if let Some(clock) = clocks.iter_mut().find(|clock| clock[0][1] == "x") {
            // FR-196: the cap of `x` is 3; lower it to 2 in the encoded key.
            assert_eq!(clock[2], "3");
            clock[2] = json!("2");
            let bytes = serde_json::to_vec(&key).expect("canonical JSON bytes");
            row["state"] = json!(URL_SAFE_NO_PAD.encode(bytes));
            lowered_caps += 1;
        }
    }
    assert!(lowered_caps > 0, "the digital ProductKeys name clock x");
    assert_ne!(changed, doc, "the document names the cap of x");
    match check(&world, "Deadline", &changed) {
        Ok(ExactProbabilityCertificateCheck::Rejected(rejection)) => {
            assert_eq!(rejection.rule, ProbabilityCertificateRule::Malformed);
            assert_eq!(rejection.at, ProbabilityCertificateLocus::Member("values"));
        }
        other => panic!("expected Malformed at values, got {other:?}"),
    }
}

/// FR-196-AC-9: independently admitted digital keys retain the checked unit
/// and clock identity domains; changing either field refuses the row set.
#[trace("TC-2490", "FR-196-AC-9")]
#[test]
fn wrong_timed_unit_and_clock_node_domains_refuse_before_membership() {
    let world = retx_over(
        &["x", "a"],
        &[("send", &["late", "x", "a"])],
        " and self.x >= 1 ms and self.a >= 0 ms",
        true,
        TWO_DELAYS,
        &every_deadlines(),
    );
    let original = document(&settle(&world, "Deadline"));
    for name in [
        "unit domain",
        "clock node domain",
        "deadline node domain",
        "reordered clock vector",
    ] {
        let mut changed = original.clone();
        let mut touched = 0;
        for row in changed["values"].as_array_mut().expect("values") {
            let encoded = row["state"].as_str().expect("encoded ProductKey");
            let bytes = URL_SAFE_NO_PAD.decode(encoded).expect("base64 ProductKey");
            let mut key: Value = serde_json::from_slice(&bytes).expect("canonical ProductKey");
            let digital = key[4][1].as_array_mut().expect("digital model key");
            if name == "unit domain" {
                let unit = digital[2].as_array_mut().expect("unit identity");
                unit[0] = json!("foreign-unit-domain");
            } else if name == "clock node domain" {
                let clocks = digital[4].as_array_mut().expect("digital clocks");
                let Some(clock) = clocks.first_mut() else {
                    continue;
                };
                let identity = clock[0].as_array_mut().expect("clock identity");
                identity[0] = json!("foreign-clock-node-domain");
            } else if name == "deadline node domain" {
                let deadline = digital[5].as_array_mut().expect("deadline identity");
                deadline[0] = json!("foreign-deadline-domain");
            } else {
                let clocks = digital[4].as_array_mut().expect("digital clocks");
                assert!(clocks.len() >= 2, "the claim has two digital clocks");
                clocks.reverse();
            }
            row["state"] = json!(
                URL_SAFE_NO_PAD.encode(serde_json::to_vec(&key).expect("canonical ProductKey"))
            );
            touched += 1;
        }
        assert!(touched > 0, "the timed document retains {name}");
        let rows = changed["values"].as_array_mut().expect("values");
        rows.sort_by(|left, right| {
            URL_SAFE_NO_PAD
                .decode(left["state"].as_str().expect("left key"))
                .unwrap()
                .cmp(
                    &URL_SAFE_NO_PAD
                        .decode(right["state"].as_str().expect("right key"))
                        .unwrap(),
                )
        });
        fsl_replay::ProductKeyMembershipProbe::reset();
        let result = check(&world, "Deadline", &changed);
        if [
            "unit domain",
            "clock node domain",
            "deadline node domain",
            "reordered clock vector",
        ]
        .contains(&name)
        {
            assert!(
                matches!(result, Err(ProbabilityDocumentError::Malformed)),
                "the strict digital-key reader refuses the foreign {name}: {result:?}"
            );
        } else {
            match result {
                Ok(ExactProbabilityCertificateCheck::Rejected(rejection)) => {
                    assert_eq!(
                        rejection.rule,
                        ProbabilityCertificateRule::Malformed,
                        "{name}"
                    );
                    assert_eq!(
                        rejection.at,
                        ProbabilityCertificateLocus::Member("values"),
                        "{name}"
                    );
                }
                other => panic!("{name} must be refused at key admission: {other:?}"),
            }
        }
        assert_eq!(
            fsl_replay::ProductKeyMembershipProbe::checks(),
            0,
            "{name} refuses before certificate membership"
        );
    }
}

/// FR-924-AC-6 (FSpec FR-753-AC-7): on the region route the loop "reset `y`,
/// delay into `0 < frac(y) < frac(x)`, reset `y`" takes positive time but
/// `x` crosses no integer, so it is not progressive (Alur–Dill) and its Zeno
/// value 0 is rejected.
#[trace("TC-2493", "FR-924-AC-6")]
#[trace("FSpec-TC-1820", "FSpec-FR-753-AC-7")]
#[test]
fn reset_loop_zeno_values_are_rejected() {
    let world = retx_over(
        &["x", "y"],
        &[("send", &["late", "x"]), ("again", &["y"])],
        GUARD,
        true,
        "pre Again using v on M::Call::again { not self.late and self.y < 1 ms }\n\
         post Reset using v on M::Call::again { self.y = 0 ms }\n",
        &every_deadlines(),
    );
    let record = settle(&world, "Deadline");
    assert_eq!(proved_value(&record), ratio(99, 100));
    let doc = document(&record);
    assert_eq!(doc["objective"]["timed"]["route"], "region");
    assert!(
        accepted(&world, "Deadline", &doc),
        "{:?}",
        check(&world, "Deadline", &doc)
    );
    let tampered = settle_tampered(&world, "Deadline", set_interior_values(ratio(0, 1)));
    assert_eq!(
        rejected_item_rule(&tampered),
        CertificateRule::InequalityFails
    );
}

/// FR-924-AC-6 with no deadline clock in the key (the expected-elapsed route):
/// the reset loop is not progressive because `x` is never reset, crossed or
/// capped in it, so the value is still the best exit, 10/9, and a value read
/// off the Zeno loop is rejected.
#[trace("TC-2493", "FR-924-AC-6")]
#[test]
fn reset_loop_is_nonprogressive_without_a_deadline_clock() {
    let world = retx_over(
        &["x", "y"],
        &[("send", &["late", "x"]), ("again", &["y"])],
        GUARD,
        true,
        "pre Again using v on M::Call::again { not self.late and self.y < 1 ms }\n\
         post Reset using v on M::Call::again { self.y = 0 ms }\n",
        "probabilistic MeanLow using inf on M over (c: M::Call) under every scheduler on origin \
         { expected elapsed until holds(c.late) >= 1 ms }\n",
    );
    let record = settle(&world, "MeanLow");
    assert_eq!(proved_value(&record), ratio(10, 9));
    assert_eq!(document(&record)["objective"]["timed"]["route"], "region");
    assert!(accepted(&world, "MeanLow", &document(&record)));
    let tampered = settle_tampered(&world, "MeanLow", |certificate| {
        for entry in &mut certificate.values {
            entry.value = ratio(0, 1);
        }
    });
    assert!(proved_value_of(&tampered).is_none());
}

/// FR-922-AC-6: the same loop never resets `x`, so every pass reaches a new
/// exact valuation and the chain search's grid has no end. A bound the value
/// route fails (the least time is 10/9, under 2) is searched, and the search
/// stops at `exact_prob.max_iterations`, settling `incomplete` naming it.
#[trace("TC-2491", "FR-922-AC-6")]
#[test]
fn a_chain_search_over_an_endless_grid_stops_at_the_iteration_limit() {
    let world = retx_over(
        &["x", "y"],
        &[("send", &["late", "x"]), ("again", &["y"])],
        GUARD,
        true,
        "pre Again using v on M::Call::again { not self.late and self.y < 1 ms }\n\
         post Reset using v on M::Call::again { self.y = 0 ms }\n",
        "probabilistic MeanHigh using inf on M over (c: M::Call) under every scheduler on origin \
         { expected elapsed until holds(c.late) >= 2 ms }\n",
    );
    let record = settle_limited(&world, "MeanHigh", |limits| limits.max_iterations = 10_000);
    assert!(
        matches!(
            record.terminal().expect("a terminal record").value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.setting == Some(ModelCheckLimit::ExactProbMaxIterations.setting())
                    && stop.bound == Some(10_000)
        ),
        "{record:#?}"
    );
}

/// FR-923: a workload resolves a state by its weights, so an operation it
/// weighs at zero cannot be dropped from the checker's product. The engine
/// faults on a zero-weight race and retains no document for it, so the
/// document is the `every scheduler` one of the same model and claim name
/// with its optimization relabelled `workload`; the checker, given
/// the claim under the workload, must refuse the product as `Unsupported`
/// rather than check one without `tick`.
#[trace("TC-2492")]
#[test]
fn the_checker_refuses_a_workload_that_weighs_an_enabled_operation_at_zero() {
    let world = |scheduler: &str| {
        retx_with(
            &[("send", &["late", "x"]), ("tick", &["retried"])],
            GUARD,
            true,
            "delay M::Call::send ~ discrete { 2 ms: 1 };\n\
             pre Tick using v on M::Call::tick { not self.late and not self.retried and self.x >= 2 ms }\n\
             post Ticked using v on M::Call::tick { self.retried = true }\n\
             workload Both on M { weight Call::send = 1; weight Call::tick = 0; }\n",
            &format!(
                "probabilistic W using ev on M over (c: M::Call) {scheduler} on origin \
                 {{ probability <= 0.99 [ eventually[0 ms, 5 ms] holds(c.retried and c.late) ] }}\n"
            ),
        )
    };
    let mut doc = document(&settle(&world("under every scheduler"), "W"));
    doc["objective"]["optimization"] = json!("workload");
    // The claim identity names its scheduler, so it names the workload too.
    let workload = r#"{"ordinal":0,"package":"package","path":["probabilistic","workload",{"ordinal":0,"package":"test/timed","path":["model","object_type","ix://test/timed/Call"]},"Both","send*1,tick*0"]}"#;
    doc["identity"] = serde_json::from_str(&doc["identity"].to_string().replace(
        r#""scheduler","every""#,
        &format!(r#""scheduler",{workload}"#),
    ))
    .expect("identity JSON");
    let result = check(&world("under Both"), "W", &doc);
    assert!(
        matches!(result, Err(ProbabilityDocumentError::Unsupported)),
        "{result:?}"
    );
}

/// The exact value of a `proved` record, when it is one.
fn proved_value_of(record: &AnalyzeRecord) -> Option<Rational> {
    match record.terminal()?.value() {
        TerminalValue::Proved {
            basis: ProofBasis::ExactValue { value, .. },
            ..
        } => Some(value.value().fixture_copy()),
        _ => None,
    }
}

// --- QSL-2850: a limit or a cancel is never `not-yet-implemented` ----------

/// The record of `claim` with the exact-rational budget set to `bits`.
fn settle_with_rational_bits(world: &World, claim: &str, bits: u64) -> AnalyzeRecord {
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let mut request = request(world, claim);
    request.limits.max_rational_bits = bits;
    let analysis_request = request;
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item(
        RequestIndex::new(0),
        analysis_request,
        crate::route::value_limits(),
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    analyze_items(
        &engines,
        vec![item],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .unwrap_or_else(|error| std::panic::panic_any(error))
    .remove(0)
}

/// FR-203-AC-1: a timed deadline whose exact value outgrows
/// `max_rational_bits` settles `proved` with `ValueBounds` when the interval
/// clears the threshold. `Lax`'s value `99/100` is over `>= 0.98`, so its `lower`
/// document is the claim side and its `upper` document the counterpart, both in
/// FR-920's profile.
#[trace("TC-638", "FR-203-AC-1")]
#[test]
fn a_timed_deadline_past_the_rational_budget_proves_with_value_bounds() {
    let world = retx(
        GUARD,
        true,
        "",
        &deadline("Lax", "under every scheduler", ">= 0.98"),
    );
    let record = settle_with_rational_bits(&world, "Lax", 4);
    let terminal = record.terminal().expect("a terminal record");
    let TerminalValue::Proved {
        basis:
            ProofBasis::ValueBounds {
                lower,
                upper,
                method,
                entries,
                ..
            },
        certification: fsl_replay::Certification::Certified,
    } = terminal.value()
    else {
        panic!("a decided interval proves: {record:#?}");
    };
    assert_eq!(
        method,
        &fsl_replay::BoundsMethod::BackwardInduction { precision_bits: 64 }
    );
    let fsl_replay::ExactBound::Finite(upper) = upper else {
        panic!("complete product interval has a finite upper endpoint");
    };
    assert!(
        !fixture_less(&ratio(99, 100), lower.value())
            && !fixture_less(upper.value(), &ratio(99, 100))
    );
    assert!(fixture_less(&ratio(98, 100), lower.value()));
    assert_eq!(entries.len(), 1);
    let kind = |bytes: Option<&[u8]>| {
        let document: Value =
            serde_json::from_slice(bytes.expect("the record carries the document"))
                .expect("a JSON document");
        assert_eq!(
            document["objective"]["profile"],
            "filament.probability-objective/timed-product/v1"
        );
        document["kind"].as_str().expect("a kind").to_owned()
    };
    assert_eq!(kind(terminal.exact_certificate_document()), "lower");
    assert_eq!(kind(terminal.exact_counterpart_document()), "upper");
    // The documents replay under the request's own limits (4 rational bits),
    // with no scalar bound widened by hand.
    let request_limits = ExactProbLimits {
        max_rational_bits: 4,
        ..ExactProbLimits::default()
    };
    let identity = claim_identity(crate::claims::claim_ref(
        world.package.checker_record(),
        "Lax",
    ))
    .expect("an identity");
    let subject = world.checker();
    for (bytes, role) in [
        (
            terminal.exact_certificate_document(),
            fsl_replay::CertificateRole::Claim,
        ),
        (
            terminal.exact_counterpart_document(),
            fsl_replay::CertificateRole::Counterpart,
        ),
    ] {
        let checked = subject.check_document_as(
            world.package.checked().probabilistic_model().claims(),
            &identity,
            bytes.expect("the record carries the document"),
            role,
            fsl_replay::ProbabilityDocumentLimits::for_interval(&request_limits),
            crate::route::TestRoot::new().bounds().cancel(),
        );
        assert!(
            matches!(checked, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
            "{checked:?}"
        );
    }
}

/// FR-281 "Engine refusals" and FR-202: `Bounds` intervals "SHALL NOT become a
/// bounded refutation", so a timed claim whose interval refutes it settles
/// `incomplete` naming `max_rational_bits`, not `unsupported`/`not-yet-implemented`.
#[trace("TC-2489", "FR-281-AC-6")]
#[test]
fn a_timed_deadline_past_the_rational_budget_settles_incomplete_naming_the_limit() {
    let world = retx(GUARD, true, "", &every_deadlines());
    let record = settle_with_rational_bits(&world, "Strict", 4);
    assert!(
        matches!(
            record.terminal().expect("a terminal record").value(),
            TerminalValue::Incomplete(fsl_replay::IncompleteCause::Stopped { stop })
                if stop.setting == Some(fsl_replay::ModelCheckLimit::ExactProbMaxRationalBits.setting())
                    && stop.bound == Some(4)
        ),
        "{record:#?}"
    );
}

/// FR-281 "Engine refusals": a timed bound that equals the exact value stays
/// inside the interval at every precision, which is `incomplete` with the
/// precision budget, not `unsupported`/`not-yet-implemented`.
#[trace("TC-2489", "FR-281-AC-6")]
#[test]
fn a_timed_deadline_at_its_exact_value_past_the_rational_budget_settles_precision_budget() {
    let world = retx(GUARD, true, "", &every_deadlines());
    let record = settle_with_rational_bits(&world, "Deadline", 4);
    assert!(
        matches!(
            record.terminal().expect("a terminal record").value(),
            TerminalValue::Incomplete(fsl_replay::IncompleteCause::PrecisionBudget { .. })
        ),
        "{record:#?}"
    );
}

/// FR-281 "Engine refusals": cancelling a timed refutation settles
/// `incomplete` with the cancel's source, never a verdict and never
/// `unsupported`/`not-yet-implemented`.
#[trace("TC-2492", "FR-281-AC-6")]
#[test]
fn a_cancelled_timed_refutation_settles_incomplete_with_the_cancel_source() {
    let world = retx(GUARD, true, TWO_DELAYS, &every_deadlines());
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let run = |cancel: &Cancel| {
        let analysis_request = request(&world, "Strict");
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
            crate::route::value_limits(),
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &engines,
            vec![item],
            cancel,
            &crate::route::TestRoot::with_cancel(&cancel).exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .remove(0)
    };
    assert!(
        is_refuted(&run(&Cancel::new())),
        "the positive control refutes"
    );
    let cause = filament_exact::CancelCause::Requested;
    let cancelled = Cancel::new();
    cancelled.cancel(cause);
    let fixture = FixtureContext::new().with_cancel(cancelled);
    match run(fixture.bounds().cancel())
        .terminal()
        .expect("a terminal record")
        .value()
    {
        TerminalValue::Incomplete(fsl_replay::IncompleteCause::Stopped { stop }) => {
            assert_eq!(
                stop.cause,
                fsl_foundation::stop_record::StopCause::Cancelled
            );
        }
        other => panic!("a cancelled run settled {other:?}"),
    }
}

/// FR-281 "Engine refusals": a document-storage budget that stops a timed
/// refutation's replay is `incomplete`, at every size, never
/// `unsupported`/`not-yet-implemented` and never a fault.
#[trace("TC-2492", "FR-281-AC-6")]
#[test]
fn a_timed_refutation_settles_refuted_or_incomplete_at_every_storage_budget() {
    let world = retx(GUARD, true, TWO_DELAYS, &every_deadlines());
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let mut stopped = 0_u32;
    for bytes in [0_u64, 1, 16, 64, 256, 1024, 4096, 16_384, 65_536, 1 << 20] {
        let mut request = request(&world, "Strict");
        request.limits.document.storage_bytes = bytes;
        let analysis_request = request;
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
            crate::route::value_limits(),
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let record = analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            &crate::route::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .remove(0);
        let value = record.terminal().expect("a terminal record").value();
        assert!(
            matches!(value, TerminalValue::Refuted | TerminalValue::Incomplete(_)),
            "storage {bytes}: {record:#?}"
        );
        stopped += u32::from(matches!(value, TerminalValue::Incomplete(_)));
    }
    assert!(stopped > 0, "some storage budget must stop the replay");
}

// --- FR-204: several given delays racing under a workload ------------------

/// `Call` with the clock `x` and the operations `A` (phase 1), `B` (phase 2,
/// `late`) and `C` (phase 3), each enabled only at phase 0, so the identity
/// that fires first decides the run. `A` and `B` take the given delays
/// `a_delay` and `b_delay`; `C` takes `c_delay`, or, with no delay, is free
/// from `x >= 1 ms`. The workload `Mix` weights the three by `weights`; the
/// claims are `claims`.
fn given_races(
    a_delay: &str,
    b_delay: &str,
    c_delay: Option<&str>,
    weights: [u32; 3],
    claims: &str,
) -> World {
    let operation = |name: &str, guard: &str, post: &str| {
        format!(
            "pre G{name} using v on M::Call::{name} {{ {guard} }}\n\
             post P{name} using v on M::Call::{name} {{ {post} }}\n"
        )
    };
    let c_guard = if c_delay.is_some() {
        "self.phase = 0"
    } else {
        "self.phase = 0 and self.x >= 1 ms"
    };
    let c_declaration = c_delay.map_or_else(String::new, |delay| {
        format!("delay M::Call::C ~ discrete {{ {delay} }};\n")
    });
    let document = timed_world::document(
        &["x"],
        &[
            ("A", &["phase"]),
            ("B", &["phase", "late"]),
            ("C", &["phase"]),
        ],
    );
    let [a, b, c] = weights;
    timed_world::world(
        &document,
        PROFILES,
        &format!(
            "{}{}{}{}\
             time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 3 ms }}\n\
             delay M::Call::A ~ discrete {{ {a_delay} }};\n\
             delay M::Call::B ~ discrete {{ {b_delay} }};\n\
             {c_declaration}\
             workload Mix on M {{ weight Call::A = {a}; weight Call::B = {b}; weight Call::C = {c}; }}\n\
             {claims}",
            timed_world::DENSE,
            operation("A", "self.phase = 0", "self.phase = 1"),
            operation("B", "self.phase = 0", "self.phase = 2 and self.late = true"),
            operation("C", c_guard, "self.phase = 3"),
        ),
    )
}

/// One claim `name` under `Mix` that `late` (`B` fired) holds by 2 ms.
fn late_by_two(name: &str, bound: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) under Mix on origin \
         {{ probability {bound} [ eventually[0 ms, 2 ms] holds(c.late) ] }}\n"
    )
}

/// `A` is drawn 1 ms with 1/4 and 2 ms with 3/4, `B` always 1 ms, `C` 1 ms or
/// 2 ms with 1/2 each, under the weights `A` 1, `B` 3, `C` 2.
fn three_given(weights: [u32; 3], bound: &str) -> World {
    given_races(
        "1 ms: 1, 2 ms: 3",
        "1 ms: 1",
        Some("1 ms: 1, 2 ms: 1"),
        weights,
        &late_by_two("Late", bound),
    )
}

/// The least draw is always 1 ms (`B`'s), so `B` fires first when it is
/// the only racer at 1 ms (3/8), or wins the weighted tie against `A` (1/8,
/// 3 of 4), against `C` (3/8, 3 of 5) or against both (1/8, 3 of 6):
/// `3/8 + 3/32 + 9/40 + 1/16 = 121/160`.
#[test]
fn three_tied_given_racers_resolve_by_unequal_weights() {
    let world = three_given([1, 3, 2], ">= 0.75625");
    let record = settle(&world, "Late");
    assert_eq!(proved_value(&record), ratio(121, 160));
    assert_eq!(spelling(&record), "workload-minimum");
    assert!(accepted(&world, "Late", &document(&record)));
}

/// The same race under the weights `A` 3, `B` 1, `C` 2 is `53/96`
/// (`3/8 + 1/32 + 1/8 + 1/48`), so a checker that ignored the weights, or
/// read them in another order, could not accept both documents.
#[test]
fn the_tie_weights_change_the_checked_value() {
    let world = three_given([3, 1, 2], ">= 0.5");
    let record = settle(&world, "Late");
    assert_eq!(proved_value(&record), ratio(53, 96));
    assert!(accepted(&world, "Late", &document(&record)));
}

/// A certificate whose rows were computed under other weights is refused:
/// the checker rebuilds the race with the claim's own weights.
#[test]
fn a_certificate_of_other_tie_weights_is_refused() {
    let world = three_given([1, 3, 2], ">= 0.5");
    let own = document(&settle(&world, "Late"));
    let other = document(&settle(&three_given([3, 1, 2], ">= 0.5"), "Late"));
    let states = |doc: &Value| -> Vec<Value> {
        doc["values"]
            .as_array()
            .expect("rows")
            .iter()
            .map(|row| row["state"].clone())
            .collect()
    };
    assert_eq!(states(&own), states(&other), "the same product states");
    let mut forged = own.clone();
    forged["values"] = other["values"].clone();
    assert_ne!(forged, own);
    assert!(accepted(&world, "Late", &own));
    assert_eq!(
        rejected_rule(&world, "Late", &forged),
        ProbabilityCertificateRule::InequalityFails
    );

    let record = settle_tampered(&world, "Late", |certificate| {
        for entry in &mut certificate.values {
            if entry.value == ratio(121, 160) {
                entry.value = ratio(53, 96);
            }
        }
    });
    assert_eq!(
        rejected_item_rule(&record),
        CertificateRule::InequalityFails
    );
}

/// Two given racers and one free: the scheduler picks `C`'s delay after the
/// draw. With `A` and `B` each 1 ms or 2 ms (1/4 per row) and the weights 1,
/// 3, 2, a row's best and worst value of `B` firing first are `(1,1)` 3/4 and
/// 1/2, `(1,2)` 0 and 0, `(2,1)` 1 and 3/5, `(2,2)` 3/4 and 0, so the maximum
/// is `5/8` and the minimum `11/40`.
#[trace("FR-920-AC-4")]
#[test]
fn two_given_racers_and_a_free_one_decide_on_their_extrema() {
    let claims = format!(
        "{}{}",
        late_by_two("AtMostMax", "<= 0.625"),
        late_by_two("AtLeastMin", ">= 0.275"),
    );
    let world = given_races(
        "1 ms: 1, 2 ms: 1",
        "1 ms: 1, 2 ms: 1",
        None,
        [1, 3, 2],
        &claims,
    );
    let most = settle(&world, "AtMostMax");
    assert_eq!(proved_value(&most), ratio(5, 8));
    assert_eq!(spelling(&most), "workload-maximum");
    let checked = check_in_timed_scope(&world, "AtMostMax", &document(&most));
    assert!(
        matches!(checked, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "{checked:?}"
    );
    let least = settle(&world, "AtLeastMin");
    assert_eq!(proved_value(&least), ratio(11, 40));
    assert_eq!(spelling(&least), "workload-minimum");
    let checked = check_in_timed_scope(&world, "AtLeastMin", &document(&least));
    assert!(
        matches!(checked, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "{checked:?}"
    );
    let mut forged = document(&most);
    forged["values"] = document(&least)["values"].clone();
    let checked = check_in_timed_scope(&world, "AtMostMax", &forged);
    assert!(
        matches!(
            checked,
            Ok(ExactProbabilityCertificateCheck::Rejected(ref rejection))
                if rejection.rule == ProbabilityCertificateRule::InequalityFails
        ),
        "{checked:?}"
    );
}

/// A product of given draws above the edge limit is refused before any draw
/// vector is built, with the limit error the `FreeDelays` listing gives: the
/// first state's four draw vectors against a limit of three.
#[test]
fn a_given_draw_product_over_the_edge_limit_is_refused() {
    let world = three_given([1, 3, 2], ">= 0.75625");
    let doc = document(&settle(&world, "Late"));
    let identity = claim_identity(crate::claims::claim_ref(
        world.package.checker_record(),
        "Late",
    ))
    .expect("an identity");
    let refused = world.checker().check_document(
        world.package.checked().probabilistic_model().claims(),
        &identity,
        &serde_json::to_vec(&doc).expect("serializes"),
        fsl_replay::ProbabilityDocumentLimits {
            edges: 3,
            ..limits()
        },
        crate::route::TestRoot::new().bounds().cancel(),
    );
    match refused {
        Err(ProbabilityDocumentError::Stopped(ref record))
            if record.cause == fsl_foundation::stop_record::StopCause::SearchLimit
                && record.setting == Some("exact_prob.max_transitions")
                && record.bound == Some(3)
                && record.position
                    == Some(fsl_foundation::stop_record::RoutePosition {
                        kind: "edge",
                        index: 3,
                    })
                && record.needed.as_ref().is_some_and(|needed| {
                    needed.unit == fsl_foundation::stop_record::StopUnit::Count
                        && needed.amount == filament_exact::Needed::Exact(4)
                }) => {}
        other => panic!("expected the edge limit at 4 against 3, got {other:?}"),
    }
}

// --- FR-922 region limits (TC-2491, FR-255) ---------------------------------

fn settle_limited(world: &World, claim: &str, set: impl Fn(&mut ExactProbLimits)) -> AnalyzeRecord {
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let mut request = request(world, claim);
    set(&mut request.limits);
    let analysis_request = request;
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item(
        RequestIndex::new(0),
        analysis_request,
        crate::route::value_limits(),
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    analyze_items(
        &engines,
        vec![item],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .unwrap_or_else(|error| std::panic::panic_any(error))
    .remove(0)
}

/// The resident set of this process, in bytes, as the kernel reports it.
fn resident_bytes() -> u64 {
    std::fs::read_to_string("/proc/self/statm")
        .ok()
        .and_then(|text| text.split_whitespace().nth(1)?.parse::<u64>().ok())
        .map_or(0, |pages| pages * 4096)
}

/// FR-922-AC-8: a region subject over a region limit settles `incomplete`,
/// `LimitReached` naming the setting; at the smallest bound that admits it the
/// strict guard still proves `99/100`. The line printed at the bound is the
/// measured cost the PR body records.
#[trace("TC-2491", "FR-922-AC-8")]
#[test]
fn a_region_subject_over_a_region_limit_settles_limit_reached_naming_the_setting() {
    use fsl_replay::ModelCheckLimit as Limit;
    let world = retx(STRICT, true, "", &every_deadlines());
    type LimitSetter = fn(&mut ExactProbLimits, u64);
    let rows: [(Limit, LimitSetter); 3] = [
        (Limit::ExactProbMaxClocks, |limits, bound| {
            limits.max_clocks = bound;
        }),
        (Limit::ExactProbMaxClockScale, |limits, bound| {
            limits.max_clock_scale = bound;
        }),
        (Limit::ExactProbMaxClockCap, |limits, bound| {
            limits.max_clock_cap = bound;
        }),
    ];
    for (limit, set) in rows {
        // The smallest bound that admits the subject.
        let admitted = (0..=64_u64)
            .find(|bound| {
                matches!(
                    settle_limited(&world, "Deadline", |limits| set(limits, *bound))
                        .terminal()
                        .map(|terminal| terminal.value()),
                    Some(TerminalValue::Proved { .. })
                )
            })
            .unwrap_or_else(|| panic!("{limit:?}: no bound up to 64 admits the subject"));
        let before = resident_bytes();
        let started = std::time::Instant::now();
        let record = settle_limited(&world, "Deadline", |limits| set(limits, admitted));
        let elapsed = started.elapsed();
        assert_eq!(
            proved_value(&record),
            ratio(99, 100),
            "{limit:?} at {admitted}"
        );
        let bytes = record
            .terminal()
            .and_then(|terminal| terminal.exact_certificate_document())
            .map_or(0, <[u8]>::len);
        eprintln!(
            "region-limit {limit:?}: at the bound {admitted}, {elapsed:?}, certificate {bytes} bytes, \
             resident set grew {} bytes",
            resident_bytes().saturating_sub(before)
        );
        if admitted > 0 {
            let refused = settle_limited(&world, "Deadline", |limits| set(limits, admitted - 1));
            assert!(
                matches!(
                    refused.terminal().expect("a terminal record").value(),
                    TerminalValue::Incomplete(fsl_replay::IncompleteCause::Stopped { stop })
                        if stop.setting == Some(limit.setting()) && stop.bound == Some(admitted - 1)
                ),
                "{limit:?} one below {admitted}: {refused:#?}"
            );
        }
    }
}

/// FR-922-AC-8: a model whose largest constant sits AT `max_clock_cap` (and,
/// in the twin, whose LCD scale sits AT `max_clock_scale`) builds; one tick
/// over settles `LimitReached`. Heavy: run on its own under a memory cap, with
/// `--ignored --nocapture`; the printed line is the measured cost the PR body
/// records.
fn at_the_bound(label: &str, bound: &str, set: impl Fn(&mut ExactProbLimits)) {
    let world = retx_over_named_bound(
        "Call",
        &["x"],
        &[("send", &["late", "x"])],
        STRICT,
        true,
        "",
        &every_deadlines(),
        bound,
    );
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let mut request = request(&world, "Deadline");
    set(&mut request.limits);
    let started = std::time::Instant::now();
    let analysis_request = request;
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = analyze_items(
        &engines,
        vec![exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
            crate::route::value_limits(),
        )],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .unwrap_or_else(|error| std::panic::panic_any(error))
    .remove(0);
    let elapsed = started.elapsed();
    let kind = match record.terminal().map(|terminal| terminal.value()) {
        Some(TerminalValue::Proved { .. }) => "proved".to_owned(),
        other => format!("{other:?}"),
    };
    let bytes = record
        .terminal()
        .and_then(|terminal| terminal.exact_certificate_document())
        .map_or(0, <[u8]>::len);
    let peak_kib = std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|text| {
            text.lines()
                .find(|line| line.starts_with("VmHWM:"))?
                .split_whitespace()
                .nth(1)?
                .parse::<u64>()
                .ok()
        })
        .unwrap_or(0);
    eprintln!(
        "at-the-bound {label}: {kind}, {elapsed:?}, certificate {bytes} bytes, peak resident {peak_kib} KiB"
    );
    assert_eq!(kind, "proved", "{label}: {record:#?}");
}

#[trace("TC-2491", "FR-922-AC-8")]
#[test]
#[ignore = "QSL-3495: heavy: builds a model at the 1048576-tick clock cap; run alone under a memory cap"]
fn a_region_subject_at_the_clock_cap_builds() {
    at_the_bound("max_clock_cap=1048576", "1048576 ms", |limits| {
        limits.max_clock_cap = 1_048_576;
    });
}

#[trace("TC-2491", "FR-922-AC-8")]
#[test]
#[ignore = "QSL-3495: heavy: builds a model at the 1048576 clock scale; run alone under a memory cap"]
fn a_region_subject_at_the_clock_scale_builds() {
    at_the_bound(
        "max_clock_scale=1048576",
        "0.00000095367431640625 ms",
        |limits| {
            limits.max_clock_scale = 1_048_576;
        },
    );
}

// --- FR-204 "The every-scheduler race" (TC-639) -----------------------------

/// FR-204-AC-29's race world: TC-709's `Send` (`send` 0 to 1 given 2 ms,
/// `reply` 1 to 2) with `reply` given `{1 ms: 1, 3 ms: 1}` and `retry`
/// (1 to 1) given `{2 ms: 1}`, no clock, `claims` appended.
fn race_world(claims: &str) -> World {
    let body = format!(
        "{}\
         pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
         post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
         delay M::Call::send ~ discrete {{ 2 ms: 1 }};\n\
         pre Reply using v on M::Call::reply {{ self.phase = 1 }}\n\
         post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
         delay M::Call::reply ~ discrete {{ 1 ms: 1, 3 ms: 1 }};\n\
         pre Retry using v on M::Call::retry {{ self.phase = 1 }}\n\
         post Retried using v on M::Call::retry {{ self.phase = 1 }}\n\
         delay M::Call::retry ~ discrete {{ 2 ms: 1 }};\n\
         {claims}",
        timed_world::DENSE,
    );
    timed_world::world(
        &timed_world::document(
            &[],
            &[
                ("send", &["phase"]),
                ("reply", &["phase"]),
                ("retry", &["phase"]),
            ],
        ),
        PROFILES,
        &body,
    )
}

fn race_claim(name: &str, bound: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) under every scheduler on origin \
         {{ probability {bound} [ eventually[0 ms, 5 ms] holds(c.phase = 2) ] }}\n"
    )
}

/// FR-204-AC-29, by hand from "The every-scheduler race": `send` alone
/// races at stamp 0 and lands at 2 ms. There `reply` (1 or 3 ms, 1/2 each)
/// races `retry` (2 ms); the draws never tie (1 < 2 < 3), so the state has one
/// race choice whose two edges carry 1/2 each. `reply` drawing 1 fires at
/// 3 ms <= 5 ms, `phase = 2`: accepted, 1/2. Otherwise `retry` wins alone at
/// 4 ms, back to `phase = 1`, and the race is drawn again: `reply` drawing 1
/// fires at 5 ms <= 5 ms (1/4 in all); `retry` winning again takes the clock
/// to 6 ms, past the window (1/4). So the value is 1/2 + 1/4 = 3/4 under every
/// scheduler, with no choice left to the scheduler: `>= 0.5` is proved with
/// 3/4 and `>= 0.8` is refuted (the rejecting mass 1/4 exceeds 1 - 0.8).
#[trace("TC-639", "FR-204-AC-29")]
#[test]
fn an_every_scheduler_race_without_ties_is_one_choice() {
    let world = race_world(&format!(
        "{}{}",
        race_claim("Race", ">= 0.5"),
        race_claim("RaceHigh", ">= 0.8")
    ));
    let root = crate::route::TestRoot::new();
    let race_request = request(&world, "Race");
    let item = ItemExec::new(root.exec(), race_request.limits.max_state_edge_visits);
    let built = match fsl_analyze::exact_probabilistic::build_product(
        race_request,
        &item,
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    ) {
        Ok(fsl_analyze::exact_probabilistic::ProbBuild::Built(product)) => product,
        other => panic!("expected a product, got {other:?}"),
    };
    // Every state's edges that share a label sum to one: one choice per label.
    let mut mass: std::collections::BTreeMap<(usize, String), Rational> =
        std::collections::BTreeMap::new();
    for edge in &built.edges {
        let total = mass
            .entry((edge.from.index(), format!("{:?}", edge.choice)))
            .or_insert_with(|| ratio(0, 1));
        *total = fixture_add(total, &edge.probability);
    }
    for (choice, total) in &mass {
        assert_eq!(*total, ratio(1, 1), "{choice:?}");
    }
    // The two race states (stamps 2 ms and 4 ms) each have one choice of
    // two edges.
    let two_edged = mass
        .keys()
        .filter(|(from, _)| {
            built
                .edges
                .iter()
                .filter(|edge| edge.from.index() == *from)
                .count()
                == 2
        })
        .count();
    assert_eq!(two_edged, 2, "{mass:?}");

    let record = settle(&world, "Race");
    assert_eq!(proved_value(&record), ratio(3, 4));
    let doc = document(&record);
    assert_eq!(doc["objective"]["optimization"], "minimum");
    assert!(accepted(&world, "Race", &doc));

    // The minimum, which `>= 0.8` reads, is the same 3/4 on the producer's
    // product; the replayed path set is the two lone `retry` wins, one path
    // of mass 1/2 * 1/2 = 1/4 > 1 - 0.8.
    let high_request = request(&world, "RaceHigh");
    let high_item = ItemExec::new(root.exec(), high_request.limits.max_state_edge_visits);
    let high = match fsl_analyze::exact_probabilistic::build_product(
        high_request,
        &high_item,
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    ) {
        Ok(fsl_analyze::exact_probabilistic::ProbBuild::Built(product)) => product,
        other => panic!("expected a product, got {other:?}"),
    };
    let solved = fsl_analyze::exact_probabilistic::decide_bounded_event(
        &high,
        &filament_checked::model::probabilistic::Bound::AtLeast(ratio(4, 5)),
        &ExactProbLimits::default(),
        &high_item,
    )
    .unwrap_or_else(|error| std::panic::panic_any(error));
    let fsl_analyze::exact_probabilistic::FhResult::Exact { values, .. } = solved else {
        panic!("an exact value: {solved:?}");
    };
    assert_eq!(values[high.initial[0].2.index()].as_ref(), &ratio(3, 4));
    let refuted = settle(&world, "RaceHigh");
    assert!(is_refuted(&refuted), "{refuted:#?}");
    let counterexample = refuted
        .probabilistic_counterexample
        .as_ref()
        .expect("the refutation carries its replayed witness");
    assert_eq!(
        counterexample.mass().expect("replayed path-set mass"),
        &ratio(1, 4)
    );
    assert_eq!(counterexample.evidence().paths.len(), 1);
}

/// FR-204-AC-29's refuting path is two lone `retry` wins. A race's one choice
/// is named by a representative identity (`reply`), so each witness step must
/// name the operation its edge ran: `send` at 2 ms, `retry` at 4 ms, and then
/// only the delay that leaves the 5 ms window, which runs nothing and records
/// no operation.
#[trace("TC-639", "FR-204-AC-29")]
#[test]
fn a_race_witness_names_the_winner_and_a_delay_edge_records_no_operation() {
    let world = race_world(&race_claim("RaceHigh", ">= 0.8"));
    let refuted = settle(&world, "RaceHigh");
    assert!(is_refuted(&refuted), "{refuted:#?}");
    let counterexample = refuted
        .probabilistic_counterexample
        .as_ref()
        .expect("the refutation carries its replayed witness");
    let [path] = counterexample.evidence().paths.as_slice() else {
        panic!("one path");
    };
    let steps: Vec<(Option<&str>, bool)> = path
        .steps
        .iter()
        .map(|step| {
            let operation = step.action.as_ref().map(|action| {
                let name = action.operation.as_str();
                ["send", "reply", "retry"]
                    .into_iter()
                    .find(|known| name.contains(&format!("Call/{known}")))
                    .expect("an operation of the race world")
            });
            (operation, step.transition.is_some())
        })
        .collect();
    assert_eq!(
        steps,
        [(Some("send"), true), (Some("retry"), true), (None, false)]
    );
}

// --- FR-204 "Ties under every scheduler" (TC-639) ---------------------------

/// FR-204-AC-35's fixture T for deadline claims: TC-709's `Send` with
/// `send` (0 to 1) given `{2 ms: 1, 7 ms: 1}`, and `reply` (1 to 2) and
/// `retry` (pre `phase = 1`, sets `retried`) both given 0 ms, so they tie
/// where `send` landed; with `mark`, also `mark` (pre `phase = 1`, sets
/// `inflight`) given 0 ms, a tie of three. A `send` at 7 ms lands past every
/// claim's 5 ms window, which then rejects, so each claim's values are half
/// the values of the tie at 2 ms.
fn tie_world(mark: bool, claims: &str) -> World {
    tie_world_guarded(mark, "", claims)
}

/// [`tie_world`] with a clock `x` and `guard` appended to `send`'s pre.
fn tie_world_guarded(mark: bool, guard: &str, claims: &str) -> World {
    let mark_text = if mark {
        "pre Mark using v on M::Call::mark { self.phase = 1 }\n\
         post Marked using v on M::Call::mark { self.inflight = true }\n\
         delay M::Call::mark ~ discrete { 0 ms: 1 };\n"
    } else {
        ""
    };
    let body = format!(
        "{}\
         pre Send using v on M::Call::send {{ self.phase = 0{guard} }}\n\
         post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
         delay M::Call::send ~ discrete {{ 2 ms: 1, 7 ms: 1 }};\n\
         pre Reply using v on M::Call::reply {{ self.phase = 1 }}\n\
         post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
         delay M::Call::reply ~ discrete {{ 0 ms: 1 }};\n\
         pre Retry using v on M::Call::retry {{ self.phase = 1 }}\n\
         post Retried using v on M::Call::retry {{ self.retried = true }}\n\
         delay M::Call::retry ~ discrete {{ 0 ms: 1 }};\n\
         {mark_text}{claims}",
        timed_world::DENSE,
    );
    let mut operations: Vec<(&str, &[&str])> = vec![
        ("send", &["phase"]),
        ("reply", &["phase"]),
        ("retry", &["retried"]),
    ];
    if mark {
        operations.push(("mark", &["inflight"]));
    }
    let clocks: &[&str] = if guard.is_empty() { &[] } else { &["x"] };
    timed_world::world(&timed_world::document(clocks, &operations), PROFILES, &body)
}

fn tie_claim(name: &str, bound: &str, predicate: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) under every scheduler on origin \
         {{ probability {bound} [ eventually[0 ms, 5 ms] holds({predicate}) ] }}\n"
    )
}

/// The decoded product keys of a document's rows.
fn document_keys(document: &Value) -> Vec<Value> {
    document["values"]
        .as_array()
        .expect("value rows")
        .iter()
        .map(|row| {
            let bytes = URL_SAFE_NO_PAD
                .decode(row["state"].as_str().expect("an encoded key"))
                .expect("a base64 key");
            serde_json::from_slice(&bytes).expect("a canonical key")
        })
        .collect()
}

/// FR-204-AC-35, by hand from "Ties under every
/// scheduler": with probability 1/2 `send` lands at 7 ms, past the 5 ms
/// window, and every claim below fails. Otherwise it lands at 2 ms, where
/// `reply` and `retry` both draw 0 ms and tie. The delay (0) is taken once,
/// to the tie decision state that names both. Picking `reply` first gives
/// `phase = 2`, which disables `retry` (pre `phase = 1`), so no tied identity
/// is left and `retried` never holds. Picking `retry` first gives a position
/// with `retried` true, a tie decision state naming `reply` alone, and then
/// `reply`. So `eventually[0, 5] holds(c.phase = 2)` has value 1/2 on both
/// orders (`>= 0.4` proved at the minimum 1/2), and `eventually[0, 5]
/// holds(c.retried)` has minimum 0 and maximum 1/2: `>= 0.4` is refuted on
/// the minimum, `<= 0.6` is proved at the maximum 1/2 (the checker's maximum
/// at the decision state must take `retry`), and `<= 0.4` is refuted on the
/// maximum. Each proof's document holds rows for the decision states, each
/// with `pending` `["tied", ...]`.
#[trace("TC-639", "FR-204-AC-35")]
#[test]
fn a_tie_is_picked_one_identity_at_a_time() {
    let world = tie_world(
        false,
        &format!(
            "{}{}{}{}",
            tie_claim("Replied", ">= 0.4", "c.phase = 2"),
            tie_claim("RetriedMin", ">= 0.4", "c.retried"),
            tie_claim("RetriedMax", "<= 0.4", "c.retried"),
            tie_claim("RetriedHigh", "<= 0.6", "c.retried"),
        ),
    );
    let replied = settle(&world, "Replied");
    assert_eq!(proved_value(&replied), ratio(1, 2));
    let doc = document(&replied);
    assert!(accepted(&world, "Replied", &doc));
    let tied: Vec<Value> = document_keys(&doc)
        .into_iter()
        .filter(|key| key[7].is_array())
        .collect();
    // The decision state after the delay names both tied identities; the one
    // after `retry` names `reply` alone.
    let mut sizes: Vec<usize> = tied
        .iter()
        .map(|key| {
            assert_eq!(key[7][0], "tied", "{key}");
            key[7][1].as_array().expect("remaining").len()
        })
        .collect();
    sizes.sort_unstable();
    assert_eq!(sizes, vec![1, 2], "{tied:?}");

    let high = settle(&world, "RetriedHigh");
    assert_eq!(proved_value(&high), ratio(1, 2));
    assert!(accepted(&world, "RetriedHigh", &document(&high)));
    for name in ["RetriedMin", "RetriedMax"] {
        let record = settle(&world, name);
        assert!(is_refuted(&record), "{name}: {record:#?}");
    }
}

/// FR-204-AC-35, a tie of three: `reply`, `retry` and `mark` tie where `send`
/// landed. `holds(not c.retried) until[0, 5] holds(c.inflight and
/// c.retried)` needs a position with both flags before any position with
/// `retried` alone. Only the order `mark, retry, reply` gives one: `mark`
/// sets `inflight`, then `retry` sets `retried` while `phase = 1`; `retry`
/// first reaches `retried` alone, and `reply` before either of them sets
/// `phase = 2`, which disables both. The scheduler can take that order, so
/// with `send` at 2 ms (probability 1/2) the maximum is 1/2: `<= 0.4` is
/// refuted and `<= 0.6` proved at 1/2. The old encoding, one pick and then
/// the rest in canonical order (`mark < reply < retry`, by operation), has
/// the orders `mark, reply, retry`, `reply, mark, retry` and `retry, mark,
/// reply`: none of them applies `retry` right after `mark` before `reply`,
/// so its maximum is 0 and it would prove `<= 0.4`.
#[trace("TC-639", "FR-204-AC-35")]
#[test]
fn every_order_of_a_three_way_tie_is_reached() {
    let until = |name: &str, bound: &str| {
        format!(
            "probabilistic {name} using ev on M over (c: M::Call) under every scheduler on \
             origin {{ probability {bound} [ holds(not c.retried) until[0 ms, 5 ms] \
             holds(c.inflight and c.retried) ] }}\n"
        )
    };
    let world = tie_world(
        true,
        &format!("{}{}", until("Both", "<= 0.4"), until("BothHigh", "<= 0.6")),
    );
    assert!(is_refuted(&settle(&world, "Both")));
    let record = settle(&world, "BothHigh");
    assert_eq!(proved_value(&record), ratio(1, 2));
    assert!(accepted(&world, "BothHigh", &document(&record)));
}

/// FR-204 "Ties under every scheduler" on the region route: a strict guard
/// on `send` (`self.x > 1 ms`) puts fixture T on clock regions (Admission
/// "Strict constraints"). `send` lands at 2 ms (probability 1/2) or 7 ms,
/// past every window; at 2 ms `x = 2 > 1` holds, so the race and the tie are
/// those of the digital product, and the values are
/// `a_tie_is_picked_one_identity_at_a_time`'s by hand: `phase = 2` has value
/// 1/2 on either order; `retried` has minimum 0 and maximum 1/2. The tie's
/// delay is taken once to a tie decision state naming both identities, then
/// one naming `reply` alone after `retry`, and the independent checker
/// accepts each proof's document on the region route.
#[trace("TC-639", "FR-204-AC-35")]
#[test]
fn a_tie_on_the_region_route_is_picked_one_identity_at_a_time() {
    let world = tie_world_guarded(
        false,
        " and self.x > 1 ms",
        &format!(
            "{}{}{}{}",
            tie_claim("Late", ">= 0.4", "c.phase = 2"),
            tie_claim("RetriedMin", ">= 0.4", "c.retried"),
            tie_claim("RetriedMax", "<= 0.4", "c.retried"),
            tie_claim("RetriedHigh", "<= 0.6", "c.retried"),
        ),
    );
    built_ok(&world, "Late");
    let late = settle(&world, "Late");
    assert_eq!(proved_value(&late), ratio(1, 2));
    let doc = document(&late);
    assert_eq!(doc["objective"]["timed"]["route"], "region");
    assert!(accepted(&world, "Late", &doc));
    let mut sizes: Vec<usize> = document_keys(&doc)
        .into_iter()
        .filter(|key| key[7].is_array())
        .map(|key| key[7][1].as_array().expect("remaining").len())
        .collect();
    sizes.sort_unstable();
    assert_eq!(sizes, vec![1, 2]);
    let high = settle(&world, "RetriedHigh");
    assert_eq!(proved_value(&high), ratio(1, 2));
    assert!(accepted(&world, "RetriedHigh", &document(&high)));
    for name in ["RetriedMin", "RetriedMax"] {
        let record = settle(&world, name);
        assert!(is_refuted(&record), "{name}: {record:#?}");
    }
}

fn built_ok(world: &World, claim: &str) {
    let request = request(world, claim);
    let root = crate::route::TestRoot::new();
    let item = ItemExec::new(root.exec(), request.limits.max_state_edge_visits);
    let built = fsl_analyze::exact_probabilistic::build_product(
        request,
        &item,
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    );
    assert!(
        built.is_ok(),
        "the region product builds the tie: {built:?}"
    );
}

/// FR-921-AC-12's forged tie keys over FR-204-AC-35's fixture T, by hand from
/// FR-920's key text: in the accepted `<= 0.6` document for `retried`, the two
/// tie decision states' `pending` members are rewritten to an empty
/// `remaining`, the two tied identities out of canonical order, an identity
/// the race did not tie (`send`), and an identity not enabled there (`retry`
/// at the state `reply` reached, where `phase = 2`), and to the mixed forms
/// `["tied",remaining,[]]` and `["drawn",remaining,[]]`. Each of the first
/// four forged keys names a state the checker does not rebuild, `Malformed`
/// at `values`; each mixed form is `Malformed` when the key is read. The
/// unaltered key re-encodes to its own bytes, so only the rewrite differs.
#[trace("TC-2490", "FR-921-AC-12")]
#[test]
fn forged_tie_keys_are_rejected() {
    let world = tie_world(false, &tie_claim("RetriedHigh", "<= 0.6", "c.retried"));
    let doc = document(&settle(&world, "RetriedHigh"));
    assert!(accepted(&world, "RetriedHigh", &doc));
    let keys = document_keys(&doc);
    let encode = |key: &Value| URL_SAFE_NO_PAD.encode(serde_json::to_vec(key).expect("JSON"));
    for (row, key) in keys.iter().enumerate() {
        assert_eq!(
            Some(encode(key).as_str()),
            doc["values"][row]["state"].as_str(),
            "row {row} re-encodes to its own bytes"
        );
    }
    let pair = keys
        .iter()
        .position(|key| key[7][1].as_array().is_some_and(|rest| rest.len() == 2))
        .expect("the decision state after the delay");
    let schedules = keys[pair][7][1].as_array().expect("remaining").clone();
    let retry = schedules
        .iter()
        .find(|schedule| schedule.to_string().contains("Call/retry"))
        .expect("retry is tied")
        .clone();
    let send: Value = serde_json::from_str(&retry.to_string().replace("Call/retry", "Call/send"))
        .expect("a schedule");
    // The state `reply` reached first: `phase = 2`, `retried` false, no pick
    // left, and the monitor still pending.
    let after_reply = keys
        .iter()
        .position(|key| {
            key[7].is_null()
                && key[4][1][1].to_string().contains("\"2\"")
                && key[5].to_string().contains("pending")
        })
        .expect("the state reply reached");
    let forged = |row: usize, pending: Value| {
        let mut key = keys[row].clone();
        key[7] = pending;
        let mut altered = doc.clone();
        altered["values"][row]["state"] = Value::String(encode(&key));
        altered
    };
    let mut reversed = schedules.clone();
    reversed.reverse();
    let cases = [
        ("empty", forged(pair, json!(["tied", []]))),
        ("reordered", forged(pair, json!(["tied", reversed]))),
        (
            "untied",
            forged(pair, json!(["tied", [schedules[0].clone(), send]])),
        ),
        ("disabled", forged(after_reply, json!(["tied", [retry]]))),
        (
            "tied-with-random",
            forged(pair, json!(["tied", schedules.clone(), []])),
        ),
        (
            "drawn-with-remaining",
            forged(pair, json!(["drawn", schedules, []])),
        ),
    ];
    for (name, altered) in cases {
        match check(&world, "RetriedHigh", &altered) {
            // A mixed `pending` member is malformed before any state is
            // rebuilt.
            Err(ProbabilityDocumentError::Malformed) if name.contains("-with-") => {}
            Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
                if !name.contains("-with-") =>
            {
                assert_eq!(
                    rejection.rule,
                    ProbabilityCertificateRule::Malformed,
                    "{name}"
                );
                assert_eq!(
                    rejection.at,
                    ProbabilityCertificateLocus::Member("values"),
                    "{name}"
                );
            }
            other => panic!("{name}: expected a rejection, got {other:?}"),
        }
    }
}

// --- FR-198 fairness over an expected elapsed claim (TC-633) ----------------

/// `Retx` with a chosen loss law, `send` guard and post, extra operations and
/// declarations; `send` takes `[1, 2] ms` and resets `x` unless `post` says not.
fn fair_world(
    law: &str,
    send_pre: &str,
    send_post: &str,
    extra: &[(&str, &[&str])],
    declarations: &str,
    claims: &str,
) -> World {
    fair_world_over(
        &["c"],
        law,
        send_pre,
        send_post,
        extra,
        declarations,
        claims,
    )
}

fn fair_world_over(
    keys: &[&str],
    law: &str,
    send_pre: &str,
    send_post: &str,
    extra: &[(&str, &[&str])],
    declarations: &str,
    claims: &str,
) -> World {
    let mut operations = vec![("send", &["late", "x"][..])];
    operations.extend_from_slice(extra);
    let mut document: Value =
        serde_json::from_slice(&timed_world::document(&["x"], &operations)).expect("JSON");
    document["types"][1]["operations"][0]["params"] = json!([{
        "identity": timed_world::ident("Call/send/lost"),
        "name": "lost",
        "typeRef": "ix://filament/native/Boolean",
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"source": {"sourceIdentity": timed_world::ident("spec"),
            "path": "spec.fspec", "startLine": 1, "startColumn": 1}},
    }]);
    let body = format!(
        "{}pre Send using v on M::Call::send {{ {send_pre} }}\n\
         post Sent using v on M::Call::send {{ {send_post} }}\n\
         random M::Call::send(lost) ~ {law};\n\
         time invariant Deadline when {{ not self.late }} {{ self.x <= 2 ms }}\n\
         {declarations}{claims}",
        timed_world::DENSE,
    );
    timed_world::world_over(
        &serde_json::to_vec(&document).expect("serializes"),
        PROFILES,
        &body,
        keys,
    )
}

const SEND_PRE: &str = "not self.late and self.x >= 1 ms";
const SEND_POST: &str = "self.late = not lost and self.x = 0 ms";
const LOSS_TENTH: &str = "{ true: 1, false: 9 }";
const LOSS_HALF: &str = "{ true: 1, false: 1 }";

fn mean_claim(name: &str, fair: bool, form: &str) -> String {
    let fair = if fair { "fair strong Call::send " } else { "" };
    format!(
        "probabilistic {name} using inf on M over (c: M::Call) under every scheduler {fair}on origin \
         {{ expected elapsed until holds(c.late) {form} }}\n"
    )
}

/// FR-198 "settles as its fairness-free twin": the fair minimum and maximum
/// equal the hand values of the twin's route (10/9 and 20/9), and the document
/// states the twin's route and scale.
#[trace("TC-633", "FR-198-AC-11")]
#[test]
fn fair_expected_elapsed_is_its_fairness_free_twin() {
    let claims = format!(
        "{}{}{}{}",
        mean_claim("FairLow", true, ">= 1 ms"),
        mean_claim("FairHigh", true, "<= 3 ms"),
        mean_claim("TwinLow", false, ">= 1 ms"),
        mean_claim("TwinHigh", false, "<= 3 ms"),
    );
    let world = fair_world(LOSS_TENTH, SEND_PRE, SEND_POST, &[], "", &claims);
    for (fair, twin, value) in [("FairLow", "TwinLow", 10), ("FairHigh", "TwinHigh", 20)] {
        let fair_record = settle(&world, fair);
        let twin_record = settle(&world, twin);
        assert_eq!(proved_value(&fair_record), ratio(value, 9), "{fair}");
        assert_eq!(proved_value(&twin_record), ratio(value, 9), "{twin}");
        let (fair_doc, twin_doc) = (document(&fair_record), document(&twin_record));
        assert_eq!(
            fair_doc["objective"]["timed"]["route"], twin_doc["objective"]["timed"]["route"],
            "{fair}"
        );
        assert_eq!(
            fair_doc["objective"]["timed"]["scale"], twin_doc["objective"]["timed"]["scale"],
            "{fair}"
        );
        assert!(accepted(&world, fair, &fair_doc), "{fair}");
    }
}

/// FR-198-AC-11: with success 1/2 a constant delay `d` has value `d + V/2`, so
/// `V = 2d`: the minimum is 2 ms and the maximum 4 ms.
#[trace("TC-633", "FR-198-AC-11")]
#[test]
fn fair_reset_fixture_has_the_hand_extrema() {
    let claims = format!(
        "{}{}",
        mean_claim("Low", true, ">= 1 ms"),
        mean_claim("High", true, "<= 5 ms")
    );
    let world = fair_world(LOSS_HALF, SEND_PRE, SEND_POST, &[], "", &claims);
    assert_eq!(proved_value(&settle(&world, "Low")), ratio(2, 1));
    assert_eq!(proved_value(&settle(&world, "High")), ratio(4, 1));
}

fn assert_fairness_stop(world: &World, claim: &str, case: &str) {
    let record = settle(world, claim);
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Incomplete(
                IncompleteCause::RouteUnavailableRegionMdp
            ))
        ),
        "{case}: {record:#?}"
    );
    assert_eq!(
        record.region_cause,
        Some(fsl_eval::simulation::model::RegionCause::Fairness),
        "{case}"
    );
    assert!(record.exact_probabilistic.is_none(), "{case}");
}

const RETRY: &str = "pre Retry using v on M::Call::retry { not self.late and self.x >= 1 ms }\n\
     post Retried using v on M::Call::retry { self.x = 0 ms }\n";

/// Models that each break one premise of FR-198, with the claim to ask.
fn premise_failures() -> Vec<(&'static str, World, &'static str)> {
    let low = |name| mean_claim(name, true, ">= 1 ms");
    let clock_goal = "probabilistic Probe using inf on M over (c: M::Call) under every scheduler \
         fair strong Call::send on origin { expected elapsed until holds(c.x >= 1 ms) >= 1 ms }\n";
    let two_initials = [(0, false, false, false), (1, false, false, false)];
    vec![
        (
            "an unreset clock",
            fair_world(
                LOSS_TENTH,
                SEND_PRE,
                "self.late = not lost",
                &[],
                "",
                &low("Probe"),
            ),
            "Probe",
        ),
        (
            "a retry that never leaves the root",
            fair_world(
                LOSS_TENTH,
                SEND_PRE,
                SEND_POST,
                &[("retry", &["x"][..])],
                RETRY,
                &low("Probe"),
            ),
            "Probe",
        ),
        (
            "an operation enabled at the goal",
            fair_world(
                LOSS_TENTH,
                "self.x >= 1 ms",
                SEND_POST,
                &[],
                "",
                &low("Probe"),
            ),
            "Probe",
        ),
        (
            "a waiting lock",
            fair_world(
                LOSS_TENTH,
                "not self.late and self.x >= 1 ms and self.x <= 1 ms",
                SEND_POST,
                &[],
                "",
                &low("Probe"),
            ),
            "Probe",
        ),
        (
            "a second original initial state",
            fair_world(LOSS_TENTH, SEND_PRE, SEND_POST, &[], "", &low("Probe"))
                .with_initial_states(&two_initials),
            "Probe",
        ),
        (
            "a draw with two posts",
            fair_world(
                LOSS_TENTH,
                SEND_PRE,
                "self.x = 0 ms and (lost implies not self.late)",
                &[],
                "",
                &low("Probe"),
            ),
            "Probe",
        ),
        (
            "a second instance whose operation stays enabled at the goal",
            fair_world_over(
                &["c", "d"],
                LOSS_TENTH,
                SEND_PRE,
                SEND_POST,
                &[],
                "",
                &low("Probe"),
            ),
            "Probe",
        ),
        (
            "a goal that reads a clock",
            fair_world(LOSS_TENTH, SEND_PRE, SEND_POST, &[], "", clock_goal),
            "Probe",
        ),
    ]
}

/// FR-198-AC-11..14, and AC-15's failing bound: each failed premise keeps the
/// typed `Fairness` stop, never a value, `unsupported` or an internal fault.
#[trace("TC-633", "FR-198-AC-11")]
#[trace("TC-633", "FR-198-AC-12")]
#[trace("TC-633", "FR-198-AC-13")]
#[trace("TC-633", "FR-198-AC-14")]
#[trace("TC-633", "FR-198-AC-15")]
#[test]
fn a_failed_premise_keeps_the_typed_fairness_stop() {
    for (case, world, claim) in &premise_failures() {
        assert_fairness_stop(world, claim, case);
    }
    // A bound that fails, and a strict window where the twin searches a chain.
    let bound = fair_world(
        LOSS_TENTH,
        SEND_PRE,
        SEND_POST,
        &[],
        "",
        &mean_claim("Probe", true, "<= 2 ms"),
    );
    assert_fairness_stop(&bound, "Probe", "a bound that fails");
    let strict = fair_world(
        LOSS_TENTH,
        "not self.late and self.x > 1 ms",
        SEND_POST,
        &[],
        "",
        &mean_claim("Probe", true, ">= 1 ms"),
    );
    assert_fairness_stop(&strict, "Probe", "a strict window");
}

/// FR-198-AC-12: an initially true quiescent goal has value zero, by hand: no
/// operation is taken before the first observation.
#[trace("TC-633", "FR-198-AC-12")]
#[test]
fn an_initially_true_quiescent_goal_has_value_zero() {
    let world = fair_world(
        LOSS_TENTH,
        SEND_PRE,
        SEND_POST,
        &[],
        "",
        &mean_claim("Zero", true, "<= 1 ms"),
    )
    .with_initial_states(&[(0, false, true, false)]);
    assert_eq!(proved_value(&settle(&world, "Zero")), ratio(0, 1));
}

/// FR-198-AC-15: a storage limit and a cancellation reached while the premises
/// are reconstructed keep their own typed cause, never `Fairness`.
#[trace("TC-633", "FR-198-AC-15")]
#[test]
fn limits_and_cancellation_keep_their_own_cause() {
    let world = fair_world(
        LOSS_TENTH,
        SEND_PRE,
        SEND_POST,
        &[],
        "",
        &mean_claim("Probe", true, ">= 1 ms"),
    );
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let mut limited = request(&world, "Probe");
    limited.limits.document.storage_bytes = 1;
    let analysis_request = limited;
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = analyze_items(
        &engines,
        vec![exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
            crate::route::value_limits(),
        )],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .unwrap_or_else(|error| std::panic::panic_any(error))
    .remove(0);
    assert!(matches!(
        record.terminal().expect("terminal").value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::CertificateMaxWorkingBytes.setting())
                && stop.bound == Some(1)
    ));
    assert_eq!(record.region_cause, None);
    let cancel = Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let fixture = FixtureContext::new().with_cancel(cancel);
    let cancel = fixture.bounds().cancel();
    let analysis_request = request(&world, "Probe");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = analyze_items(
        &engines,
        vec![exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
            crate::route::value_limits(),
        )],
        cancel,
        &crate::route::TestRoot::with_cancel(&cancel).exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .unwrap_or_else(|error| std::panic::panic_any(error))
    .remove(0);
    assert!(
        matches!(
            record.terminal().expect("terminal").value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ),
        "{record:#?}"
    );
    assert_eq!(record.region_cause, None);
}

fn certificate_route(
    world: &World,
    claim: &str,
) -> Result<fsl_replay::TimedProbabilityRoute, ProbabilityDocumentError> {
    world.checker().timed_certificate_route(
        crate::claims::claim_ref(world.package.checker_record(), claim).claim(),
        fsl_replay::ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 16_000_000,
            states: 4096,
            edges: 65_536,
            scalar_bits: 128,
            state_edge_visits: ExactProbLimits::default().max_state_edge_visits,
        },
        crate::route::TestRoot::new().bounds().cancel(),
    )
}

/// FR-921-AC-37: the checker's own scan decides the route. The honest model and
/// the claim's fairness-free twin take the digital route; each model that
/// breaks one premise is refused, so the refusal is the scan's.
#[trace("TC-633", "FR-921-AC-37")]
#[test]
fn the_checker_scan_decides_the_route() {
    let claims = format!(
        "{}{}",
        mean_claim("Probe", true, ">= 1 ms"),
        mean_claim("Twin", false, ">= 1 ms")
    );
    let honest = fair_world(LOSS_TENTH, SEND_PRE, SEND_POST, &[], "", &claims);
    assert!(matches!(
        certificate_route(&honest, "Probe"),
        Ok(fsl_replay::TimedProbabilityRoute::Digital)
    ));
    assert!(matches!(
        certificate_route(&honest, "Twin"),
        Ok(fsl_replay::TimedProbabilityRoute::Digital)
    ));
    let doc = document(&settle(&honest, "Probe"));
    assert!(accepted(&honest, "Probe", &doc), "the honest document");
    for (case, world, claim) in &premise_failures() {
        assert!(
            matches!(
                certificate_route(world, claim),
                Err(ProbabilityDocumentError::ObjectiveMismatch)
            ),
            "{case}"
        );
    }
}
