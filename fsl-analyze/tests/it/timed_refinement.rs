// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-430 "Timed refinement" and FR-900 "Timed abstract model": S3
//! admits timed abstract models while refusing a clock read in a concrete
//! mapping row; EN-6 decides the safety half on a combined-clock product.

mod false_claim;

use filament_exact::{Cancel, Integer, Rational};
use fsl_analyze::zone_check::{
    check_free_delay_refinement, check_timed_model, check_timed_refinement, TimedLivenessHalf,
    TimedLivenessOutcome, TimedRefinementRequest, TimedRefinementStop, TimedRefinementUndecided,
    TimedSafetyOutcome, ZoneCheckItem, ZoneCheckLimit, ZoneCheckLimits, ZoneCheckOutcome,
    ZoneCheckRequest, ZoneStop, ZoneUndecided,
};
use fsl_eval::simulation::model::{ModelSystem, TimedSystem};
use fsl_eval::simulation::ExplorationLimits;
use fsl_replay::refinement::open_systems;
use fsl_replay::{
    replay_free_delay_refinement_trace, replay_timed_refinement_trace, RefinementFailure,
    RefinementTraceSettlement, TemporalCounterexample,
};
use fsl_replay::{CertifiedItem, ZoneCertificateRequest};
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_route::reductions::{ObligationReductions, Reductions};
use fsl_semantics::check::CheckedRefinement;
use ix_trace_rs::trace;

use fsl_semantics::model::intake::meaning;
use serde_json::{json, Value as Json};

use crate::timed_world::{
    document, ident, refining, refining_from, renamed_package, wire_field, wire_type, Refining,
    DENSE, PACKAGE,
};

/// FR-430-AC-1's untimed `Req`: the object `c` (here `Call`) with `sent`
/// (here `inflight`), and `send` setting it.
pub(crate) fn req() -> Vec<u8> {
    renamed_package(&document(&[], &[("send", &["inflight"])]), "test/req")
}

/// FR-430-AC-1's timed `TReq`: `Req` with the clock `x`, `send` guarded
/// `x >= 1`.
pub(crate) fn treq() -> Vec<u8> {
    document(&["x"], &[("send", &["inflight"])])
}

/// The concrete model's steps of `counterexample`, each with its delay.
fn steps(counterexample: &TemporalCounterexample) -> Vec<(String, Rational)> {
    counterexample
        .prefix
        .iter()
        .map(|step| {
            let operation = step.transition.operation();
            let name = ["send", "enter", "undo"]
                .into_iter()
                .find(|name| operation.contains(&format!("/Call/{name}\"")))
                .unwrap_or_else(|| panic!("an operation of the fixture: {operation}"));
            (
                name.to_owned(),
                step.delay.clone().expect("a timed step has a delay"),
            )
        })
        .collect()
}

/// The subject every refinement obligation of these tests names.
pub(crate) const SUBJECT: &str = "timed-refinement";

/// `world`'s one refinement.
pub(crate) fn the_refinement(world: &Refining) -> &CheckedRefinement {
    let [refinement] = world.package.graph().refinements() else {
        panic!("one refinement");
    };
    refinement
}

/// The obligation of `world`'s one refinement item (FR-144). A refinement
/// with no record (one the v2 writer does not emit) names a fixed
/// occurrence: only a proof's certificate reads it.
pub(crate) fn obligation(world: &Refining) -> ItemObligation<&'static str> {
    let unrecorded = || {
        filament_semantic_value::provenance::OccurrenceKey::new(
            crate::fixture_ids::node_key([0]),
            filament_exact::Origin::new(filament_exact::Role::new("declaration"), 0),
        )
    };
    ItemObligation {
        subject: SUBJECT,
        kind: ObligationKind::Refinement {
            occurrence: the_refinement(world)
                .requirement_occurrence()
                .cloned()
                .unwrap_or_else(unrecorded),
            abstract_initial: world.abstract_initials.iter().cloned().collect(),
        },
        reductions: ObligationReductions::default(),
    }
}

/// EN-6's request for the safety half of `world`'s one refinement.
pub(crate) fn safety_request(world: &Refining) -> TimedRefinementRequest<'_, &'static str> {
    TimedRefinementRequest {
        obligation: obligation(world),
        refinement: the_refinement(world),
        concrete: world.concrete_request(),
        abstract_package: &world.package,
        abstract_initial: world.abstract_initials.clone(),
        limits: ZoneCheckLimits::default(),
    }
}

/// EN-6's safety half of `world`'s one refinement.
pub(crate) fn safety(world: &Refining) -> TimedSafetyOutcome<&'static str> {
    check_timed_refinement(safety_request(world), &Cancel::new())
        .expect("EN-6 takes the refinement")
        .safety
}

/// A timed abstract `A` and an untimed concrete `M`, with the abstract
/// clock guard supplied by the caller.
pub(crate) fn free_delay_world(abstract_guard: &str) -> Refining {
    let abstract_model = renamed_package(
        &document(&["y"], &[("send", &["inflight"])]),
        "test/abstract",
    );
    let concrete = document(&[], &[("send", &["inflight"])]);
    let time_source = DENSE.replace("time M dense unit ms;", "time A dense unit ms;");
    refining(
        &abstract_model,
        &concrete,
        &format!(
            "{time_source}post ASend using v on A::Call::send {{ self.inflight }}\n\
             pre ASendable using v on A::Call::send {{ {abstract_guard} }}\n\
             pre MSend using v on M::Call::send {{ true }}\n\
             post MSent using v on M::Call::send {{ self.inflight }}\n{}",
            refinement("self.inflight")
        ),
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"))
}

/// FR-245's request for checking a certificate of `world`'s one refinement.
pub(crate) fn certificate_request(world: &Refining) -> ZoneCertificateRequest<'_> {
    ZoneCertificateRequest {
        subject: fsl_replay::checked_subject(&(world.concrete_request()), Vec::new())
            .expect("the zone subject names its package"),
        model: "M",
        max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
        item: CertifiedItem::Refinement {
            refinement: the_refinement(world),
            abstract_package: &world.package,
            abstract_initial: std::slice::from_ref(&world.abstract_initial),
        },
    }
}

/// Native claim and initial bindings for the checker-owned replay subjects.
pub(crate) fn replay_request<'w, 'r>(
    world: &'w Refining,
    abstract_initial: Vec<fsl_semantics::model::observation::DocumentRef>,
    cancel: &'r Cancel,
) -> fsl_replay::RefinementReplayRequest<'w, 'r> {
    fsl_replay::RefinementReplayRequest {
        cancel,
        subject: fsl_replay::SimulationCertificateRequest {
            concrete: fsl_replay::checked_subject(&world.concrete_request(), Vec::new())
                .expect("the native concrete timed subject"),
            refinement: fsl_replay::RefinementRead::name(the_refinement(world)).to_owned(),
            abstract_initial: abstract_initial.into(),
        },
        abstract_protocol_binding: None,
        limits: fsl_replay::ModelCheckLimits::default(),
        retained: None,
    }
}

pub(crate) const CONTRACTS: &str = "post ASend using v on A::Call::send { self.inflight }\n\
     pre MSend using v on M::Call::send { self.x >= 1 ms }\n\
     post MSent using v on M::Call::send { self.inflight }\n";

/// The refinement of `A` by `M` with the field row `inflight = {row}`.
pub(crate) fn refinement(row: &str) -> String {
    format!(
        "refinement Timed using inf abstract A concrete M {{\n\
         population A::calls from M::calls;\n\
         object A::Call from M::Call {{ phase = self.phase; inflight = {row}; late = self.late; retried = self.retried; }}\n\
         step M::Call::send -> A::Call::send(self);\n\
         }}\n"
    )
}

pub(crate) fn unit(row: &str) -> Result<Refining, Vec<(String, String, String)>> {
    refining(
        &req(),
        &treq(),
        &format!("{DENSE}{CONTRACTS}{}", refinement(row)),
    )
}

#[trace("TC-1170", "FR-430-AC-1")]
#[test]
fn s3_admits_a_timed_concrete_model_under_an_untimed_abstract_one() {
    let world = unit("self.inflight").unwrap_or_else(|refusals| panic!("{refusals:?}"));
    assert_eq!(world.package.graph().refinements().len(), 1);
}

/// FR-430-AC-1's routing half: the timed `TReq`'s refinement record is
/// marked dense and routes to EN-6 alone with EN-1 and EN-6 registered.
/// Through `ModelRequest::derived`, the refinement brings its timed concrete
/// subject a deadlock-freedom and a time-lock-freedom item (FR-232), and
/// both route to EN-6 alone too (FR-243).
#[trace("TC-1170", "FR-430-AC-1")]
#[trace("TC-687", "FR-232-AC-1")]
#[trace("TC-698", "FR-243-AC-1")]
#[test]
fn the_timed_refinement_record_routes_to_en6_alone() {
    use fsl_analyze::zone_check::manifest as en6;
    use fsl_route::deadlock::ModelRefinementItem;
    use fsl_route::request::items_from_requirements;
    use fsl_route::request::ItemKind;

    let world = unit("self.inflight").unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let graph = world.package.graph();
    let [refinement] = graph.refinements() else {
        panic!("one refinement");
    };
    let occurrence = refinement
        .requirement_occurrence()
        .expect("the refinement has a record");
    let record = graph.requirements().get(occurrence).expect("its record");
    assert!(record.requirements().timed());
    let registry = crate::dense_route_support::registry();
    let items = items_from_requirements(graph.requirements(), &registry, None);
    let item = items
        .iter()
        .find(|item| item.occurrence() == occurrence)
        .expect("the record's item");
    assert_eq!(
        crate::dense_route_support::ids(item.candidates()),
        [en6::BACKEND_ID]
    );

    let subject = "treq";
    let initial = [world.abstract_initial.clone()];
    let derived: Vec<_> = crate::derived_request_support::derived_items(
        &[],
        &[ModelRefinementItem {
            refinement,
            subject: &subject,
            abstract_initial: &initial,
            package: graph,
        }],
        &[],
        &[],
    )
    .into_iter()
    .map(|(item, obligation)| {
        assert_eq!(obligation.subject, subject);
        (
            item.item_kind(),
            crate::dense_route_support::ids(item.candidates().expect("its candidates")),
        )
    })
    .collect();
    assert_eq!(
        derived,
        [
            (
                Some(ItemKind::DeadlockFreedom),
                vec![en6::BACKEND_ID.to_owned()]
            ),
            (
                Some(ItemKind::TimeLockFreedom),
                vec![en6::BACKEND_ID.to_owned()]
            )
        ]
    );
}

#[trace("TC-1170", "FR-430-AC-1")]
#[test]
fn a_clock_read_in_the_mapping_is_refused_at_the_read() {
    let Err(refusals) = unit("self.x >= 1 ms") else {
        panic!("a clock read in the mapping is refused");
    };
    assert_eq!(
        refusals,
        [(
            "unsupported_construct".to_owned(),
            "expression-form".to_owned(),
            "self.x".to_owned()
        )]
    );
}

/// FR-900: S3 admits a timed abstract model; its clocks use the same delays
/// as the concrete model and reset on the step-row operation.
#[trace("TC-1170", "FR-430-AC-1")]
#[test]
fn s3_admits_a_timed_abstract_model() {
    let treq2 = renamed_package(&treq(), "test/treq2");
    let world = refining(
        &treq2,
        &treq(),
        &format!(
            "{DENSE}time A dense unit ms;\n{CONTRACTS}\
             pre ASend2 using v on A::Call::send {{ self.x >= 1 ms }}\n{}",
            refinement("self.inflight")
        ),
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    assert_eq!(world.package.graph().refinements().len(), 1);
}

/// FR-900-AC-2: the abstract `y >= 1` guard rejects a concrete `send` at
/// an earlier time, and exact replay must preserve the delay.
#[trace("TC-2538", "FR-900-AC-2")]
#[test]
fn an_abstract_clock_guard_refutes_and_replays_the_exact_delay() {
    let concrete = document(&["x"], &[("send", &["inflight"])]);
    let abstract_model = renamed_package(
        &document(&["y"], &[("send", &["inflight"])]),
        "test/abstract",
    );
    let world = refining(
        &abstract_model,
        &concrete,
        &format!(
            "{DENSE}time A dense unit ms;\n\
             post ASend using v on A::Call::send {{ self.inflight }}\n\
             pre ASendable using v on A::Call::send {{ self.y >= 1 ms }}\n\
             pre MSend using v on M::Call::send {{ self.x >= 0 ms }}\n\
             post MSent using v on M::Call::send {{ self.inflight }}\n{}",
            refinement("self.inflight")
        ),
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let refinement = the_refinement(&world);
    let systems = open_systems(
        refinement,
        &world.concrete_request(),
        &world.package,
        vec![world.abstract_initial.clone()],
    )
    .expect("the subjects open");
    let timed_abstract = TimedSystem::new(&systems.abstract_system, refinement.abstract_model())
        .expect("the abstract model is timed");
    let abstract_steps = timed_abstract
        .guarded_steps(
            timed_abstract
                .initial()
                .expect("the fixture native initial domain constructs")[0]
                .discrete(),
        )
        .expect("the abstract initial state expands");
    assert!(
        abstract_steps.iter().any(|step| {
            step.operation().contains("/Call/send\"")
                && step.parts().iter().any(|part| !part.is_empty())
        }),
        "the abstract send has the y >= 1 clock guard: {abstract_steps:?}"
    );
    let outcome = safety(&world);
    let TimedSafetyOutcome::Violated { counterexample, .. } = outcome else {
        panic!("the abstract clock guard refutes the refinement: {outcome:?}");
    };
    assert!(matches!(
        counterexample.refinement.as_ref(),
        Some(RefinementFailure::AbstractClockGuard { .. })
    ));
    let delay = counterexample.prefix[0]
        .delay
        .as_ref()
        .expect("the failing send has an exact delay");
    let one = Rational::from_integer(Integer::one());
    assert!(delay < &one);
    let replayed = replay(&world, &counterexample);
    assert!(
        matches!(
            &replayed,
            RefinementTraceSettlement::Reproduced {
                failure: RefinementFailure::AbstractClockGuard { .. },
                ..
            }
        ),
        "delay={delay:?}, prefix={:?}, replay={replayed:?}",
        counterexample.prefix
    );
    let mut altered = (*counterexample).clone();
    altered.prefix[0].delay = Some(one);
    assert!(!matches!(
        replay_attempt(&world, &altered),
        Ok(RefinementTraceSettlement::Reproduced { .. })
    ));
}

/// FR-900-AC-2 with an unmapped abstract field: the abstract clock guard of
/// the step the concrete send maps to applies through the hidden candidate's
/// step rows, so the guard violation is found rather than skipped and the
/// safety half is not settled `proved`.
#[trace("TC-2538", "FR-900-AC-2")]
#[test]
fn a_timed_abstract_side_with_a_hidden_field_applies_the_abstract_clock_guard() {
    let concrete = document(&["x"], &[("send", &["inflight"])]);
    let abstract_model = renamed_package(
        &document(&["y"], &[("send", &["inflight"])]),
        "test/abstract",
    );
    let world = refining(
        &abstract_model,
        &concrete,
        &format!(
            "{DENSE}time A dense unit ms;\n\
             post ASend using v on A::Call::send {{ self.inflight }}\n\
             pre ASendable using v on A::Call::send {{ self.y >= 1 ms }}\n\
             pre MSend using v on M::Call::send {{ self.x >= 0 ms }}\n\
             post MSent using v on M::Call::send {{ self.inflight }}\n{}",
            refinement("self.inflight").replace(" late = self.late;", "")
        ),
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let outcome = safety(&world);
    let TimedSafetyOutcome::Violated { counterexample, .. } = outcome else {
        panic!("the abstract clock guard refutes the refinement: {outcome:?}");
    };
    assert!(matches!(
        counterexample.refinement.as_ref(),
        Some(RefinementFailure::AbstractClockGuard { .. })
    ));
    assert!(matches!(
        replay_attempt(&world, &counterexample),
        Ok(RefinementTraceSettlement::Reproduced { .. })
    ));
}

/// The refinement of a timed `A` with a hidden `late` by `M`, requiring weak
/// fairness of the abstract `send`; `guard` is `M`'s `send` guard.
fn timed_hidden_fair(guard: &str) -> Refining {
    let concrete = document(&["x"], &[("send", &["inflight"])]);
    let abstract_model = renamed_package(
        &document(&["y"], &[("send", &["inflight"])]),
        "test/abstract",
    );
    refining(
        &abstract_model,
        &concrete,
        &format!(
            "{DENSE}time A dense unit ms;\n\
             post ASend using v on A::Call::send {{ self.inflight }}\n\
             pre ASendable using v on A::Call::send {{ self.y >= 1 ms }}\n\
             pre MSend using v on M::Call::send {{ {guard} }}\n\
             post MSent using v on M::Call::send {{ self.inflight }}\n{}",
            refinement("self.inflight")
                .replace(" late = self.late;", "")
                .replace(
                    "step M::Call::send -> A::Call::send(self);",
                    "step M::Call::send -> A::Call::send(self);\nassume fair weak M::Call::send;\nensure fair weak A::Call::send;"
                )
        ),
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"))
}

/// A timed abstract side with a hidden field and an abstract fairness
/// obligation has a liveness half: it is read per candidate from the guarded
/// steps (it replaces the typed refusal this test used to pin), and here no
/// loop is refuted, since the concrete `send` takes the class.
#[trace("TC-2536")]
#[test]
fn the_liveness_half_of_a_timed_abstract_hidden_field_is_decided() {
    let world = timed_hidden_fair("self.x >= 1 ms");
    let outcome = check_timed_refinement(safety_request(&world), &Cancel::new())
        .expect("the safety half is decided");
    assert!(
        matches!(outcome.safety, TimedSafetyOutcome::Holds { .. }),
        "{:?}",
        outcome.safety
    );
    // FR-899-AC-9's per-component check: every concrete-fair loop of the
    // dense component takes `send`, so each has a fair candidate run.
    assert!(
        matches!(
            outcome.liveness,
            Some(TimedLivenessHalf::Checked(
                TimedLivenessOutcome::Holds { .. }
            ))
        ),
        "{:?}",
        outcome.liveness
    );
}

/// The same refinement whose concrete send is too early for the abstract
/// guard: the violated safety half is reported, with no liveness half.
#[trace("TC-2536")]
#[test]
fn a_violated_safety_half_is_reported_with_no_liveness_half() {
    let world = timed_hidden_fair("self.x >= 0 ms");
    let outcome = check_timed_refinement(safety_request(&world), &Cancel::new())
        .expect("the safety half is decided");
    let TimedSafetyOutcome::Violated { counterexample, .. } = outcome.safety else {
        panic!("the abstract clock guard refutes: {:?}", outcome.safety);
    };
    assert!(matches!(
        counterexample.refinement.as_ref(),
        Some(RefinementFailure::AbstractClockGuard { .. })
    ));
    assert!(outcome.liveness.is_none(), "{:?}", outcome.liveness);
}

/// The default timed profile supplies the selector bound for concrete
/// ClockRef data, and a hidden abstract field no longer refuses the check.
#[trace("TC-3084", "FR-1040-AC-8", "FR-106-AC-78")]
#[test]
fn clock_reference_selectors_use_the_timed_profile_before_refinement_gates() {
    const ZONE_BYTES: u64 = 4 << 20;
    let mut concrete: Json =
        serde_json::from_slice(&document(&["x", "q"], &[("send", &["inflight", "r"])]))
            .expect("JSON");
    let mut reference = wire_type(
        &ident("ClockRef"),
        "unused",
        json!({"target": "ix://filament/native/Clock"}),
    );
    reference["kind"] = json!("reference");
    concrete["types"]
        .as_array_mut()
        .expect("types")
        .push(reference);
    let fields = concrete["types"][1]["fields"]
        .as_array_mut()
        .expect("fields");
    let q = fields
        .iter_mut()
        .find(|field| field["name"] == "q")
        .expect("q");
    q["multiplicity"] = json!({"lower": 0, "ordered": true, "unique": false});
    let mut r = wire_field("r", &ident("ClockRef"));
    r["presence"] = json!("optional");
    r["multiplicity"]["lower"] = json!(0);
    fields.push(r);
    // The checked model type orders fields by declaration identity, which is
    // also the index basis used by the nested bound path.
    let mut effective_field_ids: Vec<_> = fields
        .iter()
        .map(|field| field["identity"].as_str().expect("field identity"))
        .collect();
    effective_field_ids.sort_unstable();
    let r_field_index = u32::try_from(
        effective_field_ids
            .iter()
            .position(|identity| *identity == ident("Call/r"))
            .expect("r is a concrete object field"),
    )
    .expect("the field index fits the checked path representation");
    let abstract_model = renamed_package(
        &document(&["y"], &[("send", &["inflight"])]),
        "test/abstract",
    );
    let world = refining(
        &abstract_model,
        &serde_json::to_vec(&concrete).expect("JSON"),
        &format!(
            "{DENSE}time A dense unit ms;\n{}",
            refinement("self.inflight").replace(" late = self.late;", "")
        ),
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let mut concrete_request = world.concrete_request();
    let mut snapshots = concrete_request.snapshots.clone();
    let initial = snapshots
        .get_mut(&concrete_request.initial[0])
        .expect("concrete initial snapshot");
    let mut snapshot: Json = serde_json::from_slice(initial).expect("snapshot JSON");
    snapshot["populations"][0]["objects"][0]["fields"]["r"] = json!({"absent": {}});
    *initial = serde_json::to_vec(&snapshot).expect("snapshot JSON");
    concrete_request.snapshots = &snapshots;
    let systems = open_systems(
        the_refinement(&world),
        &concrete_request,
        &world.package,
        world.abstract_initials.clone(),
    )
    .expect("subjects open");
    let generic = fsl_eval::simulation::model::check_model_bounds(
        &systems.concrete,
        fsl_eval::simulation::BOUND_POSITIONS,
    );
    let Err(fsl_eval::simulation::NotSimulated::RequiresBound(bound)) = generic else {
        panic!("the generic subject has no clock-profile selector bound: {generic:?}");
    };
    // FR-106-AC-78: the refusal names the `ClockReferenceDomain` of `r` and
    // of its unbounded place slot, one entry per declared place template.
    assert!(
        !bound.clock_references.is_empty(),
        "the refusal names the clock-reference domain: {bound:?}"
    );
    for domain in &bound.clock_references {
        assert!(
            matches!(
                &domain.member,
                filament_semantic_value::bound::DomainKey::Node { path, .. }
                    if path.get(1) == Some(&r_field_index)
            ),
            "the domain path begins at concrete object field `r`: {domain:?}"
        );
        assert!(
            !domain.slot.is_empty(),
            "the domain names the unbounded place slot: {domain:?}"
        );
    }
    let mut request = safety_request(&world);
    request.concrete = concrete_request;
    // The hidden abstract field no longer refuses, and the timed
    // constructor's default selector bound is applied (no `RequiresBound`
    // refusal). The product of this fixture grows past any small zone budget,
    // so a low explicit limit makes the run end at exactly that limit.
    request.limits.max_zone_bytes = ZONE_BYTES;
    let outcome = check_timed_refinement(request, &Cancel::new())
        .expect("the hidden abstract field and the selector bound are both admitted");
    assert!(
        matches!(
            &outcome.safety,
            TimedSafetyOutcome::Stopped {
                cause: TimedRefinementStop::Zone(ZoneStop::LimitReached(
                    ZoneCheckLimit::MaxZoneBytes(ZONE_BYTES)
                )),
                ..
            }
        ),
        "the run stops at the explicit zone budget: {:?}",
        outcome.safety
    );
}

/// FR-900-AC-5: an untimed concrete model admits arbitrary delays between
/// its steps, and the exact failing delay is replayed against abstract time.
#[trace("TC-2539", "FR-900-AC-5")]
#[test]
fn an_untimed_concrete_step_uses_free_delay_against_abstract_clock_time() {
    let world = free_delay_world("self.y >= 1 ms");
    let outcome = check_free_delay_refinement(safety_request(&world), &Cancel::new())
        .expect("the free-delay refinement is admitted")
        .safety;
    let TimedSafetyOutcome::Violated { counterexample, .. } = outcome else {
        panic!("the zero-delay concrete send violates the timed abstract guard: {outcome:?}");
    };
    let delay = counterexample.prefix[0]
        .delay
        .as_ref()
        .expect("the concrete send records its free delay");
    assert!(delay < &Rational::from_integer(Integer::one()));
    assert!(matches!(
        counterexample.refinement.as_ref(),
        Some(RefinementFailure::AbstractClockGuard { .. })
    ));
    assert!(matches!(
        replay_free_delay_refinement_trace(
            &replay_request(
                &world,
                vec![world.abstract_initial.clone()],
                &filament_exact::Cancel::new()
            ),
            &counterexample,
        ),
        Ok(RefinementTraceSettlement::Reproduced {
            failure: RefinementFailure::AbstractClockGuard { .. },
            ..
        })
    ));
}

/// FR-900-AC-3: the first concrete delay crosses the abstract invariant at
/// `y = 3`; EN-6 chooses the first integer point beyond it, time 4.
#[trace("TC-2538", "FR-900-AC-3")]
#[test]
fn an_abstract_time_invariant_refutes_at_its_crossing_delay() {
    let concrete = document(&["x"], &[("send", &["inflight"])]);
    let abstract_model = renamed_package(
        &document(&["y"], &[("send", &["inflight"])]),
        "test/abstract",
    );
    let world = refining(
        &abstract_model,
        &concrete,
        &format!(
            "{DENSE}time A dense unit ms;\n\
             time invariant AbstractInvariant when {{ true }} {{ self.y <= 3 ms }}\n\
             post ASend using v on A::Call::send {{ self.inflight }}\n\
             pre MSend using v on M::Call::send {{ self.x >= 0 ms }}\n\
             post MSent using v on M::Call::send {{ self.inflight }}\n{}",
            refinement("self.inflight")
        ),
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let TimedSafetyOutcome::Violated { counterexample, .. } = safety(&world) else {
        panic!("the abstract time invariant refutes the refinement");
    };
    assert!(matches!(
        counterexample.refinement.as_ref(),
        Some(RefinementFailure::AbstractTimeInvariant { .. })
    ));
    assert_eq!(
        counterexample.prefix[0].delay,
        Some(Rational::from_integer(Integer::from(4_i64)))
    );
    assert!(matches!(
        replay(&world, &counterexample),
        RefinementTraceSettlement::Reproduced {
            failure: RefinementFailure::AbstractTimeInvariant { .. },
            ..
        }
    ));
}

/// FR-900-AC-4: a derived abstract clock cannot be assigned by a field row.
#[trace("TC-2539", "FR-900-AC-4")]
#[test]
fn a_field_row_cannot_map_an_abstract_clock() {
    let treq2 = renamed_package(&treq(), "test/treq2");
    let mapping =
        refinement("self.inflight").replace("late = self.late;", "late = self.late; x = self.x;");
    let Err(refusals) = refining(
        &treq2,
        &treq(),
        &format!("{DENSE}time A dense unit ms;\n{CONTRACTS}{mapping}"),
    ) else {
        panic!("a field row cannot assign an abstract clock");
    };
    assert!(refusals.iter().any(|(code, cause, message)| {
        code == "invalid_model_binding" && cause == "malformed-declaration" && message.contains("x")
    }));
}

/// FR-430-AC-1: `TReq` refines `Req`, and EN-6's product holds. Its edges
/// are the discrete steps only: from `sent = false` and `x >= 0`, `send` at
/// `x >= 1` reaches `sent = true` and `x >= 1`, and `send` again is covered
/// by that state; no delay is an edge, so `check_step` runs for `send`
/// alone.
#[trace("TC-1170", "FR-430-AC-1")]
#[test]
fn the_safety_half_of_a_timed_refinement_holds_on_the_zone_product() {
    let world = unit("self.inflight").unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let TimedSafetyOutcome::Holds { stats, .. } = safety(&world) else {
        panic!("the safety half holds");
    };
    assert_eq!((stats.symbolic_states, stats.retained_edges), (2, 2));
}

/// FR-430 "Timed refinement": `check_step` runs on each discrete edge. With
/// `send` mapped to `stutter`, its edge changes the mapped `sent`, so the
/// half is violated at position 1, after the least admissible delay 1.
#[trace("TC-1170", "FR-430-AC-1")]
#[test]
fn a_discrete_edge_that_fails_check_step_refutes_after_its_delay() {
    let body = refinement("self.inflight").replace("-> A::Call::send(self)", "-> stutter");
    let world = refining(&req(), &treq(), &format!("{DENSE}{CONTRACTS}{body}"))
        .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let TimedSafetyOutcome::Violated { counterexample, .. } = safety(&world) else {
        panic!("the safety half is violated");
    };
    assert_eq!(
        steps(&counterexample),
        [("send".to_owned(), Rational::from_integer(1_i64.into()))]
    );
    assert!(
        matches!(
            counterexample.refinement,
            Some(RefinementFailure::StutterChanged { position: 1 })
        ),
        "{:?}",
        counterexample.refinement
    );
}

/// FR-430-AC-2's `TReq` with `trap` (here `late`): `send` resets `x`;
/// `enter` (precondition `sent`, guard `x >= 1`) sets `trap` and resets
/// `x`; `undo` (precondition `trap and sent`) clears `sent`. `trap` maps to
/// the abstract `late`, which stays false: the trap is no abstract state.
/// With `trapped`, the time invariant `when self.late { x <= 0 }`.
fn trap_undo(trapped: bool) -> Refining {
    let model = document(
        &["x"],
        &[
            ("send", &["inflight", "x"]),
            ("enter", &["late", "x"]),
            ("undo", &["inflight"]),
        ],
    );
    let contracts = "post ASend using v on A::Call::send { self.inflight }\n\
         pre MSend using v on M::Call::send { self.x >= 1 ms }\n\
         post MSent using v on M::Call::send { self.inflight and self.x = 0 ms }\n\
         pre MEnter using v on M::Call::enter { self.inflight and self.x >= 1 ms }\n\
         post MEntered using v on M::Call::enter { self.late and self.x = 0 ms }\n\
         pre MUndo using v on M::Call::undo { self.late and self.inflight }\n\
         post MUndone using v on M::Call::undo { not self.inflight }\n";
    let body = refinement("self.inflight")
        .replace("late = self.late", "late = false")
        .replace(
            "step M::Call::send -> A::Call::send(self);",
            "step M::Call::send -> A::Call::send(self);\n\
             step M::Call::enter -> stutter;\nstep M::Call::undo -> stutter;",
        );
    let trap = if trapped {
        "time invariant Trap when { self.late } { self.x <= 0 ms }\n"
    } else {
        ""
    };
    refining(&req(), &model, &format!("{DENSE}{contracts}{trap}{body}"))
        .unwrap_or_else(|refusals| panic!("{refusals:?}"))
}

/// FR-145 over time (FSpec FR-430): `world`'s refinement counterexample
/// `payload` replayed through FR-241's exact delays.
pub(crate) fn replay(
    world: &Refining,
    payload: &TemporalCounterexample,
) -> RefinementTraceSettlement {
    replay_attempt(world, payload).expect("the counterexample replays")
}

/// The raw FR-145 settlement, preserving refusal when an altered trace is
/// inadmissible under the concrete timed model.
pub(crate) fn replay_attempt(
    world: &Refining,
    payload: &TemporalCounterexample,
) -> Result<RefinementTraceSettlement, fsl_replay::ReplayRefusal> {
    replay_timed_refinement_trace(
        &replay_request(
            world,
            world.abstract_initials.clone(),
            &filament_exact::Cancel::new(),
        ),
        payload,
    )
}

/// FR-430-AC-2: without the time invariant, the safety half is violated by
/// `send` after delay 1, `enter` after delay 1 and `undo` after delay 0,
/// failing at position 3, and the counterexample replays through FR-241's
/// delays. With it, the only pre-state points of `undo` (trap set, `x = 0`)
/// reach no time-divergent continuation, so the failing edge does not
/// refute (ADR-026 TV-1) and the half holds, while the time-lock-freedom
/// item of that model is refuted. The same counterexample replayed over the
/// trapped model reproduces the failing step but settles inconclusive,
/// since its pre-state point is time-locked.
#[trace("TC-1170", "FR-430-AC-2")]
#[test]
fn a_failing_undo_refutes_only_where_time_can_diverge() {
    let free = trap_undo(false);
    let TimedSafetyOutcome::Violated { counterexample, .. } = safety(&free) else {
        panic!("without the invariant the half is violated");
    };
    let one = Rational::from_integer(1_i64.into());
    assert_eq!(
        steps(&counterexample),
        [
            ("send".to_owned(), one.clone()),
            ("enter".to_owned(), one),
            ("undo".to_owned(), Rational::from_integer(0_i64.into())),
        ]
    );
    assert_eq!(
        counterexample.refinement,
        Some(RefinementFailure::StutterChanged { position: 3 })
    );
    assert!(
        matches!(
            replay(&free, &counterexample),
            RefinementTraceSettlement::Reproduced {
                failure: RefinementFailure::StutterChanged { position: 3 },
                ..
            }
        ),
        "{:?}",
        replay(&free, &counterexample)
    );

    let trapped = trap_undo(true);
    let outcome = safety(&trapped);
    assert!(
        matches!(outcome, TimedSafetyOutcome::Holds { .. }),
        "{outcome:?}"
    );
    let time_lock = time_lock_of(&trapped);
    assert!(
        matches!(time_lock, ZoneCheckOutcome::Violated { .. }),
        "{time_lock:?}"
    );
    assert!(
        matches!(
            replay(&trapped, &counterexample),
            RefinementTraceSettlement::Inconclusive(_)
        ),
        "{:?}",
        replay(&trapped, &counterexample)
    );
}

/// FR-145 over time: a counterexample whose delay breaks a guard is
/// refused, as FR-237 refuses it, before any refinement check runs.
#[trace("TC-1170", "FR-430-AC-2")]
#[test]
fn a_timed_refinement_counterexample_with_an_early_step_is_refused() {
    let free = trap_undo(false);
    let TimedSafetyOutcome::Violated {
        mut counterexample, ..
    } = safety(&free)
    else {
        panic!("the half is violated");
    };
    counterexample.prefix[0].delay = Some(Rational::from_integer(0_i64.into()));
    assert!(replay_timed_refinement_trace(
        &replay_request(
            &free,
            vec![free.abstract_initial.clone()],
            &filament_exact::Cancel::new()
        ),
        &counterexample,
    )
    .is_err());
}

/// FR-430-AC-1: a clock read in a step row is refused at the read.
#[trace("TC-1170", "FR-430-AC-1")]
#[test]
fn a_clock_read_in_a_step_row_is_refused_at_the_read() {
    let body = refinement("self.inflight").replace("A::Call::send(self)", "A::Call::send(self.x)");
    let Err(refusals) = refining(&req(), &treq(), &format!("{DENSE}{CONTRACTS}{body}")) else {
        panic!("a clock read in a step row is refused");
    };
    assert_eq!(
        refusals,
        [(
            "unsupported_construct".to_owned(),
            "expression-form".to_owned(),
            "self.x".to_owned()
        )]
    );
}

/// A field `name: type_ref` of the package record `owner`.
fn record_field(owner: &str, name: &str, type_ref: &str) -> Json {
    let mut field = wire_field(name, type_ref);
    field["identity"] = json!(ident(&format!("{owner}/{name}")));
    field
}

/// `TReq` whose `Call` also holds `t: Timer`, the package record `Timer {
/// x: Clock; n: Boolean }`, and `note: Note`, the record `Note { x: Boolean
/// }` whose `x` is no clock.
fn treq_with_records() -> Vec<u8> {
    const CLOCK: &str = "ix://filament/native/Clock";
    const BOOLEAN: &str = "ix://filament/native/Boolean";
    let mut document: Json = serde_json::from_slice(&treq()).expect("JSON");
    let types = document["types"].as_array_mut().expect("types");
    types.push(wire_type(
        &ident("Timer"),
        "value_record",
        json!({"fields": [record_field("Timer", "x", CLOCK), record_field("Timer", "n", BOOLEAN)]}),
    ));
    types.push(wire_type(
        &ident("Note"),
        "value_record",
        json!({"fields": [record_field("Note", "x", BOOLEAN)]}),
    ));
    let fields = types[1]["fields"].as_array_mut().expect("Call fields");
    fields.push(wire_field("t", &ident("Timer")));
    fields.push(wire_field("note", &ident("Note")));
    document["constructs"]
        .as_array_mut()
        .expect("constructs")
        .push(json!({"kind": {"module": PACKAGE, "name": "value_record"},
            "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record", "members": {},
                "meaning": meaning::RECORD_VALUE_TYPE}}));
    serde_json::to_vec(&document).expect("JSON")
}

/// The refusals of the unit over [`treq_with_records`] whose mapping row
/// is `inflight = {row}`, with the declarations `declarations`.
fn record_row(declarations: &str, row: &str) -> Result<(), Vec<(String, String, String)>> {
    refining(
        &req(),
        &treq_with_records(),
        &format!("{DENSE}{CONTRACTS}{declarations}{}", refinement(row)),
    )
    .map(|_| ())
}

/// FSpec FR-430 over FR-230's clock places: a row's read is a clock read by
/// its place path from the concrete object, not by its field name. A data
/// field of a clock-bearing record (`self.t.n`) and a record field named
/// like a clock that is no clock place (`self.note.x`) are admitted; the
/// clock place `self.t.x` is refused at the read.
#[trace("TC-1170", "FR-430-AC-1")]
#[test]
fn a_rows_clock_read_is_found_by_its_place_path() {
    assert_eq!(record_row("", "self.t.n"), Ok(()));
    assert_eq!(record_row("", "self.note.x"), Ok(()));
    assert_eq!(
        record_row("", "self.t.x >= 1 ms"),
        Err(vec![(
            "unsupported_construct".to_owned(),
            "expression-form".to_owned(),
            "self.t.x".to_owned()
        )])
    );
}

/// FSpec FR-430 over FR-230's clock-reading declarations: a row calling a
/// predicate or a function that reads a clock refuses `expression-form`
/// at the call, the read, never `ill_typed`.
#[trace("TC-1170", "FR-430-AC-1")]
#[test]
fn a_clock_read_through_a_predicate_or_function_is_refused_at_the_call() {
    let near = "predicate near using v(c: Clock, b: Quantity<ms>): Boolean { c <= b }\n";
    let pick = "function pick using v(a: Clock, b: Clock, left: Boolean): Clock pure \
                { if left then a else b }\n";
    for (declarations, row, at) in [
        (near, "near(self.x, 3 ms)", "near(self.x, 3 ms)"),
        (
            pick,
            "pick(self.x, self.x, true) >= 1 ms",
            "pick(self.x, self.x, true)",
        ),
    ] {
        assert_eq!(
            record_row(declarations, row),
            Err(vec![(
                "unsupported_construct".to_owned(),
                "expression-form".to_owned(),
                at.to_owned()
            )]),
            "{row}"
        );
    }
}

/// FR-430-AC-6's model: `TReq` with `trap` (here `late`) and `dead` (here
/// `retried`); `send` (precondition `not dead`, guard `x >= 1`) resets
/// `x`; `enter` (precondition `sent and not dead`, guard `x >= 1`) sets
/// `trap` and resets `x`; `undo` (precondition `trap and sent and not
/// dead`, guard `x <= 0`) clears `sent` and, with `dead`, sets `dead` under
/// the time invariant `when self.dead { x <= 0 }`. `trap` and `dead` map
/// to the abstract `late` and `retried`, which stay false.
pub(crate) fn dead_undo(dead: bool) -> Refining {
    undo_world(dead, dead)
}

/// FR-430-AC-6's model with `undo` setting `dead` when `retried`, under
/// the time invariant `when self.dead { x <= 0 }` when `invariant`: with
/// `retried` and no invariant, `undo`'s post-state is time-divergent.
pub(crate) fn undo_world(retried: bool, invariant: bool) -> Refining {
    undo_world_with(retried, invariant, false)
}

/// [`dead_undo`] with a further operation `idle`, enabled once `retried`
/// holds and changing nothing, so the time-locked entry node `undo` reaches
/// has an edge of its own: a step inside the locked region.
pub(crate) fn dead_undo_with_idle() -> Refining {
    undo_world_with(true, true, true)
}

fn undo_world_with(retried: bool, invariant: bool, idle: bool) -> Refining {
    let mut operations: Vec<(&str, &[&str])> = vec![
        ("send", &["inflight", "x"]),
        ("enter", &["late", "x"]),
        ("undo", &["inflight", "retried"]),
    ];
    if idle {
        operations.push(("idle", &["retried"]));
    }
    let model = document(&["x"], &operations);
    let idle_contracts = if idle {
        "pre MIdle using v on M::Call::idle { self.retried }\n\
         post MIdled using v on M::Call::idle { self.retried }\n"
    } else {
        ""
    };
    let undone = if retried {
        "not self.inflight and self.retried"
    } else {
        "not self.inflight and not self.retried"
    };
    let invariant = if invariant {
        "time invariant Dead when { self.retried } { self.x <= 0 ms }\n"
    } else {
        ""
    };
    let contracts = format!(
        "post ASend using v on A::Call::send {{ self.inflight }}\n\
         pre MSend using v on M::Call::send {{ not self.retried and self.x >= 1 ms }}\n\
         post MSent using v on M::Call::send {{ self.inflight and self.x = 0 ms }}\n\
         pre MEnter using v on M::Call::enter {{ self.inflight and not self.retried and self.x >= 1 ms }}\n\
         post MEntered using v on M::Call::enter {{ self.late and self.x = 0 ms }}\n\
         pre MUndo using v on M::Call::undo {{ self.late and self.inflight and not self.retried and self.x <= 0 ms }}\n\
         post MUndone using v on M::Call::undo {{ {undone} }}\n{idle_contracts}{invariant}"
    );
    let body = refinement("self.inflight")
        .replace("late = self.late", "late = false")
        .replace("retried = self.retried", "retried = false")
        .replace(
            "step M::Call::send -> A::Call::send(self);",
            "step M::Call::send -> A::Call::send(self);\n\
             step M::Call::enter -> stutter;\nstep M::Call::undo -> stutter;",
        )
        .replace(
            "step M::Call::undo -> stutter;",
            if idle {
                "step M::Call::undo -> stutter;\nstep M::Call::idle -> stutter;"
            } else {
                "step M::Call::undo -> stutter;"
            },
        );
    refining(&req(), &model, &format!("{DENSE}{contracts}{body}"))
        .unwrap_or_else(|refusals| panic!("{refusals:?}"))
}

/// The time-lock-freedom item of `world`'s concrete model.
fn time_lock_of(world: &Refining) -> ZoneCheckOutcome<&'static str> {
    let system = ModelSystem::new(world.concrete_request()).expect("the system admits");
    let timed = TimedSystem::new(&system, "M").expect("a timed subject");
    check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::TimeLockFreedom,
            obligation: ItemObligation {
                subject: "timed-refinement",
                kind: ObligationKind::TimeLockFreedom,
                reductions: ObligationReductions::default(),
            },
            limits: ZoneCheckLimits::default(),
            reductions: &Reductions::default(),
        },
        &Cancel::new(),
    )
    .expect("EN-6 takes the item")
}

/// FR-430-AC-6 (ADR-026 TV-1 read at the step's post-state): the `undo`
/// edge fails from a pre-state (trap and `sent` set, `x = 0`) whose
/// behaviour can still diverge, but its post-state (`dead` set, `x = 0`)
/// has no time-divergent continuation, so the half holds and the
/// time-lock-freedom item is refuted. The variant whose `undo` leaves
/// `dead` false refutes: `send` after delay 1, `enter` after delay 1,
/// `undo` after delay 0, `StutterChanged` at position 3, its last point in
/// the post-state of `undo`, replaying through FR-241 and CT-3.
#[trace("TC-1170", "FR-430-AC-6")]
#[test]
fn a_failing_step_refutes_only_where_its_post_state_can_diverge() {
    let dead = dead_undo(true);
    let outcome = safety(&dead);
    assert!(
        matches!(outcome, TimedSafetyOutcome::Holds { .. }),
        "{outcome:?}"
    );
    assert!(
        matches!(time_lock_of(&dead), ZoneCheckOutcome::Violated { .. }),
        "the time-lock-freedom item is refuted"
    );
    let live = dead_undo(false);
    let TimedSafetyOutcome::Violated { counterexample, .. } = safety(&live) else {
        panic!("the failing undo refutes where time runs on");
    };
    let one = Rational::from_integer(1_i64.into());
    assert_eq!(
        steps(&counterexample),
        [
            ("send".to_owned(), one.clone()),
            ("enter".to_owned(), one),
            ("undo".to_owned(), Rational::from_integer(0_i64.into())),
        ]
    );
    assert_eq!(
        counterexample.refinement,
        Some(RefinementFailure::StutterChanged { position: 3 })
    );
    assert!(matches!(
        replay(&live, &counterexample),
        RefinementTraceSettlement::Reproduced { .. }
    ));
}

/// FR-430-AC-7 (FSpec FR-430 "A failing initial state"): a concrete
/// initial `sent = false` under an abstract initial `sent = true` is
/// `Violated` with `InitialNotAbstract{initial: 0}` and an empty prefix,
/// and replays. With the time invariant `when true { x <= 0 }` and no
/// operation enabled, the initial state is time-locked, the failure does
/// not refute and the half settles TD-6's `NoAdmittedBehaviour`.
#[trace("TC-1170", "FR-430-AC-7")]
#[test]
fn a_failing_initial_state_refutes_only_where_it_can_diverge() {
    let unit = |locked: bool| {
        let invariant = if locked {
            "time invariant Stuck when { true } { self.x <= 0 ms }\n"
        } else {
            ""
        };
        refining_from(
            &req(),
            &treq(),
            &format!(
                "{DENSE}{CONTRACTS}{invariant}{}",
                refinement("self.inflight")
            ),
            true,
        )
        .unwrap_or_else(|refusals| panic!("{refusals:?}"))
    };
    let free = unit(false);
    let TimedSafetyOutcome::Violated { counterexample, .. } = safety(&free) else {
        panic!("the initial state is no abstract one");
    };
    assert!(counterexample.prefix.is_empty());
    assert_eq!(
        counterexample.refinement,
        Some(RefinementFailure::InitialNotAbstract { initial: 0 })
    );
    assert!(matches!(
        replay(&free, &counterexample),
        RefinementTraceSettlement::Reproduced { .. }
    ));
    let outcome = safety(&unit(true));
    assert!(
        matches!(
            outcome,
            TimedSafetyOutcome::Undecided {
                cause: TimedRefinementUndecided::Zone(ZoneUndecided::NoAdmittedBehaviour),
                ..
            }
        ),
        "{outcome:?}"
    );
}

/// FR-430-AC-7: an `Undetermined` step verdict is no refutation and TV-1
/// does not read it. The unread history field `writes: Int[0, 1]`,
/// counting `send`s, leaves the range at the second `send`, and the half
/// returns `Undecided(Undetermined)` both where that step's post-state
/// diverges and where the time invariant `when self.inflight { x <= 0 }`
/// time-locks it.
#[trace("TC-1170", "FR-430-AC-7")]
#[test]
fn an_undetermined_step_is_undecided_whatever_its_post_state() {
    let history =
        "history M::Call.writes : Int[0, 1] = 0 { on M::Call::send : pre(self.writes) + 1; }\n";
    for locked in [false, true] {
        let (guard, invariant) = if locked {
            (
                "(not self.inflight and self.x >= 1 ms) or self.inflight",
                "time invariant Hold when { self.inflight } { self.x <= 0 ms }\n",
            )
        } else {
            ("self.x >= 1 ms", "")
        };
        let contracts = format!(
            "post ASend using v on A::Call::send {{ self.inflight }}\n\
             pre MSend using v on M::Call::send {{ {guard} }}\n\
             post MSent using v on M::Call::send {{ self.inflight and self.x = 0 ms }}\n{invariant}"
        );
        let body = refinement("self.inflight").replace(
            "step M::Call::send",
            &format!("{history}step M::Call::send"),
        );
        let model = document(&["x"], &[("send", &["inflight", "x"])]);
        let world = refining(&req(), &model, &format!("{DENSE}{contracts}{body}"))
            .unwrap_or_else(|refusals| panic!("{refusals:?}"));
        let outcome = safety(&world);
        assert!(
            matches!(
                outcome,
                TimedSafetyOutcome::Undecided {
                    cause: TimedRefinementUndecided::Undetermined(_),
                    ..
                }
            ),
            "locked {locked}: {outcome:?}"
        );
    }
}

/// The record `analyze` settles for `world`'s one refinement on EN-6,
/// through `timed_refinement_item` and FR-145's replay over FR-241's delays.
pub(crate) fn analyzed(world: &Refining) -> fsl_analyze::analyze::AnalyzeRecord {
    analyzed_with_reference_budget(world, None).0
}

fn analyzed_with_reference_budget(
    world: &Refining,
    reference_budget: Option<(
        std::sync::Arc<std::sync::Mutex<fsl_package::NativeJoinBudget>>,
        filament_semantic_value::identity_limits::IdentityLimits,
    )>,
) -> (
    fsl_analyze::analyze::AnalyzeRecord,
    fsl_foundation::budget::OutputAdmission,
) {
    use fsl_analyze::analyze::{
        analyze_items, timed_refinement_item, Engines, TimedRefinementItem,
    };
    let mut request = safety_request(world);
    if let Some((budget, identity)) = reference_budget {
        request.concrete.input = request
            .concrete
            .input
            .with_reference_budget(budget, identity);
    }
    let replay_cancel = Cancel::new();
    let mut replay = replay_request(world, vec![world.abstract_initial.clone()], &replay_cancel);
    replay.subject.concrete = fsl_replay::checked_subject(&request.concrete, Vec::new())
        .expect("the original timed subject and its reference ledger");
    let mut certificate = certificate_request(world);
    certificate.subject = fsl_replay::checked_subject(&request.concrete, Vec::new())
        .expect("the certificate retains the same reference ledger");
    let item = TimedRefinementItem {
        request,
        certificate,
        certificate_limits: fsl_replay::CertificateCheckLimits::default(),
        replay: Box::new(move |payload, _cancel, _owner| {
            replay_timed_refinement_trace(&replay, payload)
        }),
    };
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let mut records = analyze_items(
        &Engines::fsl().expect("the layer-A manifests register"),
        vec![timed_refinement_item(
            fsl_foundation::RequestIndex::new(0),
            item,
        )],
        &replay_cancel,
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");
    assert_eq!(records.len(), 1);
    (records.remove(0), output_admission)
}

#[test]
#[trace("FR-940-AC-61", "FR-277-AC-14", "FR-430-AC-1")]
#[trace("FSpec-FR-181-AC-21")]
fn timed_refinement_backend_output_uses_original_runtime_and_caller_policy() {
    use filament_semantic_value::identity_limits::IdentityLimits;
    let body = refinement("self.inflight").replace("-> A::Call::send(self)", "-> stutter");
    let world = refining(&req(), &treq(), &format!("{DENSE}{CONTRACTS}{body}"))
        .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let original = analyzed(&world);
    let original_trace = original
        .counterexample()
        .expect("native replayed trace")
        .clone();
    let budget = std::sync::Arc::new(std::sync::Mutex::new(
        fsl_package::V2ReadLimits::fixture().native_join_budget(),
    ));
    let (record, _output_admission) =
        analyzed_with_reference_budget(&world, Some((budget, IdentityLimits::default())));
    assert!(matches!(
        record.terminal().expect("settled").value(),
        fsl_replay::TerminalValue::Refuted
    ));
    assert_eq!(record.counterexample(), Some(&original_trace));
    let (_, counterexamples) = fsl_analyze::analyze::split_records(vec![record], &world.package);
    let [found] = counterexamples.as_slice() else {
        panic!("one refutation");
    };
    let wire = found.wire.as_ref().expect("backend trace");
    let prefix = wire["prefix"].as_array().expect("prefix");
    assert!(!prefix.is_empty(), "{wire}");
    assert_eq!(
        prefix[0]["transition"]["receiver"]["object_type"],
        json!({"owner_effective_type": null, "original": {
            "package": "test/timed", "node": "ix://test/timed/Call"}}),
        "{wire}"
    );
    let budget = std::sync::Arc::new(std::sync::Mutex::new(
        fsl_package::V2ReadLimits::fixture().native_join_budget(),
    ));
    let (limited, _output_admission) =
        analyzed_with_reference_budget(&world, Some((budget, IdentityLimits { input_bytes: 1 })));
    assert!(
        limited.reference_output_error.is_some(),
        "original output refusal retained"
    );
    assert!(matches!(
        limited.terminal().expect("settled").value(),
        fsl_replay::TerminalValue::Incomplete(fsl_replay::IncompleteCause::LimitReached {
            limit: fsl_replay::ModelCheckLimit::IdentityInputBytes,
            value: 1,
            ..
        })
    ));
}

/// FR-430-AC-1 and FR-144 end to end (TC-1170): the `TReq` refinement with
/// `send` mapped to `stutter` runs on EN-6 through `analyze` and settles
/// `refuted` once its counterexample replays. The holding `TReq` settles
/// `Proved{ZoneCertified, Certified}` on EN-6, once FR-245 accepts its
/// refinement-form certificate (FR-430-AC-8).
#[trace("TC-1170", "FR-430-AC-1")]
#[trace("TC-1170", "FR-430-AC-8")]
#[test]
fn a_timed_refinement_settles_on_en6_through_analyze() {
    use fsl_analyze::analyze::Settlement;
    use fsl_analyze::zone_check::manifest::BACKEND_ID;
    use fsl_replay::{Certification, ProofBasis, TerminalValue};

    let body = refinement("self.inflight").replace("-> A::Call::send(self)", "-> stutter");
    let violated = refining(&req(), &treq(), &format!("{DENSE}{CONTRACTS}{body}"))
        .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let (record, mut output_admission) = analyzed_with_reference_budget(&violated, None);
    let terminal = record.terminal().expect("a terminal record");
    assert!(matches!(terminal.value(), TerminalValue::Refuted));
    assert_eq!(
        terminal.backend().map(fsl_foundation::BackendId::as_str),
        Some(BACKEND_ID)
    );
    // The refuted item is spelled with FR-379's `refinement_failure`, its
    // timed steps carrying their delays, and `analyze` writes it.
    let (mut terminals, counterexamples) =
        fsl_analyze::analyze::split_records(vec![record], &violated.package);
    let [item] = counterexamples.as_slice() else {
        panic!("one refuted item");
    };
    let wire = item
        .wire
        .as_ref()
        .expect("a timed refinement failure is spelled");
    assert!(
        wire["refinement_failure"]["kind"].is_string(),
        "the failure kind: {wire}"
    );
    let document = fsl_analyze::analyze::analyze_document(
        &mut terminals,
        &counterexamples,
        &mut output_admission,
    )
    .expect("the refuted item carries its counterexample");
    let written = serde_json::to_value(&document).expect("serializes");
    assert_eq!(written["items"][0]["counterexample"], *wire);

    let holds = unit("self.inflight").unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let record = analyzed(&holds);
    let Settlement::Terminal(terminal) = &record.settlement else {
        panic!("a terminal record: {:?}", record.settlement);
    };
    assert!(matches!(
        terminal.value(),
        TerminalValue::Proved {
            basis: ProofBasis::ZoneCertified,
            certification: Certification::Certified,
        }
    ));
    assert_eq!(
        terminal.backend().map(fsl_foundation::BackendId::as_str),
        Some(BACKEND_ID)
    );
}

/// FR-900-AC-7's abstract `TReq` with the clock `y` in place of `x`, in its
/// own package, so `y` is a field of `A`'s state object only.
fn abstract_treq_y() -> Vec<u8> {
    renamed_package(
        &document(&["y"], &[("send", &["inflight", "y"])]),
        "test/treq-abstract",
    )
}

/// FR-900's refinement unit with both models timed and `invariant` as its
/// one time invariant.
fn both_timed(invariant: &str) -> Result<Refining, Vec<(String, String, String)>> {
    refining(
        &abstract_treq_y(),
        &treq(),
        &format!(
            "{DENSE}time A dense unit ms;\n{CONTRACTS}{invariant}\n{}",
            refinement("self.inflight")
        ),
    )
}

/// FR-900-AC-7 (FR-230 "Owning time source"): with two time sources, the
/// abstract-only invariant reads `y`, a field of `A`'s state object alone,
/// so `A` owns it and it is read on `A`'s clock.
#[trace("TC-2538", "FR-900-AC-7")]
#[test]
fn an_abstract_only_time_invariant_is_read_on_the_abstract_clock() {
    let world = both_timed("time invariant Bound when { true } { self.y <= 3 ms }")
        .unwrap_or_else(|refusals| panic!("the abstract invariant is admitted: {refusals:?}"));
    let models = world.package.graph().timed_models();
    let abstract_model = models
        .iter()
        .find(|model| model.model() == "A")
        .expect("A is a timed model");
    let bound = abstract_model
        .invariants()
        .iter()
        .find(|invariant| invariant.name() == "Bound")
        .expect("A holds Bound");
    let clocks: Vec<&str> = bound
        .bounds()
        .iter()
        .map(|constraint| {
            abstract_model
                .clock(constraint.clock())
                .expect("a clock of A")
                .name()
        })
        .collect();
    assert_eq!(clocks, ["y"]);
    let concrete_model = models
        .iter()
        .find(|model| model.model() == "M")
        .expect("M is a timed model");
    assert!(
        concrete_model
            .invariants()
            .iter()
            .all(|invariant| invariant.name() != "Bound"),
        "Bound is A's alone"
    );
}

/// FR-900-AC-8 (FR-230 "Owning time source"): an invariant whose reads name
/// the objects of both timed models has no single owning source.
#[trace("TC-2538", "FR-900-AC-8")]
#[test]
fn a_time_invariant_reading_both_timed_models_is_ambiguous() {
    let Err(refusals) = both_timed(
        "time invariant Both when { exists(c in M::calls : c.inflight) and \
         exists(d in A::calls : d.inflight) } { self.x <= 3 ms }",
    ) else {
        panic!("an invariant over both timed models is refused");
    };
    assert_eq!(
        refusals,
        [(
            "ambiguous_declaration".to_owned(),
            "ambiguous-name".to_owned(),
            "A::calls".to_owned()
        )]
    );
}
