// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clock ranks retain a fixed DBM dimension while each state names its own slots.

use super::*;
use crate::timed_world::{refining, renamed_package, wire_type};
use crate::zone_search::{proved, Checkable, SUBJECT};
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::zone_check::{
    check_timed_model, ZoneCheckItem, ZoneCheckLimit, ZoneCheckRequest, ZoneStop,
};
use fsl_eval::simulation::model::TimedSystem;
use fsl_replay::{
    ZoneCertificate, ZoneCertificateVerdict, ZoneCertificateWire as _, ZoneCertificateWireError,
};
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use serde_json::{json, Value};
use std::num::NonZeroU64;

fn shape() -> Value {
    json!({"lower":0, "ordered":true, "unique":false})
}

fn bare_rows(document: &[u8]) -> Vec<u8> {
    let mut model: Value = serde_json::from_slice(document).unwrap();
    let mut ticks = wire_type(
        &ident("Ticks"),
        "sequence",
        json!({"items":"ix://filament/native/Clock"}),
    );
    ticks["kind"] = json!("sequence");
    model["types"].as_array_mut().unwrap().push(ticks);
    let mut rows = wire_field("g", &ident("Ticks"));
    rows["multiplicity"] = shape();
    model["types"][1]["fields"]
        .as_array_mut()
        .unwrap()
        .push(rows);
    model.to_string().into_bytes()
}

#[trace("FR-230-AC-78")]
#[test]
fn nested_initial_budget_stops_before_the_first_live_excess() {
    let world = world_holding(
        &bare_rows(&document(&[], &[("work", &[])])),
        INFINITE,
        &format!("{DENSE}pre Work using v on M::Call::work {{ true }}\n"),
        &json!({}),
    );
    let system = world.system();
    let timed = TimedSystem::with_max_clocks(&system, "M", NonZeroU64::MIN).unwrap();
    for (states, expected) in [
        (1, ZoneCheckLimit::MaxSymbolicStates(1)),
        (10, ZoneCheckLimit::MaxClocks(1)),
    ] {
        let outcome = check_timed_model(
            ZoneCheckRequest {
                subject: &timed,
                item: ZoneCheckItem::DeadlockFreedom,
                obligation: ItemObligation {
                    subject: SUBJECT,
                    kind: ObligationKind::DeadlockFreedom,
                    reductions: Default::default(),
                },
                limits: ZoneCheckLimits {
                    max_symbolic_states: states,
                    ..Default::default()
                },
                reductions: &Default::default(),
            },
            &Cancel::new(),
        )
        .unwrap();
        assert!(
            matches!(outcome, ZoneCheckOutcome::Stopped { cause: ZoneStop::LimitReached(limit), .. } if limit == expected),
            "{outcome:?}"
        );
    }
}

#[trace("FR-230-AC-78")]
#[test]
fn nested_abstract_clock_banks_cannot_use_static_refinement_blocks() {
    use crate::timed_refinement::{refinement, safety_request};
    use fsl_analyze::zone_check::{
        check_timed_refinement, TimedRefinementRefusal, ZoneCheckRefusal,
    };
    let concrete = document(&["x"], &[("send", &["inflight"])]);
    let abstract_model = renamed_package(
        &bare_rows(&document(&[], &[("send", &["inflight"])])),
        "test/abstract",
    );
    let world = refining(
        &abstract_model,
        &concrete,
        &format!(
        "{DENSE}time A dense unit ms;\npost ASend using v on A::Call::send {{ self.inflight }}\n\
        pre MSend using v on M::Call::send {{ self.x >= 1 ms }}\n\
        post MSent using v on M::Call::send {{ self.inflight }}\n{}", refinement("self.inflight")
    ),
    )
    .unwrap_or_else(|reasons| panic!("{reasons:?}"));
    let outcome = check_timed_refinement(safety_request(&world), &Cancel::new());
    assert!(
        matches!(
            outcome,
            Err(TimedRefinementRefusal::Zone(
                ZoneCheckRefusal::CarriedClocks
            ))
        ),
        "{:?}",
        outcome.err()
    );
}

// As in ticker_with, the undefined atom needs a kernel-mode function.
fn claim_world(model: &[u8], source: &str, extra: Value, mode: CheckMode) -> World {
    if matches!(mode, CheckMode::Linked) {
        return world_holding(model, INFINITE, source, &extra);
    }
    let source = format!(
        "function mod_defined using v(n: Int[0, 3]): Boolean pure {{ 6 mod n >= 0 }}\n{source}"
    );
    let mut world = crate::timed_world::world_with_mode(model, INFINITE, &source, mode);
    let bytes = world
        .documents
        .snapshots
        .get_mut(&world.initial[0])
        .unwrap();
    let mut snapshot: Value = serde_json::from_slice(bytes).unwrap();
    snapshot["populations"][0]["objects"][0]["fields"]
        .as_object_mut()
        .unwrap()
        .extend(extra.as_object().unwrap().clone());
    *bytes = snapshot.to_string().into_bytes();
    world
}

#[trace("FR-230-AC-78")]
#[test]
fn nested_initial_excess_precedes_safety_and_liveness_refutations() {
    use crate::zone_certificate::claim_within;
    for (body, mode) in [
        ("always holds(false)", CheckMode::Linked),
        (
            "always eventually holds(mod_defined(c.phase))",
            CheckMode::Kernel,
        ),
    ] {
        let open = claim_world(
            &bare_rows(&document(&[], &[("work", &[])])),
            &format!(
                r#"{DENSE}pre Work using v on M::Call::work {{ true }}
temporal Safe using inf over (c: M::Call) clock "model-steps" on origin {{ {body} }}
"#
            ),
            json!({}),
            mode,
        );
        let outcome = claim_within(&open, NonZeroU64::MIN);
        assert!(
            matches!(
                outcome,
                ZoneCheckOutcome::Stopped {
                    cause: ZoneStop::LimitReached(ZoneCheckLimit::MaxClocks(1)),
                    ..
                }
            ),
            "{body}: {outcome:?}"
        );
        let finite = snapshots_with_claim(false, true, false, body, mode);
        let witness = violated(claim_within(&finite, NonZeroU64::MIN));
        assert_eq!(witness.initial_state, 0);
        assert!(witness.prefix.is_empty());
        if matches!(mode, CheckMode::Kernel) {
            let CounterexampleKind::UndefinedEvaluation(read) = witness.kind else {
                panic!("expected undefined initial reading")
            };
            assert_eq!(read.site.position, 0);
            assert_eq!(
                read.cause,
                fsl_eval::temporal::UndefinedCause::Kernel(
                    filament_exact::Undefined::DivisionByZero
                )
            );
        } else {
            assert!(matches!(witness.kind, CounterexampleKind::Formula));
        }
    }
}

fn snapshots(trailing: bool, all: bool, parameter: bool) -> World {
    snapshots_with_claim(
        trailing,
        all,
        parameter,
        "always holds(true)",
        CheckMode::Linked,
    )
}

fn snapshots_with_claim(
    trailing: bool,
    all: bool,
    parameter: bool,
    body: &str,
    mode: CheckMode,
) -> World {
    let mut model: Value =
        serde_json::from_slice(&timers_document(1, &[("work", &[]), ("idle", &[])])).unwrap();
    let mut inner = model["types"][1]["fields"]
        .as_array_mut()
        .unwrap()
        .pop()
        .unwrap();
    let identity = ident("Holder/ts");
    inner["identity"] = json!(identity);
    inner["origin"]["generated"]["generatorIdentity"] = json!(identity);
    inner["origin"]["generated"]["inputIdentities"] = json!([identity]);
    inner["multiplicity"] = shape();
    model["types"].as_array_mut().unwrap().push(wire_type(
        &ident("Holder"),
        "value_record",
        json!({"fields":[inner]}),
    ));
    let mut outer = wire_field("hs", &ident("Holder"));
    outer["multiplicity"] = shape();
    let fields = model["types"][1]["fields"].as_array_mut().unwrap();
    fields.push(outer);
    if trailing {
        fields.push(wire_field("z", "ix://filament/native/Clock"));
    }
    // Both phases use the same guard and LU pair. Phase 1 enables the actual
    // clock argument. Phase 0 exercises a source edge with no arguments.
    let mut age = wire_field("age", "ix://filament/native/Clock");
    let identity = ident("Call/work/age");
    age["identity"] = json!(identity);
    age["origin"]["generated"]["generatorIdentity"] = json!(identity);
    age["origin"]["generated"]["inputIdentities"] = json!([identity]);
    model["types"][1]["operations"][0]["params"] = json!([age]);
    let mut world = claim_world(
        model.to_string().as_bytes(),
        &format!(
            r#"{DENSE}pre Work using v on M::Call::work {{ self.phase = 1 and size(self.hs) = 3 and age >= 5 ms }}
pre Idle using v on M::Call::idle {{ self.phase = 0 and size(self.hs) = 3 }}
temporal Safe using inf over (c: M::Call) clock "model-steps" on origin {{ {body} }}
"#
        ),
        json!({"hs":{"sequence":[]}}),
        mode,
    );
    if all {
        world = world.with_initial_states(&[(i64::from(parameter), false, false, false); 3]);
        let timer = json!({"record":{"type":ident("Timer"),"fields":{"n":{"integer":"1"}}}});
        let row = |timers: Value| json!({"record":{"type":ident("Holder"),"fields":{"ts":{"sequence":timers}}}});
        let full = row(json!([timer]));
        let empty = row(json!([]));
        for (index, rows) in [(1, json!([full])), (2, json!([empty, empty, full]))] {
            let bytes = world
                .documents
                .snapshots
                .get_mut(&world.initial[index])
                .unwrap();
            let mut snapshot: Value = serde_json::from_slice(bytes).unwrap();
            snapshot["populations"][0]["objects"][0]["fields"]["hs"]["sequence"] = rows;
            *bytes = snapshot.to_string().into_bytes();
        }
    }
    world
}

fn slots(row: &Value) -> Vec<String> {
    let place: Value = serde_json::from_str(row["clock"].as_str().unwrap()).unwrap();
    place["path"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|part| part["type"] == "slot")
        .map(|part| part["index"].as_str().unwrap().to_owned())
        .collect()
}

/// Stop at the restoration request for the first state key, after the
/// surrounding carrier has already consumed a nonempty work prefix.
struct KeyCharge {
    key_bytes: u64,
    seen: u64,
    cancel: Option<Cancel>,
}

impl filament_exact::Reservation for KeyCharge {
    fn reserve(&mut self, _: usize) -> Result<(), filament_exact::ReservationDenied> {
        Ok(())
    }
}

impl filament_exact::IntegerDecimalBudget for KeyCharge {
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        if units == self.key_bytes {
            assert!(self.seen > 0);
            if let Some(cancel) = &self.cancel {
                cancel.cancel(filament_exact::CancelCause::Requested);
            } else {
                return Err(filament_exact::ReservationDenied);
            }
        }
        self.seen += units;
        Ok(())
    }
}

fn check_resource_stops(
    world: &World,
    timed: &TimedSystem<'_, '_>,
    certificate: &ZoneCertificate<ItemObligation<serde_json::Value>>,
) {
    use fsl_eval::simulation::model::ModelKeyError;
    use fsl_replay::{ReferenceCodecError, ZoneCertificateReferenceError};
    let mut joins = fsl_package::NativeJoinBudget::new(10_000_000, 10_000_000);
    let catalog = fsl_package::ReferenceCatalog::from_checked_model(
        &world.package,
        timed.system().reference_model(),
        &mut joins,
    )
    .unwrap();
    let codec = fsl_replay::ReferenceCodec::new(&catalog, timed.system()).unwrap();
    for cancel_mid_key in [false, true] {
        let cancel = Cancel::new();
        let mut budget = KeyCharge {
            key_bytes: u64::try_from(certificate.nodes[0].state_key.as_bytes().len()).unwrap(),
            seen: 0,
            cancel: cancel_mid_key.then(|| cancel.clone()),
        };
        let mut scope = codec.scope(
            &mut budget,
            &cancel,
            usize::MAX,
            filament_canonical::Limits::new(1 << 20),
        );
        let error = certificate
            .to_wire_with_references(json!({}), Some(timed), &mut scope)
            .unwrap_err();
        let ZoneCertificateReferenceError::Reference(ReferenceCodecError::Key { pointer, source }) =
            error
        else {
            panic!("expected a typed layout stop, got {error:?}")
        };
        assert_eq!(pointer, "/nodes/0/state");
        assert_eq!(
            source,
            if cancel_mid_key {
                ModelKeyError::Cancelled(filament_exact::CancelCause::Requested)
            } else {
                ModelKeyError::Denied
            }
        );
    }
}

#[trace("FR-230-AC-78")]
#[test]
fn nested_zone_clock_argument_names_the_later_occupant() {
    use crate::zone_certificate::{claim_within, verdict_within};
    let world = snapshots(false, true, true);
    let max = NonZeroU64::MIN;
    let certificate = proved(claim_within(&world, max)).checked();
    let checked = verdict_within(&world, max, &certificate);
    assert!(
        matches!(checked, ZoneCertificateVerdict::Accepted),
        "{checked:?}"
    );
    let system = world.system();
    let timed = TimedSystem::with_max_clocks(&system, "M", max).unwrap();
    let wire = certificate.to_wire_with_source(json!({}), &timed).unwrap();
    let row = &wire["bounds"][1];
    assert_eq!(slots(row), ["2", "0"]);
    assert_eq!(
        certificate.lu_bounds.lower[0],
        Some(filament_exact::Integer::from(5_i64))
    );
    assert!(
        certificate.edges.iter().any(|edge| {
            edge.transition.as_ref().is_some_and(|step| {
                step.arguments().first().map(String::as_str) == row["clock"].as_str()
            })
        }),
        "the later occupant actually enables the guarded step"
    );
}

#[trace("FR-230-AC-78")]
#[test]
fn nested_zone_rows_follow_each_restored_shape_and_bank() {
    use crate::zone_certificate::{assert_verdict, claim_within, rejected, verdict_within};
    use fsl_replay::{CertificateLocus, CertificateMember, CertificateRule};

    let insufficient = rejected(
        CertificateRule::Malformed,
        CertificateLocus::CertificateMember(CertificateMember::Bounds),
    );
    for (max, trailing, all) in [(1, false, true), (2, true, true), (1, false, false)] {
        let world = snapshots(trailing, all, false);
        let system = world.system();
        let max = NonZeroU64::new(max).unwrap();
        let timed = TimedSystem::with_max_clocks(&system, "M", max).unwrap();
        let certificate = proved(claim_within(&world, max)).checked();
        let wire = certificate
            .to_wire_with_source(json!({}), &timed)
            .expect("source layout");
        let read = |wire: &Value| {
            ZoneCertificate::from_wire_with_source(wire, certificate.obligation.clone(), &timed)
        };
        let (restored, identity) = read(&wire).unwrap();
        assert_eq!(restored.lu_bounds.lower, certificate.lu_bounds.lower);
        assert_eq!(restored.lu_bounds.upper, certificate.lu_bounds.upper);
        assert_eq!(
            restored.to_wire_with_source(identity, &timed).unwrap(),
            wire
        );
        let verdict = |cert: &ZoneCertificate<ItemObligation<serde_json::Value>>| {
            verdict_within(&world, max, cert)
        };
        let checked = verdict(&restored);
        assert!(
            matches!(checked, ZoneCertificateVerdict::Accepted),
            "{checked:?}"
        );
        let rows = wire["bounds"].as_array().unwrap();
        if !all {
            assert!(rows.is_empty());
            continue;
        }
        let paths = rows.iter().map(slots).collect::<Vec<_>>();
        let first = vec!["0".to_owned(), "0".to_owned()];
        let last = vec!["2".to_owned(), "0".to_owned()];
        if trailing {
            assert_eq!(paths, [vec![], first, vec![], last, vec![]]);
            assert_eq!(timed.bank_start(1), Some(0));
            let mut split = restored;
            let bound = split.lu_bounds.lower[0].clone().expect("later guard");
            split.lu_bounds.lower[1] = Some(bound.add(&filament_exact::Integer::one()));
            assert_verdict(&verdict(&split), &insufficient);
            assert!(split.to_wire_with_source(json!({}), &timed).is_err());
            continue;
        }
        assert_eq!(paths, [first, last]);
        assert!(restored.edges.iter().any(|edge| edge.transition.is_some()
            && wire["nodes"][edge.from]["state"] == rows[1]["state"]));
        check_resource_stops(&world, &timed, &certificate);
        let reject = |wire: Value, pointer: &str| {
            assert!(
                matches!(read(&wire), Err(ZoneCertificateWireError::Shape(error)) if error.pointer == pointer)
            );
        };
        let mut stale = wire.clone();
        stale["bounds"][1]["clock"] = rows[0]["clock"].clone();
        reject(stale, "/bounds/1");
        let mut inconsistent = wire.clone();
        inconsistent["bounds"][1]["lower"] = rows[0]["upper"].clone();
        reject(inconsistent, "/bounds/1");
        let mut missing = wire.clone();
        missing["bounds"].as_array_mut().unwrap().pop();
        reject(missing, "/bounds/1");
        let mut extra = wire.clone();
        let mut row = rows[0].clone();
        row["state"] = wire["nodes"][0]["state"].clone();
        extra["bounds"].as_array_mut().unwrap().insert(0, row);
        reject(extra, "/bounds/0");
        let mut appended = wire.clone();
        appended["bounds"]
            .as_array_mut()
            .unwrap()
            .push(rows[1].clone());
        reject(appended, "/bounds");
        let mut weak = restored;
        assert!(weak.lu_bounds.lower[0].take().is_some());
        let weak_wire = weak.to_wire_with_source(json!({}), &timed).unwrap();
        assert_verdict(&verdict(&read(&weak_wire).unwrap().0), &insufficient);
    }
}
