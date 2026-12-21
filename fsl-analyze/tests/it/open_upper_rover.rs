// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dense liveness under the two Rover deadlines, through both analyze routes.

use fsl_foundation::Setting;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, analyze_under, label, package_selection, request_members, Fr290, Run, Workspace,
};

const SOURCE: &str = r#"
language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile tc = "filament.temporal.complete/v1";
profile t = "filament.temporal.timed/v1";
model Rover = "test/timed";
dimension Time;
unit s : Time = rational(1, 1);
unit ms : Time = rational(1, 1000) * s;
time Rover dense unit ms;

pre BrakeWhenDegraded using v on Rover::Rover::brake {
    self.phase = 0 and self.x >= 50 ms
}
post BrakeEntersSafeStop using v on Rover::Rover::brake {
    self.phase = 1 and self.x = 0 ms
}
time invariant DegradedBrakesBy100ms when { self.phase = 0 } { self.x <= 100 ms }

pre HaltInSafeStop using v on Rover::Rover::halt {
    self.phase = 1 and not self.stopped and self.x >= 50 ms
}
post HaltStops using v on Rover::Rover::halt { self.stopped }
time invariant SafeStopHaltsBy100ms when { self.phase = 1 and not self.stopped } { self.x <= 100 ms }

temporal StopsAfter200ms using t over (r: Rover::Rover) clock "model-time" on origin {
    eventually[200 ms, *] holds(r.stopped)
}
temporal MovesAfter200ms using t over (r: Rover::Rover) clock "model-time" on origin {
    eventually[200 ms, *] holds(not r.stopped)
}
temporal StopsWithin200ms using t over (r: Rover::Rover) clock "model-time" on origin {
    eventually[0 ms, 200 ms] holds(r.stopped)
}
"#;

fn rover(ws: &Workspace) {
    let model = crate::timed_world::document(
        &["x"],
        &[("brake", &["phase", "x"]), ("halt", &["retried"])],
    );
    let model = String::from_utf8(model)
        .expect("the timed model is UTF-8 JSON")
        .replace("Call", "Rover")
        .replace("retried", "stopped");
    ws.write("model.json", model.as_bytes());
    ws.write("program.fsl", SOURCE.as_bytes());
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "ix://test/timed/rover-start"},
        "model": {"identity": "test/timed"},
        "observation": "current",
        "anchor": {"kind": "initialization", "name": "rover-start"},
        "populations": [{
            "population": "ix://test/timed/calls", "complete": true,
            "objects": [{"key": "r1", "type": "ix://test/timed/Rover", "fields": {
                "phase": {"integer": "0"}, "stopped": {"boolean": false},
                "inflight": {"boolean": false}, "late": {"boolean": false}
            }}]
        }]
    });
    ws.write("start.json", snapshot.to_string().as_bytes());
}

fn request(ws: &Workspace, body: Value) -> std::path::PathBuf {
    let document = json!({"format": "native-analyze/1", "request": body});
    ws.write("analyze.json", document.to_string().as_bytes())
}

/// Each operation lasts 50 to 100 ms, then the stopped state stutters
/// indefinitely. Every time-divergent run has stopped by 200 ms, and no
/// position at or after 200 ms witnesses motion.
#[trace("FR-1034-AC-3", "FR-943-AC-1", "FR-237-AC-1")]
#[test]
fn the_open_upper_rover_claims_decide_from_source_and_package() {
    let ws = Workspace::new("open-upper-rover");
    rover(&ws);
    let source = request_members(Some(json!([
        {"claim": "StopsAfter200ms", "temporal": {"limits": {"max_states": 1024}}},
        {"claim": "MovesAfter200ms", "temporal": {"limits": {"max_states": 1024}}},
        {"claim": "StopsWithin200ms"}
    ])));
    let (package, _) = package_selection(&ws, &source);
    for (route, selection) in [("source", source), ("package", package)] {
        let run = analyze(&request(&ws, selection));
        assert_eq!(label(&run.item(0)), "proved", "{route}: {}", run.document());
        assert_eq!(
            label(&run.item(1)),
            "refuted",
            "{route}: {}",
            run.document()
        );
        assert_eq!(run.item(1)["replay"]["reproduced"], true, "{route}");
        assert_eq!(label(&run.item(2)), "proved", "{route}: {}", run.document());
    }
}

/// The refutable item has no certificate to check. A work stop here
/// therefore exercises the producer's meter.
#[trace("FR-239-AC-9")]
#[test]
fn an_explicit_work_bound_stops_the_open_upper_rover_producer() {
    let ws = Workspace::new("open-upper-rover-work");
    rover(&ws);
    let source = request_members(Some(json!([{
        "claim": "MovesAfter200ms",
        "temporal": {"limits": {"max_check_work": 4}}
    }])));
    let (package, _) = package_selection(&ws, &source);
    let mut caller = package.clone();
    caller["items"][0]["temporal"]["limits"]
        .as_object_mut()
        .expect("limits")
        .remove("max_check_work");
    let source = analyze(&request(&ws, source));
    let package = analyze(&request(&ws, package));
    let caller = analyze_under(
        &request(&ws, caller),
        &[(Setting::ZoneCheckMaxCheckWork, 4)],
    );
    for run in [source, package, caller] {
        let item = run.item(0);
        assert_eq!(run.exit, 22, "{}", run.document());
        assert_eq!(label(&item), "incomplete", "{item}");
        let cause = &item["record"]["cause"];
        assert_eq!(cause["kind"], "limit-reached", "{item}");
        assert_eq!(cause["limit"], "max_check_work", "{item}");
        assert_eq!(cause["setting"], "zone_check.max_check_work", "{item}");
        assert_eq!(cause["value"], 4, "{item}");
        assert!(item.get("replay").is_none(), "{item}");
    }
}

#[trace("FR-239-AC-9", "FR-255-AC-49")]
#[test]
fn the_rover_work_bound_cannot_be_stated_twice() {
    let ws = Workspace::new("open-upper-rover-duplicate-work");
    rover(&ws);
    let source = request_members(Some(json!([{
        "claim": "MovesAfter200ms",
        "temporal": {"limits": {"max_check_work": 4}}
    }])));
    let (package, _) = package_selection(&ws, &source);
    let setting = Setting::ZoneCheckMaxCheckWork;
    for selection in [source, package] {
        let run = analyze_under(&request(&ws, selection), &[(setting, 5)]);
        let document = run.document().to_string();
        assert_eq!(run.exit, 20, "{document}");
        assert!(document.contains("items[0]"), "{document}");
        assert!(document.contains(setting.name()), "{document}");
    }
}

/// An expired request cannot certify or replay either open-upper claim.
#[trace("FR-620-AC-6", "FR-239-AC-9")]
#[test]
fn an_expired_request_deadline_stops_open_upper_rover_analysis() {
    use filament_exact::{Cancel, CancelCause};
    use fsl_command::command::{analyze_with_limits, CommandLimits, RunLimits};

    let ws = Workspace::new("open-upper-rover-deadline");
    rover(&ws);
    let mut source = request_members(Some(json!([{"claim": "StopsAfter200ms"}])));
    source["deadline_ms"] = json!(0);
    let (package, _) = package_selection(&ws, &source);
    for selection in [source, package] {
        let cancel = Cancel::new();
        let run = Run::from_analyze_result(analyze_with_limits(
            &request(&ws, selection),
            RunLimits::default(),
            &CommandLimits::analyze(),
            &Fr290,
            &cancel,
        ));
        let document = run.document();
        assert_eq!(run.exit, 22, "{document}");
        assert_eq!(document["category"], "incomplete", "{document}");
        assert_eq!(
            cancel.cause(),
            Some(CancelCause::Deadline),
            "{document}"
        );
        if let Some(item) = document["items"].get(0) {
            assert_eq!(
                item["record"]["cause"],
                json!({"kind": "cancelled", "source": "deadline"}),
                "{item}"
            );
        }
    }
}

/// An older dense product used one model-time unit for the observer.
/// Its certificate still checks under the same rule that accepts 200 ms.
#[trace("FR-245-AC-2", "FR-1034-AC-3")]
#[test]
fn the_checker_validates_the_observer_bound() {
    use filament_exact::Integer;
    use fsl_replay_base::test_support::fixture_integer_value;
    use fsl_replay::{
        CertificateCheckLimits, CertificateLocus, CertificateMember, CertificateRejection,
        CertificateRule, ZoneCertificateVerdict,
    };

    let world = crate::zone_mitl::settles(4, "[0 ms, 3 ms]");
    let certificate = crate::zone_search::proved(crate::zone_liveness::decide(&world));
    assert_eq!(
        certificate.lu_bounds.lower.last(),
        Some(&Some(certificate.scale.clone()))
    );
    let check = |certificate: &crate::zone_search::Certificate| {
        crate::zone_search::check(&world, certificate, CertificateCheckLimits::default())
            .expect("the core checked the proof")
    };
    assert!(matches!(
        check(&certificate),
        ZoneCertificateVerdict::Accepted
    ));
    for bound in [
        None,
        Some(Integer::zero()),
        Some(fixture_integer_value(i128::from(-1_i64))),
    ] {
        let mut bad = certificate.clone();
        *bad.lu_bounds.lower.last_mut().expect("the observer") = bound;
        assert!(matches!(
            check(&bad),
            ZoneCertificateVerdict::Rejected(CertificateRejection {
                rule: CertificateRule::Malformed,
                at: CertificateLocus::CertificateMember(CertificateMember::Bounds)
            })
        ));
    }
    let mut bad = certificate.clone();
    *bad.lu_bounds.lower.last_mut().expect("the observer") =
        Some(certificate.scale.add(&Integer::one()));
    assert!(matches!(
        check(&bad),
        ZoneCertificateVerdict::Rejected(CertificateRejection {
            rule: CertificateRule::Malformed,
            at: CertificateLocus::CertificateMember(CertificateMember::Bounds)
        })
    ));
}
