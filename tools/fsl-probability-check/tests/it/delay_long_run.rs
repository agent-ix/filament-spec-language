// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independently derived elapsed ratios checked from source in a fresh process.

use super::bounded::{
    check_request_document, compile_source_under, document, mutate, request_with_mode, run,
    run_with,
};
use filament_exact::{Cancel, CancelCause};
use fsl_analyze::exact_probabilistic::ExactProbLimits;
use fsl_replay::{
    ExactProbabilityCertificateCheck, ProbabilityDocumentError, ProbabilityDocumentLimit,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::sync::OnceLock;

fn domain() -> Vec<u8> {
    let mut domain: Value =
        serde_json::from_slice(include_bytes!("../fixtures/link.semantic-ir.json")).unwrap();
    let message = &mut domain["types"][1];
    let field = message["fields"][0].clone();
    for (name, kind) in [("x", "Clock"), ("y", "Clock"), ("spun", "Boolean")] {
        let mut field = field.clone();
        field["identity"] = json!(format!("ix://test/link/Msg/{name}"));
        field["name"] = json!(name);
        field["typeRef"] = json!(format!("ix://filament/native/{kind}"));
        message["fields"].as_array_mut().unwrap().push(field);
    }
    for (operation, fields) in [
        (0, vec!["delivered", "spun", "x"]),
        (1, vec!["delivered", "y"]),
    ] {
        message["operations"][operation]["params"] = json!([]);
        message["operations"][operation]["frame"]["modifies_receiver"] = json!([]);
        message["operations"][operation]["frame"]["modifies"] = json!(fields
            .into_iter()
            .map(|field| format!("ix://test/link/Msg/{field}"))
            .collect::<Vec<_>>());
    }
    serde_json::to_vec(&domain).unwrap()
}

fn snapshot() -> Vec<u8> {
    let mut snapshot: Value =
        serde_json::from_slice(include_bytes!("../fixtures/link.snapshot.json")).unwrap();
    snapshot["populations"][0]["objects"][0]["fields"]["spun"] = json!({"boolean":false});
    serde_json::to_vec(&snapshot).unwrap()
}

fn source(comparison: &str) -> String {
    let language = include_str!("../fixtures/link.native")
        .lines()
        .next()
        .unwrap();
    format!(
        "{language}\n\
         profile v = \"filament.temporal.complete/v1\";\n\
         profile ev = \"filament.temporal.timed/v1\";\n\
         model M = \"test/link\";\n\
         dimension Time;\n\
         unit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         time M dense unit ms;\n\
         pre Up using v on M::Msg::send_a {{ not self.delivered and \
             ((not self.spun and self.x = 1 ms) or (self.spun and self.x = 2 ms)) }}\n\
         post Upped using v on M::Msg::send_a {{ \
             self.delivered and self.spun and self.x = 0 ms }}\n\
         pre Down using v on M::Msg::send_b {{ self.delivered and self.y = 2 ms }}\n\
         post Downed using v on M::Msg::send_b {{ not self.delivered and self.y = 0 ms }}\n\
         time invariant Setup when {{ not self.spun }} {{ self.x <= 1 ms }}\n\
         time invariant TrueTime when {{ self.delivered }} {{ self.y <= 2 ms }}\n\
         time invariant FalseTime when {{ self.spun and not self.delivered }} {{ self.x <= 2 ms }}\n\
         probabilistic Likely using ev on M over (m: M::Msg) under every scheduler on origin {{ \
             long_run_fraction holds(m.delivered) weighted by delay {comparison} rational(1, 2) }}\n"
    )
}

fn requests() -> &'static [Value; 2] {
    static REQUESTS: OnceLock<[Value; 2]> = OnceLock::new();
    REQUESTS.get_or_init(|| {
        [">=", "<="].map(|comparison| {
            let source = source(comparison);
            let (request, settlement) = request_with_mode(
                &source,
                &snapshot(),
                ExactProbLimits::default(),
                &domain(),
                false,
            );
            let mut request = request.unwrap_or_else(|| {
                panic!("the fixed nonreset cycle certifies one half: {settlement:?}")
            });
            request["limits"]["states"] = json!(4096);
            request["limits"]["edges"] = json!(65_536);
            request["limits"]["storage_bytes"] = json!(512_000_000);
            request
        })
    })
}

fn check(
    request: &Value,
    cancel: &Cancel,
) -> Result<fsl_replay::ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    check_request_document(request, None, cancel)
}

fn check_summary(
    result: &Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError>,
) -> String {
    match result {
        Ok(ExactProbabilityCertificateCheck::Accepted(accepted)) => {
            format!("Accepted(value={:?})", accepted.value())
        }
        Ok(ExactProbabilityCertificateCheck::AcceptedVacuous(_)) => "AcceptedVacuous".to_owned(),
        Ok(ExactProbabilityCertificateCheck::AcceptedInfinite(_)) => "AcceptedInfinite".to_owned(),
        Ok(ExactProbabilityCertificateCheck::Rejected(rejection)) => {
            format!("Rejected({:?})", rejection.rule)
        }
        Ok(ExactProbabilityCertificateCheck::NoInitialState) => "NoInitialState".to_owned(),
        Ok(ExactProbabilityCertificateCheck::NoInstance) => "NoInstance".to_owned(),
        Err(error) => error.to_string(),
    }
}

fn assert_accepted(request: &Value) {
    let (code, output) = run(request);
    assert_eq!(code, 0, "{output}");
    assert_eq!(output["status"], "accepted", "{output}");
    assert_eq!(output["value"], json!({"numerator":"1","denominator":"2"}));
}

fn assert_rejected(request: &Value, rule: &str, member: Option<&str>) {
    let (code, output) = run(request);
    assert_eq!(code, 1, "{output}");
    assert_eq!(output["status"], "rejected", "{output}");
    assert_eq!(output["rule"], rule, "{output}");
    if let Some(member) = member {
        assert_eq!(output["at"], json!({"member":member}), "{output}");
    }
    assert!(output.get("value").is_none(), "{output}");
}

// At t=1 setup resets x but keeps y=1. Down at t=2 resets y;
// up at t=3 resets x. Every later true and false residence is one unit.
// The finite false setup has zero limiting weight. Neither live clock
// resets at every operation, so this exercises General source reconstruction.
#[trace("FR-186-AC-15", "FR-921-AC-33", "FR-920-AC-12")]
#[test]
fn timed_delay_long_run_half_passes_fresh_source_and_package_checkers() {
    for (request, reading) in requests().iter().zip(["liminf", "limsup"]) {
        let proof = document(request);
        assert_eq!(
            proof["objective"]["timed"]["projection"],
            "region-corner-envelope/v1"
        );
        assert_eq!(proof["objective"]["timed"]["reading"], reading);
        assert_eq!(proof["realization"]["kind"], "corner-limit/v1");
        assert!(!proof["components"].as_array().unwrap().is_empty());
        assert_accepted(request);

        let source = request["source"]["content"].as_str().unwrap();
        let cancel = Cancel::new();
        let (checked, _) = compile_source_under(source, &domain(), &cancel);
        let emitted = fsl_replay::spine::package(
            &checked,
            fsl_replay::spine::PackageEmissionLimits::default(),
            &cancel,
        )
        .unwrap()
        .into_value();
        let mut packaged = request.clone();
        packaged.as_object_mut().unwrap().remove("source").unwrap();
        packaged["package"] = json!(emitted.package().bytes());
        assert_accepted(&packaged);
    }
}

#[trace("FR-921-AC-33", "FR-920-AC-12")]
#[test]
fn timed_delay_long_run_rejects_tampered_equations_rows_and_role() {
    let request = &requests()[0];
    let altered_gain = mutate(request, |proof| {
        proof["components"][0]["gain"] = json!({"numerator":"1","denominator":"3"});
    });
    assert_rejected(&altered_gain, "inequality-fails", None);
    let omitted = mutate(request, |proof| {
        proof["values"].as_array_mut().unwrap().remove(0);
    });
    assert_rejected(&omitted, "malformed", Some("values"));
    let predicates = mutate(request, |proof| {
        assert!(!proof["objective"]["predicate_states"]
            .as_array()
            .unwrap()
            .is_empty());
        proof["objective"]["predicate_states"] = json!([]);
    });
    assert_rejected(&predicates, "malformed", Some("predicate_states"));
    let mut wrong_role = request.clone();
    wrong_role["claim_side"] = json!(false);
    assert_rejected(&wrong_role, "malformed", Some("kind"));
}

#[trace("FR-921-AC-33", "FR-920-AC-12")]
#[test]
fn timed_delay_long_run_rederives_identity_direction_and_unit() {
    let request = &requests()[0];
    let changed = mutate(request, |proof| {
        proof["objective"]["timed"]["reading"] = json!("limsup");
    });
    assert_rejected(&changed, "malformed", Some("reading"));
    let malformed_unit = mutate(request, |proof| {
        proof["objective"]["timed"]["unit"] = proof["identity"]["node_id"].clone();
    });
    assert_rejected(&malformed_unit, "malformed", Some("objective"));
    let changed = mutate(request, |proof| {
        // Preserve the declared-unit descriptor while substituting a valid
        // structural NodeKey that is not the original time declaration.
        proof["objective"]["timed"]["unit"] = json!(["declared", proof["identity"]["node_id"]]);
    });
    let result = check(&changed, &Cancel::new());
    assert!(
        matches!(result, Err(ProbabilityDocumentError::ObjectiveMismatch)),
        "a well-formed foreign unit changes the objective: {}",
        check_summary(&result)
    );
    let changed = mutate(request, |proof| {
        proof["objective"]["optimization"] = json!("maximum");
        proof["objective"]["timed"]["reading"] = json!("limsup");
    });
    let result = check(&changed, &Cancel::new());
    assert!(
        matches!(result, Err(ProbabilityDocumentError::OptimizationMismatch)),
        "the source comparison determines optimization: {}",
        check_summary(&result)
    );
    let changed = mutate(request, |proof| {
        proof["identity"]["ordinal"] = json!(1);
    });
    let result = check(&changed, &Cancel::new());
    assert!(
        matches!(result, Err(ProbabilityDocumentError::IdentityMismatch)),
        "the certificate names the original obligation: {}",
        check_summary(&result)
    );
    let mut changed_profile = request.clone();
    changed_profile["source"]["content"] =
        json!(request["source"]["content"].as_str().unwrap().replace(
            "filament.temporal.timed/v1",
            "filament.temporal.infinite-trace/v1"
        ));
    // Source recompilation must use the bytes named by its provision, even
    // when the replacement profile would preserve this state-only value.
    let (code, output) = run(&changed_profile);
    assert_eq!(code, 2, "{output}");
    assert_eq!(output["status"], "refused", "{output}");
    assert_eq!(
        output["reason"], "conflicting_identity: probability certificate source",
        "{output}"
    );
    assert!(output.get("value").is_none(), "{output}");
    let changed = mutate(request, |proof| {
        proof["objective"]["profile"] = json!("filament.probability-objective/reachability/v1");
    });
    let error = fsl_replay::read_general_long_run_probability_certificate(
        changed["certificate"].as_str().unwrap().as_bytes(),
        super::bounded::document_limits(request),
        &Cancel::new(),
    );
    assert!(
        matches!(
            error,
            Err(ProbabilityDocumentError::MalformedMember("profile"))
        ),
        "the closed codec rejects another objective profile: {}",
        error
            .as_ref()
            .err()
            .map(ToString::to_string)
            .unwrap_or_else(|| "decoded".to_owned())
    );
}

#[trace("FR-921-AC-33")]
#[test]
fn timed_delay_long_run_retains_caller_stops_without_a_truth_value() {
    let original = &requests()[0];
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let result = check(original, &cancel);
        assert!(
            matches!(&result, Err(error) if super::bounded::cancel_cause_of(error) == Some(cause)),
            "{}",
            check_summary(&result)
        );
    }
    for (setting, expected) in [
        ("bytes", ProbabilityDocumentLimit::Bytes),
        ("states", ProbabilityDocumentLimit::States),
        ("edges", ProbabilityDocumentLimit::Edges),
        ("storage_bytes", ProbabilityDocumentLimit::StorageBytes),
    ] {
        let mut request = original.clone();
        request["limits"][setting] = json!(0);
        let result = check(&request, &Cancel::new());
        let (cause, unit) = match expected {
            ProbabilityDocumentLimit::Bytes => (
                fsl_foundation::stop_record::StopCause::InputLimit,
                fsl_foundation::stop_record::StopUnit::Bytes,
            ),
            ProbabilityDocumentLimit::StorageBytes => (
                fsl_foundation::stop_record::StopCause::StorageLimit,
                fsl_foundation::stop_record::StopUnit::Bytes,
            ),
            ProbabilityDocumentLimit::States | ProbabilityDocumentLimit::Edges => (
                fsl_foundation::stop_record::StopCause::SearchLimit,
                fsl_foundation::stop_record::StopUnit::Count,
            ),
            _ => unreachable!(),
        };
        assert!(
            matches!(
                result,
                Err(ProbabilityDocumentError::Stopped(ref stop))
                    if stop.cause == cause
                        && stop.setting == Some(expected.setting())
                        && stop.bound == Some(0)
                        && stop.needed.as_ref().is_some_and(|needed|
                            needed.unit == unit
                                && matches!(
                                    needed.amount,
                                    filament_exact::Needed::Exact(n)
                                        | filament_exact::Needed::AtLeast(n) if n > 0
                                ))
            ),
            "{setting}: {}",
            check_summary(&result)
        );
    }
    let mut request = original.clone();
    request["limits"]["stages"]["exact_prob.max_state_edge_visits"] = json!(0);
    let (code, output) = run(&request);
    assert_eq!(code, 2, "{output}");
    assert_eq!(output["status"], "stopped", "{output}");
    assert_eq!(
        output["limit"]["setting"], "exact_prob.max_state_edge_visits",
        "{output}"
    );
    assert!(output.get("value").is_none(), "{output}");
    let (code, output) = run_with(original, &["--cancel"]);
    assert_eq!(code, 2, "{output}");
    assert_eq!(output["status"], "stopped", "{output}");
    assert!(output.get("value").is_none(), "{output}");
}
