// SPDX-License-Identifier: AGPL-3.0-or-later
//! Helpers the row tests share.

use fsl_qualification::conformance_support::fsl_foundation::budget::{
    OutputAdmission, OutputAdmissionLimits,
};
use fsl_qualification::conformance_support::fsl_replay::OutcomeDocument;
use fsl_qualification::{
    lifecycle_matrix, run_case, CaseOutcome, MatrixCase, MatrixCell, OutcomeKind, Report, Verb,
};
use ix_trace_rs::implements;

/// The explicit allowance for this fixture's additional read-only checks.
pub fn output_owner() -> OutputAdmission {
    OutputAdmission::new(OutputAdmissionLimits {
        work_units: 10_000_000,
        output_bytes: 10_000_000,
    })
}

/// The case of the cell `(verb, kind)`.
pub fn case_of(verb: Verb, kind: OutcomeKind) -> MatrixCase {
    lifecycle_matrix()
        .iter()
        .find_map(|cell| match cell {
            MatrixCell::Case(case) if case.verb == verb && case.kind == kind => Some(*case),
            _ => None,
        })
        .unwrap_or_else(|| panic!("the matrix holds a case for {verb:?}/{kind:?}"))
}

/// The outcome of the case `(verb, kind)`.
pub fn outcome_of(verb: Verb, kind: OutcomeKind) -> CaseOutcome {
    run_case(&case_of(verb, kind)).unwrap_or_else(|error| panic!("{verb:?}/{kind:?}: {error}"))
}

/// The document of an outcome that is one.
pub fn document(outcome: &CaseOutcome) -> &OutcomeDocument {
    match outcome.report() {
        Report::Document(document) => document.as_ref(),
        Report::Item(item) => panic!("expected a document, got the item {item:?}"),
    }
}

/// The written form of an outcome.
pub fn written(outcome: &CaseOutcome) -> serde_json::Value {
    match outcome.report() {
        Report::Document(document) => serde_json::to_value(document),
        Report::Item(item) => serde_json::to_value(item),
    }
    .expect("an outcome is JSON")
}

/// The catalog code and cause of the document's one diagnostic.
pub fn diagnostic(outcome: &CaseOutcome) -> (String, Option<String>) {
    let [diagnostic] = document(outcome).diagnostics() else {
        panic!("one diagnostic: {:?}", document(outcome).diagnostics());
    };
    (
        diagnostic.code().to_owned(),
        diagnostic.cause().map(str::to_owned),
    )
}

/// The one `ItemCounterexample` of a `refuted` EN-1 case, asserted to be the
/// formula counterexample of the one record, and the item written with it in
/// FR-364's wire form (FR-286 `from_analyze`).
pub fn assert_one_formula_counterexample(outcome: &CaseOutcome) {
    use fsl_analyze::analyze::Counterexample;
    use fsl_qualification::conformance_support::fsl_replay::{
        CounterexampleKind, OutcomeItem, OutcomeItemError,
    };

    let [record] = outcome.records() else {
        panic!("one record: {:?}", outcome.records());
    };
    let [found] = outcome.counterexamples() else {
        panic!("one counterexample: {:?}", outcome.counterexamples());
    };
    assert_eq!(found.request_index, record.request_index());
    assert_eq!(Some(&found.backend), record.backend());
    assert_eq!(found.backend.as_str(), "en-1");
    let Counterexample::Temporal {
        counterexample: temporal,
        ..
    } = &found.counterexample
    else {
        panic!("a temporal counterexample: {found:?}");
    };
    assert!(matches!(temporal.kind, CounterexampleKind::Formula));
    assert!(
        !temporal.prefix.is_empty(),
        "the violation is reached by steps"
    );
    // A refuted record without its counterexample is no item.
    assert!(matches!(
        OutcomeItem::wire_from_analyze_using(record, None, None, &mut output_owner()),
        Err(OutcomeItemError::MissingCounterexample)
    ));
    // The item written carries the counterexample in FR-364's wire form.
    let item = match outcome.report() {
        Report::Item(item) => serde_json::to_value(item),
        Report::Document(document) => serde_json::to_value(document).map(|d| d["items"][0].clone()),
    }
    .expect("an outcome is JSON");
    let wire = &item["counterexample"];
    assert_eq!(wire["trace"], "model");
    assert_eq!(wire["kind"], "formula");
    assert_eq!(wire["initial_state"], 0);
    assert_eq!(wire["over_binding"]["type"], "reference");
    assert_eq!(wire["loop"], serde_json::json!([]));
    assert_eq!(wire["trace_position"], temporal.prefix.len());
    assert_eq!(
        wire["prefix"].as_array().map(Vec::len),
        Some(temporal.prefix.len())
    );
    for step in wire["prefix"].as_array().expect("steps") {
        assert_eq!(step["transition"]["type"], "transition");
        assert!(step["post_state"]["key"].is_string());
    }
    assert!(item.get("position").is_none());
    assert!(item.get("decisive").is_none());
    assert!(item.get("witness").is_none());
}

/// A case that does not refute holds no counterexample.
pub fn assert_no_counterexample(outcome: &CaseOutcome) {
    assert!(outcome.counterexamples().is_empty());
}

/// Two outcomes agree: the same report, records and counterexamples.
#[implements("FR-565-AC-2", "FR-565-AC-3")]
pub fn assert_same_outcome(left: &CaseOutcome, right: &CaseOutcome, label: &str) {
    let mut owner = output_owner();
    match (left.report(), right.report()) {
        (Report::Document(left), Report::Document(right)) => {
            assert_text(left.format(), right.format(), &mut owner, label);
            assert_eq!(left.operation(), right.operation(), "{label}");
            assert_eq!(left.last_stage(), right.last_stage(), "{label}");
            assert_eq!(left.category(), right.category(), "{label}");
            assert_eq!(left.has_result(), right.has_result(), "{label}");
            assert_eq!(left.execute_result(), right.execute_result(), "{label}");
            assert_eq!(left.packaged_result(), right.packaged_result(), "{label}");
            assert!(
                left.execute_result().is_some()
                    || left.packaged_result().is_some()
                    || !left.has_result(),
                "{label}: unexpected result kind"
            );
            assert_eq!(
                left.requirement_items(),
                right.requirement_items(),
                "{label}"
            );
            assert!(
                !left.has_generate_items() && !right.has_generate_items(),
                "{label}: lifecycle rows do not generate"
            );
            assert_eq!(
                left.empty_lifecycle_members(),
                right.empty_lifecycle_members(),
                "{label}"
            );
            assert!(
                left.native_fences().is_none() && right.native_fences().is_none(),
                "{label}: source lifecycle rows have no native fences"
            );
            assert!(
                left.filament_fences().is_none() && right.filament_fences().is_none(),
                "{label}: source lifecycle rows have no Filament fences"
            );
            assert_diagnostics(left.diagnostics(), right.diagnostics(), &mut owner, label);
            assert_eq!(left.items().len(), right.items().len(), "{label}");
            for (left, right) in left.items().iter().zip(right.items()) {
                assert_same_item(left, right, &mut owner, label);
            }
        }
        (Report::Item(left), Report::Item(right)) => {
            assert_same_item(left, right, &mut owner, label)
        }
        _ => panic!("{label}: document/item variants differ"),
    }
    assert_eq!(left.exit_code(), right.exit_code(), "{label}");
    assert_eq!(
        left.execution()
            .map(|result| result.result().as_ref().err()),
        right
            .execution()
            .map(|result| result.result().as_ref().err()),
        "{label}"
    );
    assert_eq!(left.records().len(), right.records().len(), "{label}");
    for (left, right) in left.records().iter().zip(right.records()) {
        owner
            .admit_work(1)
            .expect("fixture terminal comparison is funded");
        assert_eq!(left.request_index(), right.request_index(), "{label}");
        assert_eq!(left.backend(), right.backend(), "{label}");
        assert_eq!(left.diagnostic(), right.diagnostic(), "{label}");
        assert_eq!(
            left.disposition_detail(),
            right.disposition_detail(),
            "{label}"
        );
        assert_eq!(
            left.diagnostic_detail(),
            right.diagnostic_detail(),
            "{label}"
        );
        assert_eq!(
            left.settled_by_disposition(),
            right.settled_by_disposition(),
            "{label}"
        );
        assert_eq!(
            left.verdict_cancellation().map(|value| value.cause()),
            right.verdict_cancellation().map(|value| value.cause()),
            "{label}"
        );
        assert_value(left.value(), right.value(), &mut owner, label);
        assert_eq!(left.cross_check(), right.cross_check(), "{label}");
        assert!(
            left.protocol_analysis_key().is_none() && right.protocol_analysis_key().is_none(),
            "{label}: lifecycle cases do not request protocol analysis"
        );
        assert!(
            left.protocol_analysis_root().is_none() && right.protocol_analysis_root().is_none(),
            "{label}: lifecycle cases do not request protocol analysis"
        );
        match (left.exact_certificate(), right.exact_certificate()) {
            (Some(left), Some(right)) => {
                assert_eq!(left.values.len(), right.values.len(), "{label}");
                for (left, right) in left.values.iter().zip(&right.values) {
                    assert_eq!(
                        fsl_qualification::conformance_support::filament_exact::compare_bytes_with_funding(
                            left.state.as_bytes(),
                            right.state.as_bytes(),
                            &mut |request| owner.admit_value_funding(request)
                        )
                        .expect("fixture certificate state comparison is funded"),
                        std::cmp::Ordering::Equal,
                        "{label}"
                    );
                    assert_eq!(
                        left.value
                            .compare_with_funding(&right.value, &mut |request| owner
                                .admit_value_funding(request))
                            .expect("fixture certificate value comparison is funded"),
                        std::cmp::Ordering::Equal,
                        "{label}"
                    );
                }
            }
            _ => assert_eq!(
                left.exact_certificate().is_some(),
                right.exact_certificate().is_some(),
                "{label}"
            ),
        }
        assert_eq!(
            left.backend_transition().map(|value| value.form()),
            right.backend_transition().map(|value| value.form()),
            "{label}"
        );
        assert_eq!(
            left.backend_verdict().map(|value| value.form()),
            right.backend_verdict().map(|value| value.form()),
            "{label}"
        );
        assert_eq!(
            left.backend_basis().map(|value| value.form()),
            right.backend_basis().map(|value| value.form()),
            "{label}"
        );
        assert_no_diagnostic_stream(left.load_buffering_diagnostics(), label);
        assert_no_diagnostic_stream(right.load_buffering_diagnostics(), label);
        match (left.replay_result(), right.replay_result()) {
            (
                Some(fsl_qualification::conformance_support::fsl_replay::ReplayResult::ObservedTemporal(left)),
                Some(fsl_qualification::conformance_support::fsl_replay::ReplayResult::ObservedTemporal(right)),
            ) => {
                assert_eq!(left.position(), right.position(), "{label}");
                let (
                    fsl_qualification::conformance_support::fsl_eval::temporal::TemporalOutcome::Violated { at: left_at },
                    fsl_qualification::conformance_support::fsl_eval::temporal::TemporalOutcome::Violated { at: right_at },
                ) = (left.outcome(), right.outcome())
                else {
                    panic!("{label}: the lifecycle counterexample reproduces a violation");
                };
                assert_eq!(left_at, right_at, "{label}");
                assert_eq!(left.undefined_locus(), right.undefined_locus(), "{label}");
                assert_eq!(left.parity(), right.parity(), "{label}");
                assert_eq!(left.settlement(), right.settlement(), "{label}");
                assert_eq!(left.charges(), right.charges(), "{label}");
                assert_eq!(left.limit(), right.limit(), "{label}");
            }
            (None, None) => {}
            _ => panic!("{label}: lifecycle counterexamples replay through the temporal engine"),
        }
        for (left, right) in [
            (
                left.exact_certificate_document(),
                right.exact_certificate_document(),
            ),
            (
                left.exact_counterpart_document(),
                right.exact_counterpart_document(),
            ),
        ] {
            match (left, right) {
                (Some(left), Some(right)) => assert_eq!(
                    fsl_qualification::conformance_support::filament_exact::compare_bytes_with_funding(left, right, &mut |request| owner
                        .admit_value_funding(request))
                    .expect("fixture certificate comparison is funded"),
                    std::cmp::Ordering::Equal,
                    "{label}"
                ),
                _ => assert_eq!(left.is_some(), right.is_some(), "{label}"),
            }
        }
        let mut left_warnings = left.warnings();
        let mut right_warnings = right.warnings();
        loop {
            match (left_warnings.next(), right_warnings.next()) {
                (Some(left), Some(right)) => assert!(
                    left.equal_using(&right, &mut owner)
                        .expect("fixture warning comparison is funded"),
                    "{label}"
                ),
                (None, None) => break,
                _ => panic!("{label}: warning counts differ"),
            }
        }
    }
    assert_eq!(
        left.counterexamples().len(),
        right.counterexamples().len(),
        "{label}"
    );
    for (left, right) in left.counterexamples().iter().zip(right.counterexamples()) {
        assert_eq!(left.request_index, right.request_index, "{label}");
        assert_eq!(left.backend, right.backend, "{label}");
        assert_eq!(left.wire, right.wire, "{label}");
    }
}

fn assert_no_diagnostic_stream(
    stream: Option<&fsl_qualification::conformance_support::fsl_replay::RecordedDiagnosticStream>,
    label: &str,
) {
    assert!(
        stream.is_none(),
        "{label}: the lifecycle request supplies no diagnostic grant"
    );
}

fn assert_text(left: &str, right: &str, owner: &mut OutputAdmission, label: &str) {
    assert_eq!(
        fsl_qualification::conformance_support::filament_exact::compare_bytes_with_funding(
            left.as_bytes(),
            right.as_bytes(),
            &mut |request| owner.admit_value_funding(request)
        )
        .expect("fixture text comparison is funded"),
        std::cmp::Ordering::Equal,
        "{label}"
    );
}

fn assert_optional_text(
    left: Option<&str>,
    right: Option<&str>,
    owner: &mut OutputAdmission,
    label: &str,
) {
    match (left, right) {
        (Some(left), Some(right)) => assert_text(left, right, owner, label),
        _ => assert_eq!(left.is_some(), right.is_some(), "{label}"),
    }
}

fn assert_diagnostics(
    left: &[fsl_qualification::conformance_support::fsl_replay::OutcomeDiagnostic],
    right: &[fsl_qualification::conformance_support::fsl_replay::OutcomeDiagnostic],
    owner: &mut OutputAdmission,
    label: &str,
) {
    assert_eq!(left.len(), right.len(), "{label}");
    for (left, right) in left.iter().zip(right) {
        assert_text(left.code(), right.code(), owner, label);
        assert_optional_text(left.cause(), right.cause(), owner, label);
        assert_text(left.message(), right.message(), owner, label);
        assert_optional_text(left.construct(), right.construct(), owner, label);
        assert_optional_text(left.declaration(), right.declaration(), owner, label);
        assert_optional_text(left.profile(), right.profile(), owner, label);
        assert_optional_text(left.text(), right.text(), owner, label);
        assert_optional_text(left.hint(), right.hint(), owner, label);
        assert_eq!(left.locus(), right.locus(), "{label}");
        assert_eq!(left.source_label(), right.source_label(), "{label}");
        assert_eq!(left.selection(), right.selection(), "{label}");
        assert_eq!(left.details(), right.details(), "{label}");
    }
}

/// Assert the actual typed row fields and already-stored wire members.
pub fn assert_same_item(
    left: &fsl_qualification::conformance_support::fsl_replay::OutcomeItem,
    right: &fsl_qualification::conformance_support::fsl_replay::OutcomeItem,
    owner: &mut OutputAdmission,
    label: &str,
) {
    owner
        .admit_work(1)
        .expect("fixture row comparison is funded");
    assert_eq!(left.request_index(), right.request_index(), "{label}");
    assert_eq!(left.category(), right.category(), "{label}");
    assert_eq!(left.result(), right.result(), "{label}");
    assert_eq!(left.written_result(), right.written_result(), "{label}");
    assert_eq!(
        left.record_settlement(),
        right.record_settlement(),
        "{label}"
    );
    assert_eq!(left.certification(), right.certification(), "{label}");
    assert_eq!(left.cause_is_omitted(), right.cause_is_omitted(), "{label}");
    match (left.cause(), right.cause()) {
        (Some(left), Some(right)) => {
            for (left, right) in [
                (left.kind_name(), right.kind_name()),
                (left.provider_type(), right.provider_type()),
                (left.native_code(), right.native_code()),
                (left.native_cause(), right.native_cause()),
                (left.limit_name(), right.limit_name()),
                (left.field(), right.field()),
                (left.setting(), right.setting()),
                (left.counter(), right.counter()),
                (left.bound(), right.bound()),
                (left.search_reason(), right.search_reason()),
                (left.defect(), right.defect()),
                (left.required(), right.required()),
                (left.text_position(), right.text_position()),
            ] {
                assert_optional_text(left, right, owner, label);
            }
            assert_eq!(left.limit_bytes(), right.limit_bytes(), "{label}");
            assert_eq!(left.value(), right.value(), "{label}");
            assert_eq!(
                left.cancellation_source(),
                right.cancellation_source(),
                "{label}"
            );
            assert_eq!(left.depth(), right.depth(), "{label}");
            assert_eq!(left.boundary_states(), right.boundary_states(), "{label}");
            assert_eq!(left.window_counts(), right.window_counts(), "{label}");
            assert_eq!(left.occurrence_index(), right.occurrence_index(), "{label}");
            assert_eq!(left.fields(), right.fields(), "{label}");
            assert_eq!(left.value_path(), right.value_path(), "{label}");
            assert_eq!(
                left.expression_position(),
                right.expression_position(),
                "{label}"
            );
            assert_eq!(left.claim_locus(), right.claim_locus(), "{label}");
            assert_eq!(left.outcome_locus(), right.outcome_locus(), "{label}");
            for (left, right) in [(left.lower(), right.lower()), (left.upper(), right.upper())] {
                match (left, right) {
                    (Some(left), Some(right)) => assert_rational(left, right, owner, label),
                    _ => assert_eq!(left.is_some(), right.is_some(), "{label}"),
                }
            }
        }
        _ => assert_eq!(left.cause().is_some(), right.cause().is_some(), "{label}"),
    }
    match (left.diagnostic(), right.diagnostic()) {
        (Some(left), Some(right)) => {
            assert_text(left.code(), right.code(), owner, label);
            assert_text(left.cause(), right.cause(), owner, label);
            assert_eq!(left.detail(), right.detail(), "{label}");
        }
        _ => assert_eq!(
            left.diagnostic().is_some(),
            right.diagnostic().is_some(),
            "{label}"
        ),
    }
    assert_diagnostics(left.diagnostics(), right.diagnostics(), owner, label);
    assert_eq!(left.has_basis(), right.has_basis(), "{label}");
    assert_eq!(
        left.backend_basis().map(|basis| basis.form()),
        right.backend_basis().map(|basis| basis.form()),
        "{label}"
    );
    match (left.native_basis(), right.native_basis()) {
        (Some(left), Some(right)) => assert_basis(left, right, owner, label),
        _ => {
            assert!(
                (!left.has_basis() || left.backend_basis().is_some())
                    && (!right.has_basis() || right.backend_basis().is_some()),
                "{label}: lifecycle proof basis is native or an original backend carrier"
            );
        }
    }
    assert_eq!(left.cross_check(), right.cross_check(), "{label}");
    match (
        left.accounting().expect("valid left accounting"),
        right.accounting().expect("valid right accounting"),
    ) {
        (Some(left), Some(right)) => {
            assert_eq!(left.request_index(), right.request_index(), "{label}");
            assert_eq!(left.settled_by(), right.settled_by(), "{label}");
            assert_eq!(left.method(), right.method(), "{label}");
            assert_eq!(left.max_depth(), right.max_depth(), "{label}");
            assert_eq!(left.seed(), right.seed(), "{label}");
            assert_eq!(left.fingerprint(), right.fingerprint(), "{label}");
            assert_eq!(
                left.spill_memory_ceiling_bytes(),
                right.spill_memory_ceiling_bytes(),
                "{label}"
            );
            assert_eq!(left.witness_samples(), right.witness_samples(), "{label}");
            assert_eq!(left.limits(), right.limits(), "{label}");
            assert_eq!(left.reached(), right.reached(), "{label}");
            assert_eq!(left.constraint(), right.constraint(), "{label}");
            assert_eq!(left.tool(), right.tool(), "{label}");
            match (left.warnings(), right.warnings()) {
                (Some(left), Some(right)) => {
                    assert_eq!(left.len(), right.len(), "{label}");
                    for (left, right) in left.iter().zip(right) {
                        assert!(
                            left.equal_using(right, owner)
                                .expect("fixture accounting warning comparison is funded"),
                            "{label}"
                        );
                    }
                }
                _ => assert_eq!(
                    left.warnings().is_some(),
                    right.warnings().is_some(),
                    "{label}"
                ),
            }
        }
        _ => assert_eq!(
            left.accounting().unwrap().is_some(),
            right.accounting().unwrap().is_some(),
            "{label}"
        ),
    }
    assert_eq!(left.position(), right.position(), "{label}");
    assert_optional_text(left.clause(), right.clause(), owner, label);
    assert_eq!(left.axes(), right.axes(), "{label}");
    assert_optional_text(left.measured(), right.measured(), owner, label);
    assert!(
        !left.has_verdict() && !right.has_verdict(),
        "{label}: lifecycle rows do not use sampled verdicts"
    );
    assert_eq!(
        left.note_count(),
        0,
        "{label}: all fixture witnesses are retained"
    );
    assert_eq!(
        right.note_count(),
        0,
        "{label}: all fixture witnesses are retained"
    );
    assert_eq!(left.reached_limit(), right.reached_limit(), "{label}");
    assert_eq!(
        left.has_counterexample(),
        right.has_counterexample(),
        "{label}"
    );
    assert_eq!(
        left.counterexample_wire(),
        right.counterexample_wire(),
        "{label}"
    );
    assert_eq!(left.has_evidence(), right.has_evidence(), "{label}");
    assert_eq!(left.evidence_wire(), right.evidence_wire(), "{label}");
    assert_eq!(left.has_instance(), right.has_instance(), "{label}");
    assert_eq!(left.instance(), right.instance(), "{label}");
    assert_eq!(left.instance_wire(), right.instance_wire(), "{label}");
    assert_eq!(left.decisive(), right.decisive(), "{label}");
    assert_eq!(left.witness(), right.witness(), "{label}");
    assert_eq!(
        left.certificate_document(),
        right.certificate_document(),
        "{label}"
    );
    assert_eq!(left.window_counts(), right.window_counts(), "{label}");
    assert_eq!(
        serde_json::to_value(left.protocol_conformance()).expect("left conformance serializes"),
        serde_json::to_value(right.protocol_conformance()).expect("right conformance serializes"),
        "{label}"
    );
    assert_no_diagnostic_stream(left.load_buffering_diagnostics(), label);
    assert_no_diagnostic_stream(right.load_buffering_diagnostics(), label);
}

fn assert_rational(
    left: &fsl_qualification::conformance_support::fsl_replay::ExactRational,
    right: &fsl_qualification::conformance_support::fsl_replay::ExactRational,
    owner: &mut OutputAdmission,
    label: &str,
) {
    assert_eq!(
        left.value()
            .compare_with_funding(right.value(), &mut |request| owner
                .admit_value_funding(request))
            .expect("fixture rational comparison is funded"),
        std::cmp::Ordering::Equal,
        "{label}"
    );
}

fn assert_reference(
    left: Option<&fsl_qualification::conformance_support::filament_exact::ObjectReference>,
    right: Option<&fsl_qualification::conformance_support::filament_exact::ObjectReference>,
    owner: &mut OutputAdmission,
    label: &str,
) {
    match (left, right) {
        (Some(left), Some(right)) => assert_eq!(
            left.compare_with_funding(right, &mut |request| owner.admit_value_funding(request))
                .expect("fixture reference comparison is funded"),
            std::cmp::Ordering::Equal,
            "{label}"
        ),
        _ => assert_eq!(left.is_some(), right.is_some(), "{label}"),
    }
}

fn assert_basis(
    left: &fsl_qualification::conformance_support::fsl_replay::ProofBasis,
    right: &fsl_qualification::conformance_support::fsl_replay::ProofBasis,
    owner: &mut OutputAdmission,
    label: &str,
) {
    use fsl_qualification::conformance_support::fsl_replay::ProofBasis;
    owner.admit_work(1).expect("fixture basis visit is funded");
    match (left, right) {
        (ProofBasis::Checks { success_checks: left }, ProofBasis::Checks { success_checks: right }) => assert_eq!(left, right, "{label}"),
        (ProofBasis::Exhaustive, ProofBasis::Exhaustive) | (ProofBasis::ZoneCertified, ProofBasis::ZoneCertified) => {},
        (ProofBasis::Inductive { depth: left }, ProofBasis::Inductive { depth: right }) | (ProofBasis::BoundedComplete { depth: left }, ProofBasis::BoundedComplete { depth: right }) => assert_eq!(left, right, "{label}"),
        (ProofBasis::ClosedForm { analysis: left }, ProofBasis::ClosedForm { analysis: right }) => assert_eq!(left, right, "{label}"),
        (ProofBasis::ExactValue { value: left, entries: left_entries, reductions: left_reductions }, ProofBasis::ExactValue { value: right, entries: right_entries, reductions: right_reductions }) => {
            assert_rational(left, right, owner, label);
            assert_eq!(left_entries.len(), right_entries.len(), "{label}");
            for (left, right) in left_entries.iter().zip(right_entries) {
                assert_eq!(left.initial, right.initial, "{label}");
                assert_reference(left.binding.as_ref(), right.binding.as_ref(), owner, label);
                assert_reference(left.instance.as_ref(), right.instance.as_ref(), owner, label);
                assert_eq!(left.extremum, right.extremum, "{label}");
                match (&left.value, &right.value) {
                    (fsl_qualification::conformance_support::fsl_replay::ExactOrBounds::Exact { value: left }, fsl_qualification::conformance_support::fsl_replay::ExactOrBounds::Exact { value: right }) => assert_rational(left, right, owner, label),
                    _ => panic!("{label}: exact fixture entries must stay exact"),
                }
            }
            assert!(left_reductions.is_empty() && right_reductions.is_empty(), "{label}: lifecycle exact fixtures do not reduce");
        }
        _ => panic!("{label}: lifecycle fixture basis differs or needs explicit field assertions: {left:?}/{right:?}"),
    }
}

fn assert_value(
    left: &fsl_qualification::conformance_support::fsl_replay::TerminalValue,
    right: &fsl_qualification::conformance_support::fsl_replay::TerminalValue,
    owner: &mut OutputAdmission,
    label: &str,
) {
    use fsl_qualification::conformance_support::fsl_replay::{IncompleteCause, TerminalValue};
    assert_eq!(left.category(), right.category(), "{label}");
    assert_eq!(left.certification(), right.certification(), "{label}");
    if let (Some((left, _)), Some((right, _))) = (left.proof_view(), right.proof_view()) {
        assert_basis(left, right, owner, label);
        return;
    }
    if let (Some(left), Some(right)) = (left.incomplete_cause(), right.incomplete_cause()) {
        match (left, right) {
            (IncompleteCause::TimedOut, IncompleteCause::TimedOut) | (IncompleteCause::ResourceExhausted, IncompleteCause::ResourceExhausted) => {},
            (IncompleteCause::Cancelled { source: left }, IncompleteCause::Cancelled { source: right }) => assert_eq!(left, right, "{label}"),
            (IncompleteCause::LimitReached { limit: left, value: lv, required: lr }, IncompleteCause::LimitReached { limit: right, value: rv, required: rr }) => {
                assert_eq!(left, right, "{label}"); assert_eq!(lv, rv, "{label}");
                match (lr, rr) { (Some(left), Some(right)) => assert_eq!(left.compare_with_funding(right, &mut |request| owner.admit_value_funding(request)).expect("fixture count comparison is funded"), std::cmp::Ordering::Equal, "{label}"), _ => assert_eq!(lr.is_some(), rr.is_some(), "{label}") }
            }
            _ => panic!("{label}: fixture incomplete cause needs explicit field assertions: {left:?}/{right:?}"),
        }
        return;
    }
    match (left.native_value(), right.native_value()) {
        (TerminalValue::Refuted, TerminalValue::Refuted) | (TerminalValue::Tested, TerminalValue::Tested) | (TerminalValue::Failed, TerminalValue::Failed) => {},
        (TerminalValue::Unsupported(left), TerminalValue::Unsupported(right)) => assert_eq!(left, right, "{label}"),
        (TerminalValue::ToolFailed(left), TerminalValue::ToolFailed(right)) => assert_eq!(left, right, "{label}"),
        (TerminalValue::Declined { cause: left_cause, code: left }, TerminalValue::Declined { cause: right_cause, code: right }) => { assert_eq!(left_cause, right_cause, "{label}"); assert_eq!(left, right, "{label}"); },
        _ => panic!("{label}: fixture terminal differs or needs explicit field assertions: {left:?}/{right:?}"),
    }
}
