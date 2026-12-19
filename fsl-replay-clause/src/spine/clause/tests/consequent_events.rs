// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1269 (FR-109-AC-11 to FR-109-AC-13): the native consequent source
//! events of `run_clause`, derived from the checked clause run and compared
//! with the checked package's source map.

use super::refinement::current_report;
use super::*;
use crate::spine::clause::ClauseRunReport;
use crate::spine::clause::run_clause;
use fsl_foundation::consequent::{ConsequentContextKind, ConsequentObservationLimits};
use crate::spine::clause::{ConsequentEventRefusal, ConsequentSourceEvent, ConsequentSourceEvents};
use fsl_foundation::consequent::ConsequentState;
use filament_checked::node::{Connective, NodeKind};
use fsl_foundation::source::provenance::SourceRegion;

const NO_CYCLE_BODY: &str = "not reaches(self, self, next)";

fn event_unit(body: &str) -> String {
    unit_and_packages()
        .0
        .replace(
            "invariant NoCycle",
            "type EventFlag = Boolean;\ninvariant NoCycle",
        )
        .replace(NO_CYCLE_BODY, body)
}

/// The `NoCycle` request over `chain` with its body replaced by `body`.
fn request_with_body(body: &str, chain: &[(&str, Option<&str>)]) -> ClauseRunRequest {
    let (mut request, _) = no_cycle_request(chain);
    // Assign the source rather than destructure it: `ClauseRunSource` is
    // `#[non_exhaustive]` and gains a variant under `filament-extraction`, so a
    // pattern is irrefutable in one build and refutable in the other.
    let text = event_unit(body);
    request.source = ClauseRunSource::Program {
        identity: source(),
        path: "clause-run.native".to_owned(),
        bytes: text.into_bytes(),
    };
    request
}

/// Compile the request's own source and return the checked package's
/// source-map regions (implication, consequent) of
/// every `implies` node of the `NoCycle` body, in pre-order.
fn checked_implications(
    request: &ClauseRunRequest,
    body: &str,
) -> Vec<(SourceRegion, SourceRegion)> {
    let text = event_unit(body);
    let composed = compose(
        source(),
        "clause-run.native",
        text.as_bytes(),
        &request.packages,
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .unwrap_or_else(|refusal| panic!("compile refused: {refusal:?}"));
    let graph = composed.package.checker_record();
    let clause = graph
        .checked()
        .state_clause("NoCycle")
        .expect("NoCycle is declared");
    let mut pending = vec![clause.body().root()];
    let mut found = Vec::new();
    while let Some(node) = pending.pop() {
        if let NodeKind::Connective(Connective::Implies, _, _, consequent) = node.kind() {
            found.push((
                graph.region(node.location()).expect("implication region"),
                graph
                    .region(node.at(*consequent).location())
                    .expect("consequent region"),
            ));
        }
        pending.extend(node.children().into_iter().rev());
    }
    found
}

fn produced(report: &ClauseRunReport) -> &[ConsequentSourceEvent] {
    let ConsequentSourceEvents::Produced(events) = &report.consequent_source_events else {
        panic!("expected events, got {:?}", report.consequent_source_events);
    };
    events.as_slice()
}

fn states(report: &ClauseRunReport) -> Vec<ConsequentState> {
    produced(report).iter().map(|event| event.state).collect()
}

/// Run `body` over `chain`, assert the events' identity equals the checked
/// package source map's, and return the report.
fn run_checked(body: &str, chain: &[(&str, Option<&str>)]) -> ClauseRunReport {
    let request = request_with_body(body, chain);
    let checked = checked_implications(&request, body);
    let report = run_clause(request).expect("a well-formed request reports");
    let events = produced(&report);
    assert_eq!(events.len(), checked.len(), "{body}");
    for (position, (event, (implication, consequent))) in events.iter().zip(&checked).enumerate() {
        assert_eq!(event.index, position, "{body}");
        assert_eq!(&event.implication, implication, "{body}");
        assert_eq!(&event.consequent, consequent, "{body}");
    }
    report
}

/// FR-109-AC-11: nested implications under `and`, `or`, `not` and `implies`
/// are each reported once, indexed in pre-order, with the state native
/// evaluation gave them and the identity of the checked source map.
#[trace("TC-1269", "FR-109-AC-11")]
#[test]
fn nested_implications_report_indexed_states_with_checked_identity() {
    use ConsequentState::{Entered, NotReached, Skipped};
    let a: &[(&str, Option<&str>)] = &[("a", None)];

    let and = run_checked(
        "(true implies true) and (false implies (true implies false))",
        a,
    );
    assert_eq!(and.disposition.truth(), Some(true));
    assert_eq!(states(&and), [Entered, Skipped, NotReached]);

    // The left disjunct is true, so the right operand is never reached.
    let or = run_checked(
        "(true implies true) or (true implies (false implies true))",
        a,
    );
    assert_eq!(states(&or), [Entered, NotReached, NotReached]);

    // A false left disjunct reaches the right operand.
    let or_right = run_checked("(true implies false) or (false implies true)", a);
    assert_eq!(or_right.disposition.truth(), Some(true));
    assert_eq!(states(&or_right), [Entered, Skipped]);

    let not = run_checked("not (true implies (false implies true))", a);
    assert_eq!(not.disposition.truth(), Some(false));
    assert_eq!(states(&not), [Entered, Skipped]);

    // An implication nested in the antecedent position, under `not` and `or`.
    let deep = run_checked("not ((false implies true) or (true implies false))", a);
    assert_eq!(states(&deep), [Skipped, NotReached]);

    let short = run_checked("false and (true implies true)", a);
    assert_eq!(states(&short), [NotReached]);

    // Antecedents from data: the snapshot alone selects the state.
    let body = "present(deref(self).next) implies true";
    let with_next = run_checked(body, &[("a", Some("b")), ("b", None)]);
    assert_eq!(states(&with_next), [Entered]);
    assert_eq!(states(&run_checked(body, a)), [Skipped]);
}

/// A falsified clause reports its events, and a clause with no implication
/// reports an empty produced list, not a refusal.
#[test]
fn a_falsified_clause_and_a_clause_without_implications_report_produced_events() {
    let falsified = run_checked("true implies false", &[("a", None)]);
    assert_eq!(falsified.disposition.truth(), Some(false));
    assert_eq!(states(&falsified), [ConsequentState::Entered]);

    let plain = run_checked(NO_CYCLE_BODY, &[("a", None)]);
    assert_eq!(plain.disposition.truth(), Some(true));
    assert_eq!(
        plain.consequent_source_events,
        ConsequentSourceEvents::Produced(Vec::new())
    );
}

/// A refinement-style invariant over the ConfigVersion model reports its
/// entered consequent in a satisfied and in a violated run.
#[test]
fn a_refinement_clause_reports_its_consequent_for_both_verdicts() {
    let satisfied = current_report("ParentOrder", 1, 2);
    assert_eq!(satisfied.disposition.truth(), Some(true));
    let violated = current_report("ParentOrder", 3, 2);
    assert_eq!(violated.disposition.truth(), Some(false));
    for report in [&satisfied, &violated] {
        assert_eq!(states(report), [ConsequentState::Entered]);
        assert_eq!(produced(report)[0].index, 0);
    }
    assert_eq!(
        produced(&satisfied)[0].implication,
        produced(&violated)[0].implication,
        "one checked implication has one source identity across runs"
    );
}

/// FR-109-AC-12: an implication the evaluation cannot decide is a typed
/// refusal, never `NotReached`, and the run's truth is unchanged.
#[trace("TC-1269", "FR-109-AC-12")]
#[test]
fn undecidable_consequents_refuse_typed_and_keep_the_truth() {
    let chain: &[(&str, Option<&str>)] = &[("a", Some("b")), ("b", None)];
    let refusal = |body: &str| {
        let report = run_clause(request_with_body(body, chain)).expect("reports");
        assert_eq!(report.disposition.truth(), Some(true), "{body}");
        let ConsequentSourceEvents::Refused(refusal) = report.consequent_source_events else {
            panic!("{body}: expected a refusal");
        };
        refusal
    };
    assert_eq!(
        refusal("forall(n in M::all_nodes : present(deref(n).next) implies true)"),
        ConsequentEventRefusal::UnderBinder
    );
    assert_eq!(
        refusal("exists(n in M::all_nodes : present(deref(n).next) implies true)"),
        ConsequentEventRefusal::UnderBinder
    );
    assert_eq!(
        refusal("hasNext(self) implies true"),
        ConsequentEventRefusal::CalledFunction
    );
}

/// The stable codes of the refusals are distinct and documented.
#[test]
fn refusal_codes_are_stable() {
    assert_eq!(
        [
            ConsequentEventRefusal::UnderBinder.code(),
            ConsequentEventRefusal::CalledFunction.code(),
            ConsequentEventRefusal::DecisionNotRecorded.code(),
            ConsequentEventRefusal::Temporal.code(),
            ConsequentEventRefusal::SourceRegionUnavailable.code(),
        ],
        [
            "consequent-events-under-binder",
            "consequent-events-called-function",
            "consequent-events-decision-not-recorded",
            "consequent-events-temporal-clause",
            "consequent-events-source-region-unavailable",
        ]
    );
}

/// FR-109-AC-13: a run that completes no Boolean truth, or selects a
/// function, reports no events (`Unavailable`), never an empty list.
#[trace("TC-1269", "FR-109-AC-13")]
#[test]
fn runs_without_a_boolean_truth_report_unavailable_events() {
    // An exhausted work budget completes no truth after a successful
    // evaluation call. With the truth gate removed the missing decisions
    // would surface as a refusal here.
    let mut exhausted = request_with_body("true implies true", &[("a", None)]);
    exhausted.accounting = default_accounting(0);
    let exhausted = run_clause(exhausted).expect("reports");
    assert_eq!(exhausted.disposition.truth(), None);
    assert_eq!(
        exhausted.consequent_source_events,
        ConsequentSourceEvents::Unavailable
    );

    let (mut function, label) = no_cycle_request(&[("a", None)]);
    function.selection = ClauseRunSelection::Function {
        name: "seven".to_owned(),
        arguments: Vec::new(),
        snapshot: label,
        snapshot_path: None,
    };
    let function = run_clause(function).expect("reports");
    assert_eq!(
        function.consequent_source_events,
        ConsequentSourceEvents::Unavailable
    );
}

fn observation_limits() -> ConsequentObservationLimits {
    ConsequentObservationLimits {
        retained_bytes: 1_000_000,
        work_units: 100_000,
    }
}

fn native_observation(
    body: &str,
    limits: ConsequentObservationLimits,
) -> (
    std::sync::Arc<fsl_package::CheckedPackage>,
    fsl_eval::value::ConsequentObservation,
) {
    let request = request_with_body(body, &[("a", None)]);
    let text = event_unit(body).replace("present(deref(n).next)", "true and (true implies true)");
    let package = compose(
        source(),
        "clause-run.native",
        text.as_bytes(),
        &request.packages,
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .unwrap()
    .package;
    let clause = package.checked().state_clause("NoCycle").unwrap();
    let observations = no_cycle_observations(
        clause.identity().clone(),
        node_environment(
            package.checked().scope().types(),
            clause.context().clone(),
            &["a"],
        ),
        node_reference(clause.context().clone(), "a"),
    );
    let mut evaluation = package
        .evaluate_clause_observed(
            &QualifiedName::unqualified("NoCycle").unwrap(),
            &observations,
            &mut Meter::new(default_accounting(100_000)),
            limits,
        )
        .unwrap();
    (package, evaluation.take_consequent_observation().unwrap())
}

#[trace("FR-107-AC-23", "FR-109-AC-17", "FR-096-AC-1")]
#[test]
fn observed_cold_source_lookup_admits_scratch_and_labels_before_allocation() {
    use fsl_eval::value::ConsequentObservationRefusal;
    use std::mem::size_of;
    let (package, recorded) = native_observation("hasNext(self)", observation_limits());
    let occurrence = recorded.events().unwrap()[0].implication.clone();
    let expected = package
        .checker_record()
        .occurrence_region(occurrence.node().clone(), occurrence.origin())
        .unwrap();
    let location = package
        .checked()
        .occurrences()
        .resolve(&occurrence.node().clone(), occurrence.origin())
        .unwrap();
    assert!(matches!(
        &location.origin,
        filament_semantic_value::location::ExpressionOwner::Body { .. }
    ));
    let depth = location.depth();
    assert!(depth > 0);
    let capacity = depth.next_power_of_two();
    let growths = u64::from(capacity.trailing_zeros()) + 1;
    let pending_bytes = size_of::<&fsl_semantics::check::SourceCheckedGraph>();
    let scratch_bytes = pending_bytes + capacity * size_of::<usize>();
    let label_bytes = expected.source().authority().len() + expected.source().identity().len();
    let exact_bytes = u64::try_from(scratch_bytes + label_bytes).unwrap();
    let exact_work = 2 * u64::try_from(depth).unwrap() + 4;
    let _ = allocation_counter::measure(|| {});
    // Function form_spans are owned by SourceCheckedGraph. Verify the clone's cold
    // cache through the ordinary production lookup, then its warm control.
    let probe = package.checker_record().clone();
    let cold_probe = allocation_counter::measure(|| {
        assert!(probe
            .occurrence_region_ref(occurrence.node(), occurrence.origin())
            .is_some())
    });
    assert!(
        cold_probe.count_total > 0,
        "the cloned function span cache must actually be cold"
    );
    let warm_probe = allocation_counter::measure(|| {
        assert!(probe
            .occurrence_region_ref(occurrence.node(), occurrence.origin())
            .is_some())
    });
    assert_eq!(
        warm_probe.count_total, 0,
        "the same lookup must be warm after the probe"
    );
    for (bytes, work, allocations, completes) in [
        (0, exact_work, 0, false),
        (
            u64::try_from(pending_bytes + size_of::<usize>() - 1).unwrap(),
            exact_work,
            1,
            false,
        ),
        (exact_bytes - 1, exact_work, 1 + growths, false),
        (exact_bytes, exact_work - 1, 1 + growths, false),
        (exact_bytes, exact_work, 3 + growths, true),
    ] {
        // Clone the same owned function spans verified cold by the probe.
        let cold = package.checker_record().clone();
        let (_, mut observation) = native_observation(
            "true",
            ConsequentObservationLimits {
                retained_bytes: bytes,
                work_units: work,
            },
        );
        assert!(observation.events().unwrap().is_empty());
        let mut result = None;
        let measured = allocation_counter::measure(|| {
            result = Some(super::super::observed_region(
                &cold,
                &occurrence,
                &mut observation,
            ))
        });
        assert_eq!(
            measured.count_total, allocations,
            "bytes={bytes}, work={work}: only admitted path/owner buffers and labels may allocate"
        );
        if completes {
            assert_eq!(result.unwrap().unwrap(), Some(expected.clone()));
        } else {
            assert_eq!(result.unwrap(), Err(ConsequentObservationRefusal::Limit));
        }
        let still_cold = allocation_counter::measure(|| {
            assert!(cold
                .occurrence_region_ref(occurrence.node(), occurrence.origin())
                .is_some())
        });
        assert!(
            still_cold.count_total > 0,
            "the bounded lookup must leave the reach cache cold"
        );
    }
}

fn same_usage(actual: &crate::spine::clause::ClauseRunUsage, expected: &crate::spine::clause::ClauseRunUsage) {
    assert_eq!(actual.admission_consumed, expected.admission_consumed);
    assert_eq!(actual.evaluation_consumed, expected.evaluation_consumed);
    assert_eq!(
        (
            actual.evaluation_admissions,
            actual.temporal_visits,
            actual.trace_positions,
            actual.ledger_positions
        ),
        (
            expected.evaluation_admissions,
            expected.temporal_visits,
            expected.trace_positions,
            expected.ledger_positions
        )
    );
}

fn run_observed(body: &str) -> ClauseRunReport {
    let mut comparison_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 16_777_216,
        },
    );
    let chain = &[("a", Some("b")), ("b", None)];
    let ordinary = run_clause(request_with_body(body, chain)).expect("ordinary report");
    let report = run_clause(crate::spine::clause::ClauseRun {
        consequent_limits: Some(observation_limits()),
        ..crate::spine::clause::ClauseRun::from(request_with_body(body, chain))
    })
    .expect("observed report");
    assert_eq!(
        report.disposition.truth(),
        ordinary.disposition.truth(),
        "{body}"
    );
    same_usage(&report.usage, &ordinary.usage);
    assert!(super::witness::records_equal(
        (report.witness).as_ref(),
        (ordinary.witness).as_ref(),
        &mut comparison_owner
    ));
    assert_eq!(
        report.binding.as_ref().map(|binding| &binding.package_id),
        ordinary.binding.as_ref().map(|binding| &binding.package_id)
    );
    let request = request_with_body(body, chain);
    let text = event_unit(body);
    let compiled = compose(
        source(),
        "clause-run.native",
        text.as_bytes(),
        &request.packages,
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .expect("independent source-map oracle");
    for event in produced(&report) {
        if let Some(occurrence) = &event.occurrence {
            assert_eq!(
                Some(event.implication.clone()),
                compiled
                    .package
                    .checker_record()
                    .occurrence_region(occurrence.node().clone(), occurrence.origin()),
                "native site resolves to its exact checked occurrence"
            );
        }
    }
    report
}

#[trace("TC-1269", "FR-109-AC-15", "FR-107-AC-21")]
#[test]
fn observed_binder_families_report_actual_element_decisions() {
    use ConsequentState::{Entered, Skipped};
    let cases: &[(&str, &[ConsequentState])] = &[
        (
            "forall(n in seq(i in 0 .. 3: i): n < 2 implies true)",
            &[Entered, Entered, Skipped, Skipped],
        ),
        (
            "exists(n in seq(i in 0 .. 3: i): n < 2 implies false)",
            &[Entered, Entered, Skipped],
        ),
        (
            "forall(b in map(n in seq(i in 0 .. 3: i): n < 2 implies true): b)",
            &[Entered, Entered, Skipped, Skipped],
        ),
        (
            "forall(n in filter(n in seq(i in 0 .. 3: i): n < 2 implies true): true)",
            &[Entered, Entered, Skipped, Skipped],
        ),
        (
            "forall(b in seq(n in 0 .. 3: n < 2 implies true): b)",
            &[Entered, Entered, Skipped, Skipped],
        ),
        (
            "fold<EventFlag>(acc, n in seq(i in 0 .. 3: i): n < 2 implies acc, identity: true)",
            &[Entered, Entered, Skipped, Skipped],
        ),
    ];
    for (body, expected) in cases {
        let report = run_observed(body);
        assert_eq!(
            states(&report),
            *expected,
            "{body}: {:?}",
            report.disposition
        );
        for (index, event) in produced(&report).iter().enumerate() {
            assert_eq!(event.index, index);
            let context = event.context.as_ref().expect("actual binder context");
            assert!(
                matches!(context.arena[context.index].kind, ConsequentContextKind::Element { index: position } if position == u64::try_from(index).unwrap())
            );
            assert!(event.occurrence.is_some());
        }
    }
}

#[trace("TC-1269", "FR-109-AC-15", "FR-107-AC-21")]
#[test]
fn observed_empty_early_exit_duplicate_and_nested_elements_are_distinct() {
    use ConsequentState::{Entered, NotReached, Skipped};
    let empty = run_observed("forall(n in seq(i in 1 .. 0: i): true implies false)");
    assert!(produced(&empty).is_empty());
    let stopped = run_observed("forall(n in seq(i in 0 .. 3: i): true implies false)");
    assert_eq!(states(&stopped), [Entered]);
    let repeated = run_observed("forall(n in seq(i in 0 .. 3: 0): n = 0 implies true)");
    assert_eq!(states(&repeated), [Entered; 4]);
    let contexts: Vec<_> = produced(&repeated)
        .iter()
        .map(|event| event.context.as_ref().unwrap().index)
        .collect();
    assert_eq!(
        contexts
            .iter()
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        4
    );
    let branch = run_observed("forall(n in seq(i in 0 .. 1: i): if n = 0 then (true implies true) else (false implies true))");
    assert_eq!(states(&branch), [Entered, NotReached, NotReached, Skipped]);
    let nested = run_observed(
        "forall(n in seq(i in 0 .. 1: i): forall(m in seq(j in 0 .. 1: j): n = m implies true))",
    );
    assert_eq!(states(&nested), [Entered, Skipped, Skipped, Entered]);
    for event in produced(&nested) {
        let context = event.context.as_ref().unwrap();
        assert!(
            context.arena[context.index].parent.is_some(),
            "inner context retains its actual parent"
        );
    }
}

#[trace("TC-1269", "FR-109-AC-15", "FR-107-AC-21", "FR-107-AC-23")]
#[test]
fn observed_only_over_filter_keeps_the_uncharged_outer_visit_actual() {
    let report = run_observed(
        "only(n in M::all_nodes where (present(deref(n).next) implies false): true implies true)",
    );
    assert_eq!(
        states(&report),
        [
            ConsequentState::Entered,
            ConsequentState::Skipped,
            ConsequentState::Entered
        ]
    );
    let events = produced(&report);
    let outer = events[2].context.as_ref().expect("actual Only body visit");
    assert!(matches!(
        outer.arena[outer.index].kind,
        ConsequentContextKind::Element { index: 0 }
    ));
    assert_ne!(outer.index, events[0].context.as_ref().unwrap().index);
    assert_ne!(outer.index, events[1].context.as_ref().unwrap().index);
}

#[trace("TC-1269", "FR-109-AC-16", "FR-107-AC-22")]
#[test]
fn observed_calls_repeat_actual_function_body_contexts() {
    let body = "forall(n in M::all_nodes: hasNext(n) and hasNext(n))";
    let mut request = request_with_body(body, &[("a", Some("b")), ("b", None)]);
    let text = event_unit(body).replace(
        "{ present(deref(n).next) }",
        "{ present(deref(n).next) implies true }",
    );
    request.source = ClauseRunSource::Program {
        identity: source(),
        path: "clause-run.native".to_owned(),
        bytes: text.into_bytes(),
    };
    let report = run_clause(crate::spine::clause::ClauseRun {
        consequent_limits: Some(observation_limits()),
        ..crate::spine::clause::ClauseRun::from(request)
    })
    .expect("report");
    assert_eq!(
        states(&report),
        [
            ConsequentState::Entered,
            ConsequentState::Entered,
            ConsequentState::Skipped,
            ConsequentState::Skipped
        ]
    );
    let contexts: Vec<_> = produced(&report)
        .iter()
        .map(|event| {
            let context = event.context.as_ref().expect("call context");
            assert!(matches!(
                &context.arena[context.index].kind,
                ConsequentContextKind::Call { .. }
            ));
            assert!(
                context.arena[context.index].parent.is_some(),
                "called under element"
            );
            context.index
        })
        .collect();
    assert_eq!(
        contexts
            .iter()
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        4
    );
    assert_eq!(
        produced(&report)[0].implication,
        produced(&report)[3].implication
    );
}

#[trace("TC-1269", "FR-109-AC-16", "FR-107-AC-22")]
#[test]
fn observed_nested_calls_keep_both_actual_parent_frames() {
    let body = "forall(n in M::all_nodes: hasNext(n))";
    let mut request = request_with_body(body, &[("a", Some("b")), ("b", None)]);
    let text = event_unit(body).replace("{ present(deref(n).next) }", "{ nested(n) }");
    let text = format!("{text}\nfunction nested using v(n: M::Node): Boolean pure {{ present(deref(n).next) implies true }}\n");
    request.source = ClauseRunSource::Program {
        identity: source(),
        path: "clause-run.native".to_owned(),
        bytes: text.into_bytes(),
    };
    let report = run_clause(crate::spine::clause::ClauseRun {
        consequent_limits: Some(observation_limits()),
        ..crate::spine::clause::ClauseRun::from(request)
    })
    .unwrap();
    assert_eq!(
        states(&report),
        [ConsequentState::Entered, ConsequentState::Skipped]
    );
    for event in produced(&report) {
        let context = event.context.as_ref().unwrap();
        let inner = &context.arena[context.index];
        assert!(matches!(&inner.kind, ConsequentContextKind::Call { .. }));
        let outer = &context.arena[inner.parent.expect("actual outer call")];
        assert!(matches!(&outer.kind, ConsequentContextKind::Call { .. }));
        let element = &context.arena[outer.parent.expect("actual element")];
        assert!(matches!(
            &element.kind,
            ConsequentContextKind::Element { .. }
        ));
        assert!(element.parent.is_none());
    }
}

#[trace("TC-1269", "FR-109-AC-13", "FR-109-AC-17", "FR-107-AC-23")]
#[test]
fn observed_undefined_only_does_not_treat_mapped_false_as_native_boolean() {
    let mut comparison_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 16_777_216,
        },
    );
    let body = "only(n in M::all_nodes: true implies true)";
    let chain = &[("a", Some("b")), ("b", None)];
    let ordinary = run_clause(request_with_body(body, chain)).unwrap();
    assert_eq!(
        ordinary.disposition.truth(),
        Some(false),
        "Only over two objects is a mapped undefined violation"
    );
    let observed = run_clause(crate::spine::clause::ClauseRun {
        consequent_limits: Some(observation_limits()),
        ..crate::spine::clause::ClauseRun::from(request_with_body(body, chain))
    })
    .unwrap();
    assert_eq!(observed.disposition.truth(), ordinary.disposition.truth());
    assert_eq!(
        observed.consequent_source_events,
        ConsequentSourceEvents::Unavailable
    );
    same_usage(&observed.usage, &ordinary.usage);
    assert!(super::witness::records_equal(
        (observed.witness).as_ref(),
        (ordinary.witness).as_ref(),
        &mut comparison_owner
    ));
}

#[trace("TC-1269", "FR-109-AC-17", "FR-107-AC-23")]
#[test]
fn observed_limits_refuse_whole_expansion_and_preserve_legacy_small_budget() {
    let mut comparison_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 16_777_216,
        },
    );
    let body = "forall(n in seq(i in 0 .. 3: i): false implies (true implies true))";
    let chain = &[("a", None)];
    let ordinary = run_clause(request_with_body(body, chain)).expect("report");
    for limits in [
        ConsequentObservationLimits {
            retained_bytes: 0,
            work_units: 100_000,
        },
        ConsequentObservationLimits {
            retained_bytes: 1_000_000,
            work_units: 0,
        },
        ConsequentObservationLimits {
            retained_bytes: 1_000_000,
            work_units: 8,
        },
    ] {
        let report = run_clause(crate::spine::clause::ClauseRun {
            consequent_limits: Some(limits),
            ..crate::spine::clause::ClauseRun::from(request_with_body(body, chain))
        })
        .expect("report");
        assert_eq!(
            report.consequent_source_events,
            ConsequentSourceEvents::Refused(ConsequentEventRefusal::ObservationLimit)
        );
        same_usage(&report.usage, &ordinary.usage);
        assert_eq!(report.disposition.truth(), ordinary.disposition.truth());
        assert!(super::witness::records_equal(
            (report.witness).as_ref(),
            (ordinary.witness).as_ref(),
            &mut comparison_owner
        ));
    }
    let skipped = std::iter::repeat_n("(true implies true)", 100)
        .collect::<Vec<_>>()
        .join(" and ");
    for body in [
        format!("false and ({skipped})"),
        "false and forall(n in M::all_nodes: hasNext(n) implies true)".to_owned(),
        "forall(n in M::all_nodes: true) and (false implies true)".to_owned(),
    ] {
        let ordinary = run_clause(request_with_body(&body, chain)).expect("report");
        let work = ordinary
            .usage
            .evaluation_consumed
            .iter()
            .find(|(kind, _)| *kind == filament_exact::LimitKind::WorkUnits)
            .unwrap()
            .1;
        let mut request = request_with_body(&body, chain);
        request.accounting.work_units = work;
        let observed = run_clause(crate::spine::clause::ClauseRun {
            consequent_limits: Some(ConsequentObservationLimits {
                retained_bytes: 0,
                work_units: 0,
            }),
            ..crate::spine::clause::ClauseRun::from(request)
        })
        .expect("report");
        assert_eq!(
            observed.consequent_source_events, ordinary.consequent_source_events,
            "{body}"
        );
        same_usage(&observed.usage, &ordinary.usage);
        assert_eq!(observed.disposition.truth(), ordinary.disposition.truth());
    }
}

#[trace(
    "TC-1269",
    "FR-107-AC-21",
    "FR-107-AC-22",
    "FR-107-AC-23",
    "FR-109-AC-17"
)]
#[test]
fn observed_source_and_admitted_package_share_native_recording() {
    let body = "let q: Sequence<Integer>[1, 1] = sequence[0] in forall(n in q: n = 0 implies true)";
    let request = request_with_body(body, &[("a", None)]);
    let text = event_unit(body);
    let compiled = compose(
        source(),
        "clause-run.native",
        text.as_bytes(),
        &request.packages,
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .expect("compile");
    let package = &compiled.package;
    let clause = package.checked().state_clause("NoCycle").expect("clause");
    let observations = no_cycle_observations(
        clause.identity().clone(),
        node_environment(
            package.checked().scope().types(),
            clause.context().clone(),
            &["a"],
        ),
        node_reference(clause.context().clone(), "a"),
    );
    let name = QualifiedName::unqualified("NoCycle").unwrap();
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let native = package
        .evaluate_clause_observed(
            &name,
            &observations,
            &mut native_meter,
            observation_limits(),
        )
        .expect("source evaluation");
    let limits = fsl_package_base::V2ReadLimits::fixture();
    let read = fsl_package::read_evaluation_package(
        package,
        LibraryName::new(package.checked().package_name()).unwrap(),
        &request.packages,
        limits,
        EmitLimits::fixture(),
    )
    .expect("read package");
    let rows = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &mut limits.native_join_budget(),
    )
    .expect("admitted identity rows");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &mut limits.native_join_budget(),
    )
    .expect("admitted equality witness");
    let bare = fsl_package::BarePackage::new(read.admitted())
        .with_supply(
            fsl_package::BareSupply {
                identities: &rows,
                equality: Some(&equality),
            },
            &mut limits.native_join_budget(),
        )
        .expect("bare view");
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let bare = bare
        .evaluate_clause_observed(&name, &observations, &mut bare_meter, observation_limits())
        .expect("package evaluation");
    let native_observation = native
        .consequent_observation()
        .expect("enabled source observation");
    let bare_observation = bare
        .consequent_observation()
        .expect("enabled package observation");
    assert_eq!(
        native_observation.events().expect("complete source events"),
        bare_observation.events().expect("complete package events")
    );
    assert_eq!(native_observation.contexts(), bare_observation.contexts());
    assert_eq!(
        native_meter.admitted_charges(),
        bare_meter.admitted_charges()
    );
    assert!(boolean_outcome(native.evaluation));
    assert!(boolean_outcome(bare.evaluation));
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let ordinary = package
        .evaluate_clause(&name, &observations, &mut ordinary_meter)
        .expect("ordinary evaluation");
    assert!(
        ordinary.consequent_observation().is_none(),
        "ordinary mode retains no extra recording"
    );
    assert_eq!(
        native_meter.admitted_charges(),
        ordinary_meter.admitted_charges()
    );
    let work = native_meter.consumed(filament_exact::LimitKind::WorkUnits);
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let short = package
        .evaluate_clause_observed(&name, &observations, &mut short_meter, observation_limits())
        .expect("native stopped evaluation");
    assert!(
        short.consequent_observation().unwrap().events().is_err(),
        "a non-Boolean native stop never advertises a complete stream"
    );
    let recording_only = ConsequentObservationLimits {
        retained_bytes: 1_000_000,
        work_units: 4,
    };
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let recording = package
        .evaluate_clause_observed(&name, &observations, &mut recording_meter, recording_only)
        .unwrap();
    assert_eq!(
        recording
            .consequent_observation()
            .unwrap()
            .events()
            .expect("one context, one pending task and two implication actions fit four units")
            .len(),
        1
    );
    let converted = run_clause(crate::spine::clause::ClauseRun {
        consequent_limits: Some(recording_only),
        ..crate::spine::clause::ClauseRun::from(request_with_body(body, &[("a", None)]))
    })
    .unwrap();
    assert_eq!(converted.disposition.truth(), Some(true));
    assert_eq!(
        converted.consequent_source_events,
        ConsequentSourceEvents::Refused(ConsequentEventRefusal::ObservationLimit),
        "output conversion draws on the remaining native observation allowance"
    );
}

#[trace("TC-1269", "FR-109-AC-16", "FR-107-AC-22")]
#[test]
fn observed_imported_bodies_keep_their_own_package_and_source() {
    let mut request = request_with_body("g::probe(0) and g::probe(1)", &[("a", None)]);
    let text = unit_and_packages()
        .0
        .replace(NO_CYCLE_BODY, "g::probe(0) and g::probe(1)")
        .replace(
            "model M =",
            "import \"test/observed-library\" as g;\nmodel M =",
        );
    request.source = ClauseRunSource::Program {
        identity: source(),
        path: "clause-run.native".to_owned(),
        bytes: text.into_bytes(),
    };
    request.dependencies = DependencyInput::new(vec![SuppliedLibrary {
        identity: "test/observed-library".to_owned(),
        source: fsl_foundation::SourceIdentity::new("library-authority", "library-source"),
        path: "library.native".to_owned(),
        bytes: b"language \"ix:native\" edition \"1-draft\"; profile v = \"filament.value.complete/v1\"; function probe using v(x: Int[0, 9]): Boolean pure { x = 0 implies true }".to_vec(),
    }]).expect("dependency input");
    let report = run_clause(crate::spine::clause::ClauseRun {
        consequent_limits: Some(observation_limits()),
        ..crate::spine::clause::ClauseRun::from(request)
    })
    .expect("observed report");
    assert_eq!(
        states(&report),
        [ConsequentState::Entered, ConsequentState::Skipped]
    );
    for event in produced(&report) {
        assert_eq!(event.implication.source().authority(), "library-authority");
        assert_eq!(event.implication.source().identity(), "library-source");
        assert_eq!(event.consequent.source(), event.implication.source());
        assert_eq!(
            event.occurrence.as_ref().unwrap().node().package(),
            "test/observed-library"
        );
        assert!(event.context.is_some());
    }
    assert_ne!(
        produced(&report)[0].context.as_ref().unwrap().index,
        produced(&report)[1].context.as_ref().unwrap().index
    );
}

#[trace("TC-1269", "FR-109-AC-13", "FR-109-AC-17", "FR-107-AC-23")]
#[test]
fn observed_native_stops_and_direct_function_selection_remain_unavailable() {
    let mut comparison_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 16_777_216,
        },
    );
    let body = "forall(n in seq(i in 0 .. 3: i): true implies true)";
    let ordinary = run_clause(request_with_body(body, &[("a", None)])).unwrap();
    let total = ordinary
        .usage
        .evaluation_consumed
        .iter()
        .find(|(kind, _)| *kind == filament_exact::LimitKind::WorkUnits)
        .unwrap()
        .1;
    for work in [0, total - 1] {
        let mut request = request_with_body(body, &[("a", None)]);
        request.accounting.work_units = work;
        let observed = run_clause(crate::spine::clause::ClauseRun {
            consequent_limits: Some(observation_limits()),
            ..crate::spine::clause::ClauseRun::from(request)
        })
        .unwrap();
        assert_eq!(observed.disposition.truth(), None);
        assert_eq!(
            observed.consequent_source_events,
            ConsequentSourceEvents::Unavailable
        );
        let mut request = request_with_body(body, &[("a", None)]);
        request.accounting.work_units = work;
        let reference = run_clause(request).unwrap();
        same_usage(&observed.usage, &reference.usage);
        assert!(super::witness::records_equal(
            (observed.witness).as_ref(),
            (reference.witness).as_ref(),
            &mut comparison_owner
        ));
    }
    let (mut request, snapshot) = no_cycle_request(&[("a", None)]);
    request.selection = ClauseRunSelection::Function {
        name: "isPositive".to_owned(),
        arguments: vec![ClauseArgument {
            parameter: "n".to_owned(),
            value: ClauseArgumentValue::Integer(1),
        }],
        snapshot,
        snapshot_path: None,
    };
    let report = run_clause(crate::spine::clause::ClauseRun {
        consequent_limits: Some(observation_limits()),
        ..crate::spine::clause::ClauseRun::from(request)
    })
    .unwrap();
    assert_eq!(report.disposition.truth(), Some(true));
    assert_eq!(
        report.consequent_source_events,
        ConsequentSourceEvents::Unavailable
    );
}
