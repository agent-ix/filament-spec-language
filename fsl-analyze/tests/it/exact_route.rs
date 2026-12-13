// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-5 routing over operation-owned subjects and source provisions.
//! Caller-supplied dispositions exercise the FSL provider boundary; actual
//! codegen negotiation belongs to its external integration tests. Other
//! TC-762 engine members remain separately covered.

mod completion_boundaries;

use filament_checked::model::capability::Capability;
use filament_exact::{Cancel, CancelCause, Integer, Rational};
use filament_semantic_value::catalog::CatalogCode;
use fsl_analyze::analyze::{
    analyze, Aggregate, AnalyzeLimits, AnalyzeOutcome, AnalyzeRequest, ClaimItem, DeadlineSupply,
    Engines, ItemForm, ItemOptions, NegotiatedItem, ProbabilisticItem, ProbabilisticLimits,
    TemporalItem,
};
use fsl_analyze::exact_probabilistic::ExactProbLimits;
use fsl_analyze::provider;
use fsl_eval::simulation::ExplorationLimits;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::{
    Certification, IncompleteCause, ModelCheckLimit, ModelCheckLimits, ProofBasis,
    ProofRefusalCause, TerminalRecord, TerminalValue,
};
use fsl_route::{
    request::ExtentClassification, routing::RouteDisposition, Candidate, EvidenceKind,
};
use ix_trace_rs::trace;

use crate::prob_world::{self, World};

const CLAIMS: &str =
    "probabilistic Likely using inf on M over (m: M::Msg) under every scheduler on origin \
     { probability >= 0.95 [ eventually holds(m.delivered) ] }\n";

fn item(world: &World, index: usize, limits: ExactProbLimits) -> NegotiatedItem {
    let candidate = Candidate::new(BackendId::new("en-5"));
    NegotiatedItem {
        item: ClaimItem {
            request_index: RequestIndex::new(index),
            claim: world
                .claim("Likely")
                .claim()
                .occurrence()
                .expect("authored claim")
                .clone(),
            kind: Capability::ProbabilisticSatisfaction,
            extent: ExtentClassification::Unbounded {
                finite_bound_available: true,
            },
            backend: Some(BackendId::new("en-5")),
            candidates: vec![candidate.clone()],
            options: ItemOptions {
                required: true,
                ..ItemOptions::default()
            },
            form: Some(ItemForm::Probabilistic(ProbabilisticItem {
                evidence: EvidenceKind::Exact,
                limits: ProbabilisticLimits::Exact(limits),
                method: None,
                seed: None,
                sampler: None,
                max_witnesses: None,
                workers: None,
                symmetry: Vec::new(),
                timed_sampling: None,
            })),
        },
        disposition: RouteDisposition::Supported(candidate),
        diagnostic: None,
    }
}

fn direct(world: &World, items: Vec<NegotiatedItem>, cancel: &Cancel) -> AnalyzeOutcome {
    analyze(
        &world.package,
        &AnalyzeRequest {
            binding: world.binding(),
            provision: world.extra.provision.clone(),
            items,
            certification: Default::default(),
            invocation: None,
        },
        &Engines::fsl().expect("the engines register"),
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        cancel,
    )
    .expect("the binding admits")
    .into_value()
}

fn served(world: &World, items: &[NegotiatedItem], cancel: &Cancel) -> Vec<TerminalRecord> {
    provider::run(
        &world.package,
        &world.binding(),
        &world.extra.provision,
        items,
        &Engines::fsl().expect("the engines register"),
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        cancel,
        Default::default(),
    )
    .records
}

fn one_state() -> ExactProbLimits {
    ExactProbLimits {
        model: ModelCheckLimits {
            limits: ExplorationLimits::default().with_max_states(1),
            ..ModelCheckLimits::default()
        },
        ..ExactProbLimits::default()
    }
}

fn route_comparison_owner() -> fsl_foundation::budget::OutputAdmission {
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    crate::analyze_cli_support::output_admission_for_limits(&limits)
}

fn admit_comparison_work(owner: &mut fsl_foundation::budget::OutputAdmission, units: usize) {
    owner
        .admit_work(u64::try_from(units).unwrap_or(u64::MAX))
        .expect("the fixture comparison owner admits the compared fields");
}

fn assert_same_record(
    actual: &TerminalRecord,
    expected: &TerminalRecord,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    assert_eq!(actual.request_index(), expected.request_index());
    assert_eq!(actual.backend(), expected.backend());
    assert_eq!(
        actual.protocol_analysis_key().is_some(),
        expected.protocol_analysis_key().is_some()
    );
    assert!(
        actual.protocol_analysis_root().is_none() && expected.protocol_analysis_root().is_none()
    );
    assert_eq!(
        actual.verdict_cancellation(),
        expected.verdict_cancellation()
    );
    assert_eq!(
        actual.settled_by_disposition(),
        expected.settled_by_disposition()
    );
    assert_eq!(actual.diagnostic(), expected.diagnostic());
    assert_eq!(
        actual.disposition_detail().is_some(),
        expected.disposition_detail().is_some()
    );
    assert_eq!(
        actual.diagnostic_detail().is_some(),
        expected.diagnostic_detail().is_some()
    );
    assert_eq!(
        actual.load_buffering_diagnostics().is_some(),
        expected.load_buffering_diagnostics().is_some()
    );
    assert_eq!(
        actual.backend_transition().is_some(),
        expected.backend_transition().is_some()
    );
    assert_eq!(
        actual.backend_verdict().is_some(),
        expected.backend_verdict().is_some()
    );
    assert_eq!(
        actual.backend_basis().is_some(),
        expected.backend_basis().is_some()
    );
    assert_eq!(
        actual.replay_result().is_some(),
        expected.replay_result().is_some()
    );
    assert_eq!(actual.warning_copy_bytes(), expected.warning_copy_bytes());

    let actual_certificate = actual.exact_certificate();
    let expected_certificate = expected.exact_certificate();
    assert_eq!(actual_certificate.is_some(), expected_certificate.is_some());
    if let (Some(actual), Some(expected)) = (actual_certificate, expected_certificate) {
        let work = actual
            .values
            .iter()
            .chain(&expected.values)
            .fold(0usize, |work, value| {
                work.saturating_add(1)
                    .saturating_add(value.state.as_bytes().len())
            });
        admit_comparison_work(owner, work);
        assert_eq!(actual, expected);
    }
    for (actual, expected) in [
        (
            actual.exact_certificate_document(),
            expected.exact_certificate_document(),
        ),
        (
            actual.exact_counterpart_document(),
            expected.exact_counterpart_document(),
        ),
    ] {
        assert_eq!(actual.is_some(), expected.is_some());
        if let (Some(actual), Some(expected)) = (actual, expected) {
            assert_eq!(actual.len(), expected.len());
            admit_comparison_work(owner, actual.len());
            assert_eq!(actual, expected);
        }
    }

    let actual_warnings: Vec<_> = actual.warnings().collect();
    let expected_warnings: Vec<_> = expected.warnings().collect();
    assert_eq!(actual_warnings.len(), expected_warnings.len());
    for (actual, expected) in actual_warnings.iter().zip(&expected_warnings) {
        assert!(actual.equal_using(expected, owner).unwrap());
    }

    match (actual.value(), expected.value()) {
        (
            TerminalValue::Proved {
                basis: actual,
                certification: actual_certification,
            },
            TerminalValue::Proved {
                basis: expected,
                certification: expected_certification,
            },
        ) => {
            assert_eq!(actual_certification, expected_certification);
            let entries = match (actual, expected) {
                (
                    ProofBasis::ExactValue {
                        entries: actual, ..
                    },
                    ProofBasis::ExactValue {
                        entries: expected, ..
                    },
                ) => actual.len().saturating_add(expected.len()),
                _ => 1,
            };
            admit_comparison_work(owner, entries);
            assert_eq!(actual, expected);
        }
        (
            TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: actual_limit,
                value: actual_value,
                required: actual_required,
            }),
            TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: expected_limit,
                value: expected_value,
                required: expected_required,
            }),
        ) => {
            assert_eq!(actual_limit, expected_limit);
            assert_eq!(actual_value, expected_value);
            assert_eq!(actual_required, expected_required);
        }
        (
            TerminalValue::Declined {
                cause: actual_cause,
                code: actual_code,
            },
            TerminalValue::Declined {
                cause: expected_cause,
                code: expected_code,
            },
        ) => {
            assert_eq!(actual_cause, expected_cause);
            assert_eq!(actual_code, expected_code);
        }
        (TerminalValue::Unsupported(actual), TerminalValue::Unsupported(expected)) => {
            assert_eq!(actual, expected);
        }
        (TerminalValue::Refuted, TerminalValue::Refuted) => {}
        (actual, expected) => panic!("route results differ: {actual:?} vs {expected:?}"),
    }
}

fn assert_same_records(
    actual: &[TerminalRecord],
    expected: &[TerminalRecord],
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    assert_eq!(actual.len(), expected.len());
    for (actual, expected) in actual.iter().zip(expected) {
        assert_same_record(actual, expected, owner);
    }
}

/// The canonical exact member and source provision return equal certified
/// records. The caller supplies the negotiation disposition; real codegen
/// negotiation remains external integration evidence.
#[trace("TC-761", "TC-762", "FR-280-AC-2", "FR-281-AC-1")]
#[test]
fn exact_claim_is_certified_and_equal_through_analyze_and_provider() {
    let world = World::new(&prob_world::link(CLAIMS));
    let routed = item(&world, 7, ExactProbLimits::default());
    let analyzed = direct(&world, vec![routed.clone()], &Cancel::new());
    let records = served(&world, &[routed], &Cancel::new());
    assert_same_records(&analyzed.records, &records, &mut route_comparison_owner());
    assert_eq!(records.len(), 1);
    assert_eq!(records[0].request_index(), RequestIndex::new(7));
    assert_eq!(records[0].backend().map(BackendId::as_str), Some("en-5"));
    let TerminalValue::Proved {
        basis: ProofBasis::ExactValue { value, .. },
        certification,
    } = records[0].value()
    else {
        panic!("expected an exact proof, got {:?}", records[0].value());
    };
    assert_eq!(*certification, Certification::Certified);
    assert_eq!(
        value.value(),
        &Rational::new(Integer::from(24_i64), Integer::from(25_i64)).unwrap()
    );
    assert_eq!(analyzed.aggregate, Ok(Aggregate::Attainable));
}

/// The canonical provider and analyze entries preserve EN-5's typed budget
/// stop over the same source provision and caller disposition.
#[trace("TC-761", "TC-763", "FR-280-AC-2", "FR-281-AC-6")]
#[test]
fn exact_state_budget_settles_incomplete_through_both_entries() {
    let world = World::new(&prob_world::link(CLAIMS));
    let routed = item(&world, 3, one_state());
    let analyzed = direct(&world, vec![routed.clone()], &Cancel::new());
    let records = served(&world, &[routed], &Cancel::new());
    assert_same_records(&analyzed.records, &records, &mut route_comparison_owner());
    assert_eq!(records.len(), 1);
    assert!(matches!(
        records[0].value(),
        TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::ExactProbMaxStates,
            value: 1,
            required: None,
        })
    ));
}

#[trace("TC-761", "FR-280-AC-6")]
#[test]
fn reversed_exact_items_keep_their_records_and_indices() {
    let world = World::new(&prob_world::link(CLAIMS));
    let first = item(&world, 9, ExactProbLimits::default());
    let second = item(&world, 2, one_state());
    let forward = served(&world, &[first.clone(), second.clone()], &Cancel::new());
    let reverse = served(&world, &[second, first], &Cancel::new());
    assert_eq!(forward.len(), 2);
    let mut comparison_owner = route_comparison_owner();
    for (actual, expected) in reverse.iter().zip(forward.iter().rev()) {
        assert_same_record(actual, expected, &mut comparison_owner);
    }
    assert_eq!(reverse[0].request_index(), RequestIndex::new(2));
    assert_eq!(reverse[1].request_index(), RequestIndex::new(9));
}

/// An exact member selected on EN-4 must not silently become measured or
/// invoke EN-5 under a different producing backend.
#[trace("TC-762", "FR-281-AC-11")]
#[test]
fn exact_member_on_a_sampling_backend_is_unsupported_and_affects_required_aggregation() {
    let world = World::new(&prob_world::link(CLAIMS));
    let mut wrong = item(&world, 4, ExactProbLimits::default());
    wrong.item.backend = Some(BackendId::new("en-4"));
    wrong.item.candidates = vec![Candidate::new(BackendId::new("en-4"))];
    wrong.disposition = RouteDisposition::Supported(Candidate::new(BackendId::new("en-4")));
    let required = direct(&world, vec![wrong.clone()], &Cancel::new());
    assert_eq!(required.records.len(), 1);
    assert!(matches!(
        required.records[0].value(),
        TerminalValue::Unsupported(_)
    ));
    // A supported route that the engine refuses retains the deciding
    // backend (FR-281). EN-5 must never appear on this EN-4 record.
    assert_eq!(required.records[0].backend(), Some(&BackendId::new("en-4")));
    assert_eq!(
        required.records[0].diagnostic(),
        Some(CatalogCode::new(
            "unsupported_projection",
            "unsupported-requested-capability",
        ))
    );
    assert_eq!(
        required.aggregate,
        Ok(Aggregate::Unavailable {
            request_index: RequestIndex::new(4)
        })
    );
    wrong.item.options.required = false;
    let optional = direct(&world, vec![wrong.clone()], &Cancel::new());
    assert_eq!(optional.aggregate, Ok(Aggregate::Attainable));
    let served_records = served(&world, &[wrong], &Cancel::new());
    assert_same_records(
        &optional.records,
        &served_records,
        &mut route_comparison_owner(),
    );
}

#[trace("TC-761")]
#[test]
fn mixed_clause_and_exact_members_keep_input_order() {
    let world = World::new(&prob_world::link(CLAIMS));
    let candidate = Candidate::new(BackendId::new("en-1"));
    let absent_clause = NegotiatedItem {
        item: ClaimItem {
            request_index: RequestIndex::new(8),
            claim: world
                .claim("Likely")
                .claim()
                .occurrence()
                .expect("authored claim")
                .clone(),
            kind: Capability::TemporalSatisfaction,
            extent: ExtentClassification::Bounded,
            backend: Some(BackendId::new("en-1")),
            candidates: vec![candidate.clone()],
            options: ItemOptions {
                required: false,
                ..ItemOptions::default()
            },
            form: Some(ItemForm::Temporal(TemporalItem::default())),
        },
        disposition: RouteDisposition::Supported(candidate),
        diagnostic: None,
    };
    let items = vec![
        item(&world, 5, ExactProbLimits::default()),
        absent_clause,
        item(&world, 1, one_state()),
    ];
    let analyzed = direct(&world, items.clone(), &Cancel::new());
    let records = provider::run(
        &world.package,
        &world.binding(),
        &world.extra.provision,
        &items,
        &Engines::fsl().expect("the engines register"),
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
        Default::default(),
    )
    .records;
    assert_same_records(&records, &analyzed.records, &mut route_comparison_owner());
    assert_eq!(
        records
            .iter()
            .map(TerminalRecord::request_index)
            .collect::<Vec<_>>(),
        [
            RequestIndex::new(5),
            RequestIndex::new(8),
            RequestIndex::new(1)
        ]
    );
    assert!(matches!(records[0].value(), TerminalValue::Proved { .. }));
    assert!(matches!(records[1].value(), TerminalValue::Declined { .. }));
    assert!(matches!(records[2].value(), TerminalValue::Incomplete(_)));
    assert_eq!(analyzed.aggregate, Ok(Aggregate::Attainable));
}

#[trace("TC-761", "FR-280-AC-6")]
#[test]
fn missing_snapshot_declines_each_exact_item_without_a_backend() {
    let world = World::new(&prob_world::link(CLAIMS));
    let mut binding = world.binding();
    binding.initial[0].identity.push_str("-missing");
    let records = provider::run(
        &world.package,
        &binding,
        &world.extra.provision,
        &[
            item(&world, 6, ExactProbLimits::default()),
            item(&world, 0, one_state()),
        ],
        &Engines::fsl().expect("the engines register"),
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
        Default::default(),
    )
    .records;
    assert_eq!(records.len(), 2);
    for (record, index) in records.iter().zip([6, 0]) {
        assert_eq!(record.request_index(), RequestIndex::new(index));
        assert_eq!(record.backend(), None);
        assert!(matches!(
            record.value(),
            TerminalValue::Declined {
                cause: ProofRefusalCause::IncompleteInput,
                ..
            }
        ));
        assert_eq!(
            record.diagnostic(),
            Some(CatalogCode::new(
                "unavailable_observation",
                "missing-required-artifact"
            ))
        );
    }
}

#[trace("TC-762")]
#[test]
fn cancellation_preserves_the_cause_for_exact_members() {
    let world = World::new(&prob_world::link(CLAIMS));
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let records = served(
        &world,
        &[item(&world, 0, ExactProbLimits::default())],
        &cancel,
    );
    assert_eq!(records.len(), 1);
    assert!(matches!(
        records[0].value(),
        TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested
        })
    ));
    assert_eq!(records[0].backend().map(BackendId::as_str), Some("en-5"));
}
