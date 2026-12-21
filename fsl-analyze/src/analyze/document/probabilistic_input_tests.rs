// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use ix_trace_rs::trace;

pub(super) fn checked_package() -> CheckedPackage {
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    let documents = crate::shared_world::ModelDocuments::without_models();
    let graph = crate::shared_world::declarations(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function noop using v(): Boolean pure { true }",
        &crate::shared_world::UnitSource {
            authority: "test",
            identity: "raw-only-probabilistic",
            path: "raw-only-probabilistic.native",
        },
        "raw-only-probabilistic",
        &documents.packages,
        crate::shared_world::OperationClauses::Unparsed,
        Vec::new(),
    )
    .unwrap_or_else(|error| std::panic::panic_any(error))
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .unwrap_or_else(|error| std::panic::panic_any(error));
    CheckedPackage::link(graph)
}

#[test]
#[trace("FR-741-AC-8")]
fn source_selection_does_not_treat_raw_only_probabilistic_input_as_absent() {
    let package = checked_package();
    let selection = ItemSelection {
        probabilistic: Some(serde_json::json!({"evidence": "exact"})),
        ..ItemSelection::default()
    };
    let root = crate::test_context::TestRoot::new();
    let exec = root.exec();
    let claim = super::occurrence_key(
        crate::test_ids::node_key("raw-only-probabilistic"),
        "claim",
        0,
        &exec,
    )
    .unwrap_or_else(|error| std::panic::panic_any(error));
    let refused = match resolve_probabilistic_selection(
        RequestIndex::new(0),
        "P",
        &selection,
        &package,
        &claim,
        Capability::ProbabilisticSatisfaction,
    ) {
        Err(refused) => refused,
        Ok(_) => panic!("the source route must reject a raw-only member"),
    };
    let ResolvedItem::Settled { record, .. } = refused else {
        panic!("raw-only probabilistic input settles as an invalid item");
    };
    assert_eq!(record.value().category(), Category::Refusal);
    assert_eq!(
        record.diagnostic().map(|code| code.to_string()).as_deref(),
        Some("invalid_runtime_input/invalid-value")
    );
    assert_eq!(
        record
            .diagnostic_detail()
            .and_then(|detail| detail.get("member"))
            .and_then(Value::as_str),
        Some("probabilistic")
    );
}

/// A malformed edge value follows the same item-level resolution path as
/// a malformed probabilistic selection from the request.
#[test]
#[trace("FR-741-AC-9")]
fn invalid_typed_probabilistic_input_keeps_the_item_level_invalid_value() {
    let resolved = resolve_probabilistic_input(
        RequestIndex::new(3),
        "P95",
        &ProbabilisticSelectionInput {
            selection: Err(()),
            stated_limits: Vec::new(),
        },
        EvidenceKind::Statistical,
        false,
    );
    let Err(ResolvedItem::Settled {
        claim_name, record, ..
    }) = resolved
    else {
        panic!("a malformed item member settles instead of entering analysis");
    };
    assert_eq!(claim_name.as_deref(), Some("P95"));
    assert_eq!(record.value().category(), Category::Refusal);
    assert!(record.settled_by_disposition());
    assert_eq!(
        record.diagnostic().map(|code| code.to_string()).as_deref(),
        Some("invalid_runtime_input/invalid-value")
    );
    assert_eq!(
        record
            .diagnostic_detail()
            .and_then(|detail| detail.get("member"))
            .and_then(Value::as_str),
        Some("probabilistic")
    );
}

#[test]
#[trace("FR-741-AC-2")]
fn empty_typed_selection_keeps_claim_dependent_evidence_and_long_run_defaults() {
    let empty = ProbabilisticSelectionInput {
        selection: Ok(ProbabilisticSelection::default()),
        stated_limits: Vec::new(),
    };
    let exact = probabilistic_item(&empty, EvidenceKind::Exact, false)
        .expect("an omitted selection uses exact evidence for an exact-only claim");
    assert_eq!(exact.evidence, EvidenceKind::Exact);

    let long_run = probabilistic_item(&empty, EvidenceKind::Statistical, true)
        .expect("the claim supplies the evidence default for a long-run form");
    assert_eq!(long_run.evidence, EvidenceKind::Statistical);
    assert!(matches!(
        long_run.method,
        Some(fsl_replay::statistical::StatisticalMethod::Regenerative {
            min_cycles: DEFAULT_MIN_CYCLES
        })
    ));
}
