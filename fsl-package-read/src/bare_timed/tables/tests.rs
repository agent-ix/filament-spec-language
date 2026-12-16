// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use crate::input_preparation::InputPreparationStop;
use filament_contract_model::{
    CheckedNodePathSegment, CheckedSourceRef, CheckedTraversalBudgetError, NativeJoinBudget,
    NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::Cancel;
use ix_trace_rs::trace;

fn node(name: &str) -> CheckedNodeId {
    CheckedNodeId {
        package: "test/request".into(),
        path: vec![CheckedNodePathSegment::Name(name.into())],
        ordinal: 0,
    }
}

fn metadata(
    name: &str,
    owner: Option<CheckedNodeOwner>,
    role: CheckedOccurrenceRole,
    count: u64,
) -> TimedNodeMetadata {
    let node_id = node(name);
    TimedNodeMetadata {
        semantic_type: node_id.clone(),
        node_id,
        schema_version: "filament.checked-semantic-graph/v2".into(),
        dependencies: Vec::new(),
        occurrences: (0..count)
            .map(|ordinal| CheckedOccurrence {
                role: role.clone(),
                ordinal,
            })
            .collect(),
        recursion_group: None,
        declaration: None,
        owner,
    }
}

fn row(
    node: &TimedNodeMetadata,
    role: CheckedOccurrenceRole,
    ordinal: u64,
    region: CheckedSourceRegion,
) -> CheckedSourceMapEntry {
    CheckedSourceMapEntry {
        node_id: node.node_id.clone(),
        role,
        ordinal,
        regions: vec![region],
        temporal_intervals: None,
    }
}

fn shared_fixture() -> (
    [TimedNodeMetadata; 2],
    TimedNodeMetadata,
    Vec<CheckedSourceMapEntry>,
) {
    let expression = CheckedOccurrenceRole::Expression;
    let declaration = CheckedOccurrenceRole::Declaration;
    let source = metadata("time-source", None, expression.clone(), 2);
    let mut rows = Vec::new();
    let roots = [
        ("first-timed-root", "first.fsl"),
        ("second-timed-root", "second.fsl"),
    ]
    .map(|(name, identity)| {
        let origin = CheckedSourceRef {
            authority: "test/fsl".into(),
            identity: identity.into(),
        };
        let root = metadata(
            name,
            Some(CheckedNodeOwner::Source {
                authority: origin.authority.clone(),
                identity: origin.identity.clone(),
            }),
            declaration.clone(),
            1,
        );
        let region = CheckedSourceRegion {
            source: origin,
            start: 10,
            end: 20,
        };
        let ordinal = (rows.len() / 2) as u64;
        rows.push(row(&root, declaration.clone(), 0, region.clone()));
        rows.push(row(&source, expression.clone(), ordinal, region));
        root
    });
    (roots, source, rows)
}

fn locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "shared-time-source",
    }
}

#[trace("FR-230-AC-32")]
#[test]
fn shared_time_source_selects_a_distinct_expression_occurrence_for_each_owner() {
    let (roots, source, mut rows) = shared_fixture();
    rows.reverse();
    let cancel = Cancel::new();
    let mut ledger = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let mut preparation = InputPreparation::new(Some(&mut ledger), &cancel, locus());
    for (index, root) in roots.iter().enumerate() {
        let (region, ordinal) =
            shared_time_source_region(&rows, root, &source, &mut preparation).unwrap();
        assert_eq!(ordinal, index as u64);
        assert_eq!(region, &rows[2 * (1 - index)].regions[0]);
    }
}

#[trace("FR-230-AC-32")]
#[test]
fn shared_time_source_refuses_missing_wrong_owner_or_duplicate_matching_occurrences() {
    let (roots, source, rows) = shared_fixture();
    let root = &roots[0];
    let mut missing = rows.clone();
    missing.remove(1);
    let mut wrong_owner = rows.clone();
    wrong_owner[0].regions = rows[2].regions.clone();
    let mut duplicate = rows.clone();
    duplicate[3].regions = rows[1].regions.clone();
    let mut wrong_edge = rows.clone();
    wrong_edge[1].node_id = node("another-time-source");
    let mut wrong_ordinal = rows;
    wrong_ordinal[1].ordinal = 8;
    let cancel = Cancel::new();
    for rows in [missing, wrong_owner, duplicate, wrong_edge, wrong_ordinal] {
        let mut ledger = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let mut preparation = InputPreparation::new(Some(&mut ledger), &cancel, locus());
        assert!(matches!(
            shared_time_source_region(&rows, root, &source, &mut preparation),
            Err(BareTimedModelFailure::Unread(original)) if original == root.node_id
        ));
    }
}

#[trace("FR-940-AC-67")]
#[test]
fn shared_time_source_join_preserves_the_original_first_unpaid_unit() {
    let (roots, source, rows) = shared_fixture();
    let cancel = Cancel::new();
    let mut ledger = NativeJoinBudget::new(0, u64::MAX);
    let mut preparation = InputPreparation::new(Some(&mut ledger), &cancel, locus());
    let failure = shared_time_source_region(&rows, &roots[0], &source, &mut preparation);
    assert!(matches!(
        failure,
        Err(BareTimedModelFailure::Stopped(original)) if Some(original) == preparation.first_stop()
    ));
    assert_eq!(ledger.consumed().work, 0);
}

fn assert_original_work_stop(
    failure: BareTimedModelFailure,
    preparation: &mut InputPreparation<'_>,
    allowance: u64,
    expected_locus: NativeJoinLocus,
) {
    let BareTimedModelFailure::Stopped(original) = failure else {
        panic!("expected the original preparation stop, got {failure:?}");
    };
    let InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
        denied,
        bound,
        paid,
        locus: original_locus,
    }) = original
    else {
        panic!("expected native work exhaustion, got {original:?}");
    };
    assert_eq!(denied.kind, NativeJoinChargeKind::Work);
    assert_eq!(bound, allowance);
    assert_eq!(original_locus, expected_locus);
    assert!(u128::from(paid.work) + denied.amount > u128::from(allowance));
    assert_eq!(preparation.first_stop(), Some(original));
    assert_eq!(preparation.work(0), Err(original));
}

#[trace("FR-940-AC-67")]
#[test]
fn shared_time_source_pays_the_later_source_identity_comparison() {
    let (mut roots, source, mut rows) = shared_fixture();
    // Put the selected expression last so only its ordinal lookup follows the join.
    rows.swap(1, 3);
    let cancel = Cancel::new();
    let measure = |root: &TimedNodeMetadata, rows: &[CheckedSourceMapEntry]| {
        let mut ledger = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let mut preparation = InputPreparation::new(Some(&mut ledger), &cancel, locus());
        assert_eq!(
            shared_time_source_region(rows, root, &source, &mut preparation)
                .unwrap()
                .1,
            0
        );
        ledger.consumed().work
    };
    let short = measure(&roots[0], &rows);
    let Some(CheckedNodeOwner::Source { identity, .. }) = &mut roots[0].owner else {
        panic!("fixture declares an original source owner");
    };
    let suffix = "x".repeat(192);
    *identity = format!("{identity}{suffix}").into_boxed_str();
    for index in [0, 3] {
        rows[index].regions[0].source.identity = identity.clone();
    }
    let exact = measure(&roots[0], &rows);
    assert_eq!(exact - short, 2 * suffix.len() as u64);

    let mut ledger = NativeJoinBudget::new(exact, u64::MAX);
    let mut preparation = InputPreparation::new(Some(&mut ledger), &cancel, locus());
    let (region, ordinal) =
        shared_time_source_region(&rows, &roots[0], &source, &mut preparation).unwrap();
    assert_eq!(region, &rows[3].regions[0]);
    assert_eq!(ordinal, 0);
    assert_eq!(ledger.consumed().work, exact);

    // One unit follows the identity comparison to find declared ordinal 0.
    // Stop one unit short of the comparison as well as one short of the full join.
    for allowance in [exact - 2, exact - 1] {
        let mut ledger = NativeJoinBudget::new(allowance, u64::MAX);
        let mut preparation = InputPreparation::new(Some(&mut ledger), &cancel, locus());
        let failure =
            shared_time_source_region(&rows, &roots[0], &source, &mut preparation).unwrap_err();
        assert_original_work_stop(failure, &mut preparation, allowance, locus());
        assert_eq!(ledger.consumed().work, allowance);
        assert_eq!(ledger.first_unpaid().unwrap().amount, 1);
    }
}

#[trace("FR-940-AC-67")]
#[test]
fn shared_time_source_pays_occurrence_insertion_and_lookup_comparisons() {
    fn operation<'a>(
        entries: &mut ConsumedSourceOccurrences<'a>,
        node: &'a CheckedNodeId,
        insert: bool,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<bool, BareTimedModelFailure> {
        if insert {
            entries.insert(node, 1, preparation)
        } else {
            entries.contains(node, 0, preparation)
        }
    }

    let first = node(&"same-source".repeat(24));
    let other_occurrence = first.clone();
    let setup = || ConsumedSourceOccurrences(BTreeSet::from([(&first, 0)]));
    let cancel = Cancel::new();
    for insert in [true, false] {
        let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let mut preparation = InputPreparation::new(Some(&mut original), &cancel, locus());
        assert!(operation(&mut setup(), &other_occurrence, insert, &mut preparation).unwrap());
        let exact = original.consumed().work;
        assert!(exact > 1, "the structural comparison is charged");
        for allowance in [exact, exact - 1] {
            let mut entries = setup();
            let mut ledger = NativeJoinBudget::new(allowance, u64::MAX);
            let mut preparation = InputPreparation::new(Some(&mut ledger), &cancel, locus());
            if allowance == exact {
                assert!(
                    operation(&mut entries, &other_occurrence, insert, &mut preparation).unwrap()
                );
                assert_eq!(entries.0.len(), 1 + usize::from(insert));
            } else {
                let failure = operation(&mut entries, &other_occurrence, insert, &mut preparation)
                    .unwrap_err();
                let comparison_locus = if insert {
                    locus()
                } else {
                    NativeJoinLocus {
                        source: NativeJoinLocusSource::Package,
                        form: "model-input-graph",
                    }
                };
                assert_original_work_stop(failure, &mut preparation, allowance, comparison_locus);
                assert_eq!(entries.0.len(), 1, "unpaid ownership is not published");
            }
        }
    }
}
