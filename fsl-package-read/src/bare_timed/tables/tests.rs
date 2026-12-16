// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_contract_model::{
    CheckedNodePathSegment, CheckedSourceRef, NativeJoinBudget, NativeJoinLocus,
    NativeJoinLocusSource,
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
