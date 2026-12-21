// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_contract_model::{
    CheckedNodePathSegment, CheckedSourceRef, NativeJoinLocus,
    NativeJoinLocusSource,
};
use filament_exact::{CancelCause, Stop};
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
    let (bounds, storage) = fsl_package_base::V2ReadLimits::fixture()
        .execution_resources(&filament_exact::Cancel::new());
    let mut preparation = InputPreparation::new(&bounds, &storage, locus());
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
    for rows in [missing, wrong_owner, duplicate, wrong_edge, wrong_ordinal] {
        let (bounds, storage) = fsl_package_base::V2ReadLimits::fixture()
            .execution_resources(&filament_exact::Cancel::new());
        let mut preparation = InputPreparation::new(&bounds, &storage, locus());
        assert!(matches!(
            shared_time_source_region(&rows, root, &source, &mut preparation),
            Err(BareTimedModelFailure::Unread(original)) if original == root.node_id
        ));
    }
}

#[trace("FR-940-AC-67")]
#[test]
fn shared_time_source_join_stops_on_the_original_cancellation() {
    let (roots, source, rows) = shared_fixture();
    let (bounds, storage) = fsl_package_base::V2ReadLimits::fixture()
        .execution_resources(&filament_exact::Cancel::new());
    bounds.cancel().cancel(CancelCause::Deadline);
    let mut preparation = InputPreparation::new(&bounds, &storage, locus());
    let failure = shared_time_source_region(&rows, &roots[0], &source, &mut preparation);
    let cancelled = Stop::Cancelled {
        cause: CancelCause::Deadline,
    };
    assert!(matches!(
        failure,
        Err(BareTimedModelFailure::Stopped(original)) if original == cancelled
    ));
    assert_eq!(preparation.first_stop(), Some(cancelled));
}

#[trace("FR-940-AC-67")]
#[test]
fn shared_time_source_occurrence_operations_stop_on_the_original_cancellation() {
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
    for insert in [true, false] {
        let mut entries = ConsumedSourceOccurrences(BTreeSet::from([(&first, 0)]));
        let (bounds, storage) = fsl_package_base::V2ReadLimits::fixture()
            .execution_resources(&filament_exact::Cancel::new());
        let mut preparation = InputPreparation::new(&bounds, &storage, locus());
        assert!(operation(&mut entries, &other_occurrence, insert, &mut preparation).unwrap());
        assert_eq!(entries.0.len(), 1 + usize::from(insert));

        let mut entries = ConsumedSourceOccurrences(BTreeSet::from([(&first, 0)]));
        bounds.cancel().cancel(CancelCause::Deadline);
        let failure =
            operation(&mut entries, &other_occurrence, insert, &mut preparation).unwrap_err();
        assert!(matches!(
            failure,
            BareTimedModelFailure::Stopped(Stop::Cancelled {
                cause: CancelCause::Deadline
            })
        ));
        assert_eq!(entries.0.len(), 1, "a stopped operation publishes nothing");
    }
}
