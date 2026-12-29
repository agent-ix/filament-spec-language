// SPDX-License-Identifier: AGPL-3.0-or-later
//! Inventory of existing, named controls and example campaign definitions.

use super::{not_measured, CorpusFamily, CorpusRow, Metric};
use crate::external_examples;
use serde::Serialize;

/// A census of source definitions. Gaps are outside the row denominator.
#[derive(Debug, Serialize)]
pub struct SourceCorpus {
    denominator: &'static str,
    row_count: usize,
    rows: Vec<SourceCorpusRow>,
    gaps: [CorpusGap; 6],
}

#[derive(Debug, Serialize)]
struct SourceCorpusRow {
    row: CorpusRow,
    fixture: Fixture,
    witnessed_outcome: Metric<String>,
}

#[derive(Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Fixture {
    Control {
        source: &'static str,
        test: &'static str,
    },
    Benchmark {
        source: &'static str,
        criterion_id: &'static str,
        probe_args: &'static [&'static str],
    },
    PublishedExample {
        selection_source: &'static str,
        repository: &'static str,
        manifest: String,
        case_id: &'static str,
    },
}

#[derive(Debug, Serialize)]
struct CorpusGap {
    id: &'static str,
    evidence: Metric<()>,
}

fn row(id: &str, family: CorpusFamily, obligation: &str, fixture: Fixture) -> SourceCorpusRow {
    SourceCorpusRow {
        row: CorpusRow {
            id: id.to_owned(),
            family,
            verdict_obligation: Metric::Observed {
                value: obligation.to_owned(),
            },
            baseline_wall_share_ppm: not_measured(
                "no paired wall observation was collected for this inventory row",
            ),
            selected_backend: not_measured(
                "no route selection was observed for this inventory row",
            ),
            executed_backend: not_measured(
                "no backend execution was observed for this inventory row",
            ),
        },
        fixture,
        witnessed_outcome: not_measured("no outcome was witnessed for this census"),
    }
}

fn control(
    id: &str,
    source: &'static str,
    test: &'static str,
    obligation: &str,
) -> SourceCorpusRow {
    row(
        id,
        CorpusFamily::Conformance,
        obligation,
        Fixture::Control { source, test },
    )
}

fn example(
    system: &'static str,
    case_id: &'static str,
    selection_source: &'static str,
) -> SourceCorpusRow {
    row(
        &format!("example/{system}/{case_id}"),
        CorpusFamily::Example,
        "the public FSL command resolves the original case request and returns the exact integer expect_exit from the same pinned example manifest",
        Fixture::PublishedExample {
            selection_source,
            repository: "filament-examples",
            manifest: format!("examples/{system}/example.toml"),
            case_id,
        },
    )
}

fn gap(id: &'static str, reason: &str) -> CorpusGap {
    CorpusGap {
        id,
        evidence: not_measured(reason),
    }
}

/// Enumerate source definitions, independently of the prepared-probe census.
/// Example cases require a pinned external checkout to resolve their requests.
pub fn source_and_controls_census() -> SourceCorpus {
    let mut rows = vec![
        control(
            "conformance/graph-retention/chain-30000-and-cycle",
            "fsl-analyze/tests/it/graph_core.rs",
            "a_deep_chain_and_cycle_are_retained_on_a_small_stack",
            "Retain the ordered states 0 through 30000 and every ordered next edge on a 256 KiB thread stack. Adding the closing edge preserves those states and appends exactly one back edge from 30000 to 0.",
        ),
        control(
            "conformance/timed-skew/qsl-3445-elapsed-quantile",
            "fsl-analyze/tests/it/false_claim_timed.rs",
            "seed_qsl_3445_the_elapsed_quantile_is_refuted_and_never_proved",
            "Settle Quantile as Refuted with no proving certificate. The separate hand derivation gives exact mass 0 at or below 1 ms against the 0.4 bound.",
        ),
        control(
            "conformance/plan-search/inline-contract-diamond",
            "fsl-analyze/tests/it/plan_search.rs",
            "imported_operation_contracts_preserve_diamond_witnesses_and_proof",
            "For the three checked diamond formulas, certify Optimal with objective 3 and an Accepted certificate. Retain left, right, right respectively before combine and settle. Replay objective 3 and read Holds with identical evidence on repeat.",
        ),
        row(
            "synthetic-probe/mc/frame_candidates/fields-3/range-3",
            CorpusFamily::Synthetic,
            "DeadlockFreedom returns Holds. The exact graph has 64 states and 4096 edges, covering all 64 target assignments from each state.",
            Fixture::Benchmark {
                source: "fsl-bench/benches/mc.rs",
                criterion_id: "mc/frame_candidates/3x3",
                probe_args: &["mc", "frame_candidates", "3", "3"],
            },
        ),
        control(
            "conformance/definitional-reference/unbounded-integer-field",
            "fsl-analyze/tests/it/false_claim_corpus.rs",
            "reference_refuses_unbounded_integer_fields",
            "the front end admits the unbounded integer field and the independent definitional reference refuses it with construct 'unbounded integer field' (FR-1051-AC-19)",
        ),
    ];
    rows.extend(
        external_examples::CASES
            .map(|case| example(case.system, case.id, "fsl-bench/src/external_examples.rs")),
    );
    rows.push(example(
        "rover",
        "safe-stop-in-time",
        "fsl-bench/benches/performance_cases.rs",
    ));

    SourceCorpus {
        denominator: "source-and-controls",
        row_count: rows.len(),
        rows,
        gaps: [
            gap("duplicate-heavy-frontier", "The finite inline diamond exercises merging. No scaled duplicate-heavy frontier fixture was located."),
            gap("draft-wayne-oracles", "no reproducible current-source oracle denominator was located for CounterGrid, WrappingCounter, TokenRing, Buffer, Peterson, FlagMutex, TestAndSet, NoLock, TwoPhaseCommit, or Dining"),
            gap("accepted-customer-source", "no accepted customer-source denominator with a pinned request, dependencies, and exact oracle was located"),
            gap("edit-debug-replay", "The lock example calls a whole Analyze request that includes replay. No separate edit, debug, and replay scenario definitions were located."),
            gap("guarded-action-encodings", "The timed skew control exercises data guards in one checked fixture. An inventory of guarded-action encoding variants remains open."),
            gap("paired-request-observations", "pin the example checkout and collect same-session wall and backend observations before computing coverage or speed"),
        ],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn source_inventory_counts_named_definitions_and_keeps_gaps_outside() {
        let census = source_and_controls_census();
        let row_ids: BTreeSet<_> = census.rows.iter().map(|entry| &entry.row.id).collect();
        assert_eq!(census.denominator, "source-and-controls");
        assert_eq!(census.row_count, 10);
        assert_eq!(census.row_count, census.rows.len());
        assert_eq!(row_ids.len(), census.row_count);
        assert!(census.rows.iter().all(|entry| {
            let row = &entry.row;
            matches!(&row.verdict_obligation, Metric::Observed { value } if !value.is_empty())
                && matches!(entry.witnessed_outcome, Metric::NotMeasured { .. })
                && matches!(row.baseline_wall_share_ppm, Metric::NotMeasured { .. })
                && matches!(row.selected_backend, Metric::NotMeasured { .. })
                && matches!(row.executed_backend, Metric::NotMeasured { .. })
        }));
        assert!(census.gaps.iter().all(|gap| {
            !row_ids.iter().any(|id| id.as_str() == gap.id)
                && matches!(gap.evidence, Metric::NotMeasured { .. })
        }));
    }
}
