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
    gaps: [CorpusGap; 4],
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
        cargo_package: &'static str,
        cargo_target: &'static str,
        exact_test: String,
        environment: &'static [&'static str],
    },
    Benchmark {
        source: &'static str,
        criterion_id: Option<&'static str>,
        probe_args: &'static [&'static str],
    },
    PublishedExample {
        selection_source: &'static str,
        repository: &'static str,
        manifest: String,
        case_id: &'static str,
        probe_args: [String; 4],
    },
    WayneFamily {
        catalogue: &'static str,
        family: &'static str,
        fixture_variants: &'static str,
        current_counts_source: &'static str,
        current_cargo_target: &'static str,
        current_exact_test: String,
        draft_revision: &'static str,
        draft_source: &'static str,
        draft_cargo_target: &'static str,
        draft_exact_test: String,
        draft_workers: [usize; 3],
        draft_obligation: &'static str,
        draft_witnessed_outcome: Metric<String>,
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
    cargo_target: &'static str,
    test: &'static str,
    obligation: &str,
) -> SourceCorpusRow {
    let module = source
        .rsplit('/')
        .next()
        .unwrap_or(source)
        .trim_end_matches(".rs");
    row(
        id,
        CorpusFamily::Conformance,
        obligation,
        Fixture::Control {
            source,
            cargo_package: "fsl-analyze",
            cargo_target,
            exact_test: format!("{module}::{test}"),
            environment: &[],
        },
    )
}

fn example(case: external_examples::Case) -> SourceCorpusRow {
    let external_examples::Case {
        system,
        id: case_id,
        ..
    } = case;
    row(
        &format!("example/{system}/{case_id}"),
        CorpusFamily::Example,
        "The public FSL command executes the case resolved by the campaign and returns the exact integer expect_exit from the same pinned example manifest.",
        Fixture::PublishedExample {
            selection_source: "fsl-bench/src/external_examples.rs",
            repository: "filament-examples",
            manifest: format!("examples/{system}/example.toml"),
            case_id,
            probe_args: ["example-observation", system, case_id, "<examples-root>"].map(str::to_owned),
        },
    )
}

fn wayne_family(
    slug: &str,
    family: &'static str,
    variants: &'static str,
    counts_test: &str,
    draft_test: &str,
    obligation: &str,
) -> SourceCorpusRow {
    row(
        &format!("wayne/{slug}"),
        CorpusFamily::HandWrittenGraphOracle,
        obligation,
        Fixture::WayneFamily {
            catalogue: "fsl-analyze/tests/support/state_space_catalogue.rs",
            family,
            fixture_variants: variants,
            current_counts_source: "fsl-analyze/tests/it/state_space_oracle.rs",
            current_cargo_target: "it_oracle",
            current_exact_test: format!("state_space_oracle::{counts_test}"),
            draft_revision: "65366fa5fec9b91a0ab3fa0128dc22c634cc538c",
            draft_source: "fsl-analyze/tests/it/native_model_oracle.rs",
            draft_cargo_target: "it_native_model_oracle",
            draft_exact_test: format!("native_model_oracle::{draft_test}"),
            draft_workers: [1, 2, 4],
            draft_obligation: "For each catalogue variant and worker width, native and reference EN-1 results agree, including ordered counterexamples. Native invokes its expected route once and reference invokes it zero times.",
            draft_witnessed_outcome: not_measured("frozen draft fixture located. Exact native/reference parity has not been verified by this census"),
        },
    )
}

fn wayne_families() -> [SourceCorpusRow; 10] {
    let mutex_or_commit = "mutex_and_two_phase_commit_counts_match_the_enumerator";
    let counts = "The engine's exact reachable state and edge counts equal the independent enumerator for every listed variant.";
    [
        wayne_family("counter-grid", "CounterGrid", "fields,max: 1,5 / 2,3 / 3,2 / 4,2 / 3,3", "counter_grid_counts_match_closed_forms", "native_counter_grid_matches_reference_at_worker_counts", "Both counts match the closed form. The converging 4,2 case retains 81 states and 216 directed edges."),
        wayne_family("wrapping-counter", "WrappingCounter", "fields,modulus: 1,4 / 2,3 / 3,3", "wrapping_counter_and_token_ring_counts_match_closed_forms", "native_wrapping_counter_matches_reference_at_worker_counts", "Both counts match the closed form of modulus^fields states and fields outgoing edges per state."),
        wayne_family("token-ring", "TokenRing", "ring sizes 2 through 5", "wrapping_counter_and_token_ring_counts_match_closed_forms", "native_token_ring_matches_reference_at_worker_counts", "Both counts equal ring size for states and directed edges."),
        wayne_family("buffer", "Buffer", "capacities 1 through 3", "bounded_buffer_counts_match_closed_forms", "native_buffer_matches_reference_at_worker_counts", "Both counts match capacity+1 states and 2*capacity directed edges."),
        wayne_family("peterson", "Peterson", "Peterson mutex", mutex_or_commit, "native_peterson_mutex_matches_reference_at_worker_counts", counts),
        wayne_family("flag-mutex", "FlagMutex", "flag-only mutex", mutex_or_commit, "native_flag_mutex_matches_reference_at_worker_counts", counts),
        wayne_family("test-and-set", "TestAndSet", "process counts 2 and 3", mutex_or_commit, "native_test_and_set_mutex_matches_reference_at_worker_counts", counts),
        wayne_family("no-lock", "NoLock", "no-lock mutex", mutex_or_commit, "native_no_lock_matches_reference_at_worker_counts", counts),
        wayne_family("two-phase-commit", "TwoPhaseCommit", "manager counts 2 through 4", mutex_or_commit, "native_two_phase_commit_matches_reference_at_worker_counts", counts),
        wayne_family("dining", "Dining", "philosopher counts 2 through 5, each ordered and unordered", "dining_philosophers_counts_match_the_enumerator", "native_dining_matches_reference_at_worker_counts", counts),
    ]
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
            "it_state_graph",
            "a_deep_chain_and_cycle_are_retained_on_a_small_stack",
            "Retain the ordered states 0 through 30000 and every ordered next edge on a 256 KiB thread stack. Adding the closing edge preserves those states and appends exactly one back edge from 30000 to 0.",
        ),
        control(
            "conformance/timed-skew/qsl-3445-elapsed-quantile",
            "fsl-analyze/tests/it/false_claim_timed.rs",
            "it_oracle",
            "seed_qsl_3445_the_elapsed_quantile_is_refuted_and_never_proved",
            "Settle Quantile as Refuted with no proving certificate. The separate hand derivation gives exact mass 0 at or below 1 ms against the 0.4 bound.",
        ),
        control(
            "conformance/plan-search/inline-contract-diamond",
            "fsl-analyze/tests/it/plan_search.rs",
            "it",
            "imported_operation_contracts_preserve_diamond_witnesses_and_proof",
            "For the three checked diamond formulas, certify Optimal with objective 3 and an Accepted certificate. Retain left, right, right respectively before combine and settle. Replay objective 3 and read Holds with identical evidence on repeat.",
        ),
        row(
            "synthetic-probe/mc/frame_candidates/fields-3/range-3",
            CorpusFamily::Synthetic,
            "DeadlockFreedom returns Holds. The exact graph has 64 states and 4096 edges, covering all 64 target assignments from each state.",
            Fixture::Benchmark {
                source: "fsl-bench/benches/mc.rs",
                criterion_id: Some("mc/frame_candidates/3x3"),
                probe_args: &["mc", "frame_candidates", "3", "3"],
            },
        ),
        control(
            "conformance/definitional-reference/unbounded-integer-field",
            "fsl-analyze/tests/it/false_claim_corpus.rs",
            "it_oracle",
            "reference_refuses_unbounded_integer_fields",
            "the front end admits the unbounded integer field and the independent definitional reference refuses it with construct 'unbounded integer field' (FR-1051-AC-19)",
        ),
        control(
            "conformance/definitional-reference/timed-data-guard",
            "fsl-analyze/tests/it/false_claim_corpus.rs",
            "it_oracle",
            "qsl_3445_reference_refuses_the_skew_model_with_the_data_guard_construct",
            "The independent reference refuses the first guard of the checked Skew model at time 1/2 ms with construct 'timed guard with data or quantified clock access' (FR-1051-AC-17).",
        ),
        row(
            "conformance/frontier/lt16-ra",
            CorpusFamily::Conformance,
            "Reach exactly 7607 states and 19574 edges with the requested two workers. Forbid the terminal register tuple [2, 3, 3, 0] with X equal to 1.",
            Fixture::Control {
                source: "fsl-analyze/tests/it/rc11_oracle.rs",
                cargo_package: "fsl-analyze",
                cargo_target: "it_refinement",
                exact_test: "rc11_oracle::lt16_collected_sc_predecessors_still_constrain_the_sc_load".to_owned(),
                environment: &["FSL_TEST_EXPLORER_WORKERS=2"],
            },
        ),
        control(
            "conformance/recorded-trace/source-package-finite-replay",
            "fsl-analyze/tests/it/analyze_package_replay_conformance.rs",
            "it_package",
            "a_finite_replay_of_a_recorded_trace_settles_as_the_source_route",
            "The checked-package and source routes both settle Flow as proved for the recorded Placed, Got and Ship trace. Result items, aggregate, last stage, category, registry and exit match. The record identifies test/replayed with exactly three steps and carries no recording obligations.",
        ),
        row(
            "conformance/replay-input/ordered-values-100000",
            CorpusFamily::Conformance,
            "The command admits the exact replay input byte bound and refuses the bound one byte below it. The replay of the generated 100000-value sequence settles the input as reproduced-without-witness, with category violation and Boolean value false.",
            Fixture::Control {
                source: "fsl-command/tests/it/replay_size_matrix.rs",
                cargo_package: "fsl-command",
                cargo_target: "replay_size_matrix",
                exact_test: "replay_size_matrix::command_replays_one_hundred_thousand_ordered_values".to_owned(),
                environment: &[],
            },
        ),
        row(
            "long-running-probe/en4/service-p95/epsilon-16/seed-7/workers-1",
            CorpusFamily::LongRunning,
            "The fixed-seed Okamoto Service/P95 request completes with the configured basis of 899448 draws. The existing probe exposes the draw count. Exact verdict and evidence parity require an outcome capture.",
            Fixture::Benchmark {
                source: "fsl-bench/src/mc.rs",
                criterion_id: None,
                probe_args: &["mc", "sample", "16", "1"],
            },
        ),
    ];
    rows.extend(
        external_examples::CASES
            .into_iter()
            .chain([external_examples::ROVER_TUTORIAL])
            .map(example),
    );
    rows.push(row(
        "workflow/lock/weak-to-strong-edit-and-replay",
        CorpusFamily::CustomerSource,
        "Run the original weak-fair lock claim through Analyze and retain its independently replayed counterexample. Retain the source edit and original diagnostic, then run the original request against the edited strong-fair rule and verify its expected verdict.",
        Fixture::Benchmark {
            source: "fsl-bench/src/example_edit_replay.rs",
            criterion_id: None,
            probe_args: &["example-edit-replay", "<examples-root>", "<full-examples-revision>"],
        },
    ));
    rows.extend(wayne_families());

    SourceCorpus {
        denominator: "source-and-controls",
        row_count: rows.len(),
        rows,
        gaps: [
            gap("duplicate-heavy-frontier", "The finite inline diamond exercises merging. No scaled duplicate-heavy frontier fixture was located."),
            gap("guarded-action-encodings", "The timed skew control exercises data guards in one checked fixture. An inventory of guarded-action encoding variants remains open."),
            gap("long-running-complete-requests", "The bounded corpus includes the complete Rover refinement request and a separate prepared Service probe. Their distinct scopes carry no claim about a wider population."),
            gap("comparative-route-observations", "Retain unavailable intended-route and parity evidence as censored negatives. Calibration and conformance results alone do not qualify a baseline/candidate pair."),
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
        assert_eq!(census.row_count, 26);
        assert_eq!(
            census
                .rows
                .iter()
                .filter(|entry| matches!(entry.fixture, Fixture::WayneFamily { .. }))
                .count(),
            10
        );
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
