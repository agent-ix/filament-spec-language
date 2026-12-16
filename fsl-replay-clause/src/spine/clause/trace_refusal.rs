// SPDX-License-Identifier: AGPL-3.0-or-later
//! Temporal trace refusals shared with native finite execution.

pub use fsl_replay_engine::trace_refusal::{profile_reads, TraceRefusal};
pub(super) use fsl_replay_engine::trace_refusal::{ClauseSite, PackageClauseSite, TraceSite};

#[cfg(test)]
use fsl_replay_spine::spine::ClauseRunStage;

#[cfg(test)]
mod timed_tests {
    use super::{ClauseRunStage, TraceRefusal};
    use crate::spine::clause::{pending_report, ClauseDisposition};
    use fsl_replay_spine::spine::{
        read_native_run_result, write_clause_run_result, NativeRunResult,
    };
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-643-AC-10", "FR-645-AC-5")]
    fn timed_order_reasons_round_trip_through_the_strict_result_reader() {
        for (reason, message) in [
            (
                "timed-stamps-decrease",
                "stamp 1 at position 2 is below the stamp 2 before it",
            ),
            (
                "timed-through-before-last-stamp",
                "through 1 is below the last stamp 2",
            ),
        ] {
            let mut report = pending_report();
            report.disposition = ClauseDisposition::TraceRefused(Box::new(TraceRefusal {
                stage: ClauseRunStage::Admit,
                reason,
                profile: "filament.temporal.timed/v1",
                expected: Vec::new(),
                supplied: None,
                position: (reason == "timed-stamps-decrease").then_some(2),
                message: message.to_owned(),
                locus: None,
            }));
            report.basis = fsl_replay_base::proof_result::SettlementBasis::Unavailable;
            let bytes = write_clause_run_result(&report).unwrap();
            let mut document: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(
                document["disposition"]["refusal"]["fields"]["reason"],
                reason
            );
            assert!(document["disposition"]["refusal"]["fields"]
                .get("request_pointer")
                .is_none());
            let NativeRunResult::Clause(decoded) = read_native_run_result(&bytes).unwrap() else {
                panic!("the timed refusal is a clause result");
            };
            assert_eq!(decoded.category(), "refusal");
            assert_eq!(decoded.stage(), "admit");
            assert_eq!(decoded.basis(), "unavailable");
            document["disposition"]["stage"] = serde_json::json!("evaluate");
            assert!(read_native_run_result(&serde_json::to_vec(&document).unwrap()).is_err());
        }
    }
}
