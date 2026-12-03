// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-645: a malformed or mismatched trace refused with a reason, a message
//! and the clause's locus. The catalog code and cause are those of every
//! trace input refusal, `invalid_runtime_input`/`invalid-value`; the reason
//! tells the cases apart, and code that decides from a refusal reads it, never
//! the message.

use fsl_foundation::source::provenance::SourceRegion;
use fsl_semantics::check::{CheckedTemporalClause, TemporalClauseNode, TemporalProfile};

use super::ClauseRunStage;

/// FR-645's reason tokens, the ones a trace refusal record carries in its
/// `reason` field.
pub const REASONS: [&str; 7] = [
    "trace-kind-mismatch",
    "empty-finite-trace",
    "empty-lasso-loop",
    "ledger-without-progress",
    "unsupported-window-aggregate",
    "timed-stamps-decrease",
    "timed-through-before-last-stamp",
];

/// A refusal of the shape or the fit of a supplied trace (FR-645).
#[derive(Clone, Debug)]
pub struct TraceRefusal {
    /// The stage it is reported at: `admit` for a kind mismatch, `evaluate`
    /// for an empty trace.
    pub stage: ClauseRunStage,
    /// FR-645's reason token.
    pub reason: &'static str,
    /// The clause's profile identity.
    pub profile: &'static str,
    /// For `trace-kind-mismatch`: the trace kinds the profile reads, in
    /// FR-641's table order.
    pub expected: Vec<&'static str>,
    /// For `trace-kind-mismatch`: the kind supplied.
    pub supplied: Option<&'static str>,
    /// The position at fault, where one position is.
    pub position: Option<u64>,
    /// The message a person can act on.
    pub message: String,
    /// The source region of the clause's declaration.
    pub locus: Option<SourceRegion>,
}

impl TraceRefusal {
    /// The refusal as the text fields of a catalog record: `reason`,
    /// `profile`, `message`, and `expected` (comma-joined), `supplied` and
    /// `position` where the refusal has them.
    pub fn record_fields(&self) -> std::collections::BTreeMap<&'static str, String> {
        let mut fields = std::collections::BTreeMap::from([
            ("reason", self.reason.to_owned()),
            ("profile", self.profile.to_owned()),
            ("message", self.message.clone()),
        ]);
        if !self.expected.is_empty() {
            fields.insert("expected", self.expected.join(","));
        }
        if let Some(supplied) = self.supplied {
            fields.insert("supplied", supplied.to_owned());
        }
        if let Some(position) = self.position {
            fields.insert("position", position.to_string());
        }
        fields
    }
}

#[cfg(test)]
mod timed_tests {
    use super::{ClauseRunStage, TraceRefusal};
    use crate::spine::{
        pending_report, read_native_run_result, write_clause_run_result, ClauseDisposition,
        NativeRunResult,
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
            report.basis = crate::SettlementBasis::Unavailable;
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
            document["disposition"]["refusal"]["fields"]["reason"] =
                serde_json::json!("timed-unknown");
            assert!(read_native_run_result(&serde_json::to_vec(&document).unwrap()).is_err());
        }
    }
}

/// The trace kinds a clause under `profile` reads, in FR-641's table order
/// (FR-645 Outputs).
pub fn profile_reads(profile: TemporalProfile) -> &'static [&'static str] {
    match profile {
        TemporalProfile::EventPositionFalseExtension
        | TemporalProfile::FixedSampleFalseExtension => &["finite", "progressed"],
        TemporalProfile::InfiniteTrace => &["finite", "lasso", "model"],
        TemporalProfile::TimestampedEventFiniteWindow => &["timestamped"],
        TemporalProfile::Timed => &["timed"],
    }
}

/// The kinds spelled for a message: `a`, `a or b`, `a, b or c`.
fn spelled(kinds: &[&str]) -> String {
    match kinds {
        [] => String::new(),
        [only] => (*only).to_owned(),
        [init @ .., last] => format!("{} or {last}", init.join(", ")),
    }
}

/// Where a trace refusal locates its clause: the clause itself and, on the
/// source route, the region of its declaration. A checked package carries no
/// source, so its site holds no region.
pub trait TraceSite {
    /// The temporal clause the refusal concerns.
    fn clause(&self) -> &CheckedTemporalClause;

    /// The source region of the clause's declaration, when one is held.
    fn locus(&self) -> Option<SourceRegion>;

    /// A refusal at `stage` with `reason` and `message`.
    fn refusal(
        &self,
        stage: ClauseRunStage,
        reason: &'static str,
        message: String,
    ) -> TraceRefusal {
        TraceRefusal {
            stage,
            reason,
            profile: self.clause().profile().identity(),
            expected: Vec::new(),
            supplied: None,
            position: None,
            message,
            locus: self.locus(),
        }
    }

    /// `trace-kind-mismatch`: the clause's profile does not read `supplied`.
    fn kind_mismatch(&self, supplied: &'static str) -> TraceRefusal {
        let profile = self.clause().profile();
        let expected = profile_reads(profile);
        let message = format!(
            "clause \"{}\" uses profile {}, which reads a {} trace; the request supplies a {} trace",
            self.clause().name(),
            profile.identity(),
            spelled(expected),
            supplied,
        );
        TraceRefusal {
            expected: expected.to_vec(),
            supplied: Some(supplied),
            ..self.refusal(ClauseRunStage::Admit, "trace-kind-mismatch", message)
        }
    }

    /// `empty-finite-trace`: a trace of `kind` holds no position.
    fn empty_trace(&self, kind: &'static str) -> TraceRefusal {
        self.refusal(
            ClauseRunStage::Evaluate,
            "empty-finite-trace",
            format!("a {kind} trace needs at least one position"),
        )
    }

    /// `empty-lasso-loop`: a lasso whose loop holds no position.
    fn empty_loop(&self) -> TraceRefusal {
        self.refusal(
            ClauseRunStage::Evaluate,
            "empty-lasso-loop",
            "a lasso needs at least one loop position".to_owned(),
        )
    }

    /// `unsupported-window-aggregate`: a window aggregate (FR-194) over a
    /// `kind` sample trace, which only the closed finite event-position route
    /// reads (QSL-2138).
    fn window_aggregate(&self, kind: &'static str) -> TraceRefusal {
        self.refusal(
            ClauseRunStage::Admit,
            "unsupported-window-aggregate",
            format!(
                "clause \"{}\" reads a window aggregate, which is not yet supported over a {kind} sample trace (QSL-2138)",
                self.clause().name(),
            ),
        )
    }

    /// `ledger-without-progress`: a ledger beside a trace that asserts no
    /// progress.
    fn ledger_without_progress(&self) -> TraceRefusal {
        self.refusal(
            ClauseRunStage::Admit,
            "ledger-without-progress",
            "a progress ledger applies only to progressed or timestamped traces".to_owned(),
        )
    }
}

/// The package and sources a refusal locates its clause in.
#[derive(Clone, Copy)]
pub struct ClauseSite<'a> {
    /// The compiled package.
    pub package: &'a fsl_package::CheckedPackage,
    /// The temporal clause.
    pub node: &'a TemporalClauseNode,
}

impl TraceSite for ClauseSite<'_> {
    fn clause(&self) -> &CheckedTemporalClause {
        self.node.clause()
    }

    fn locus(&self) -> Option<SourceRegion> {
        let graph = self.package.graph();
        graph
            .occurrence(self.node.identity(), self.node.claim())
            .and_then(|location| graph.region(location))
    }
}

/// A temporal clause a checked package carries, read from its nodes: the
/// package holds no source, so its refusals name the clause and no region.
#[derive(Clone, Copy)]
pub struct PackageClauseSite<'a> {
    /// The package form of the clause.
    pub clause: &'a CheckedTemporalClause,
}

impl TraceSite for PackageClauseSite<'_> {
    fn clause(&self) -> &CheckedTemporalClause {
        self.clause
    }

    fn locus(&self) -> Option<SourceRegion> {
        None
    }
}
