// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 "Agreement evidence from external tools", the timed cases: for each
//! TChecker row of "Named cases", the hand answer with its derivation, the
//! verdict of analysis and the export to a TChecker system. The leg that runs
//! `tck-reach` is the separate cross-check target.
//!
//! Every model is the object `c` of the timed `Call` fixture over one dense
//! clock `x` in milliseconds. A data valuation is a location of the export, so
//! the location and edge counts are those of the data steps and do not depend
//! on the clock constraints.

use std::collections::BTreeSet;

use filament_exact::{Integer, Value};
use fsl_definitional_reference::{
    export_tchecker, ReferenceFiniteState, ReferenceObject, ReferenceOperation, ReferenceRefusal,
    ReferenceTcheckerExport, ReferenceTimedClaim,
};
use ix_trace_rs::trace;
use serde_json::json;

use crate::analyze_cli_support::{analyze, label, request_over, Workspace};
use crate::analyze_family_support::{rpc_body_with, rpc_snapshot};
use crate::timed_world::{self, World, DENSE};
use crate::zone_search::{rpc_document, TIMED};

/// Which claim form a case asks.
#[derive(Clone, Copy)]
enum Form {
    /// `always holds(P)`: false exactly when a state where `P` fails is
    /// reachable.
    Safety,
    /// `possible P`: true exactly when a state where `P` holds is reachable.
    Possible,
}

/// One named timed case.
struct Case {
    /// The golden file stem.
    name: &'static str,
    /// The FR-1051 route of the "Named cases" table.
    route: &'static str,
    form: Form,
    /// The claim's name in the unit.
    claim: &'static str,
    /// Whether the claim's target state is reachable, derived by hand.
    reachable: bool,
    /// Locations and edges of the export, counted by hand.
    counts: (usize, usize),
    document: Vec<u8>,
    body: String,
}

/// The `Rpc` operations the export reads.
const RPC_OPERATIONS: [&str; 4] = ["send", "reply", "timeout", "reset"];

fn safety(claim: &str, forbidden: &str) -> String {
    format!(
        "temporal {claim} using tt over (c: M::Call) clock \"model-time\" on origin \
         {{ always holds(c.phase != {forbidden}) }}\n"
    )
}

/// R-22. `Rpc` of ADR-026 section 11 with `reply` guarded by `x {reply} ms`
/// and `timeout` by `x {timeout} t ms`, the server invariant `x <= 3 ms`
/// while a call is in flight, and the claim that phase `forbidden` is never
/// reached.
///
/// Data valuations `(phase, inflight, late)` reached by the data steps:
/// `(0,F,F)`, `(1,T,F)` after `send`, `(2,F,F)` after `reply`, `(3,T,F)` after
/// `timeout`, `(3,F,T)` after a late `reply` and `(0,F,T)` after `reset`. That
/// is 6 locations; the edges are `send` twice (from `(0,F,F)` and `(0,F,T)`),
/// `reply` from `(1,T,F)` and `(3,T,F)`, `timeout` once and `reset` twice (from
/// `(2,F,F)` and `(3,F,T)`): 7.
fn rpc(
    name: &'static str,
    t: u32,
    reply: &str,
    timeout: &str,
    forbidden: &str,
    reachable: bool,
) -> Case {
    Case {
        name,
        route: "R-22",
        form: Form::Safety,
        claim: "Safe",
        reachable,
        counts: (6, 7),
        document: rpc_document(),
        body: rpc_body_with(t, reply, timeout, &safety("Safe", forbidden)),
    }
}

/// R-22, a strict bound against its non-strict sibling.
///
/// `reply` needs `x > 3 ms` and the in-flight invariant says `x <= 3 ms`, so no
/// instant meets both and phase 2 is unreachable. With `x >= 3 ms` the instant
/// `x = 3 ms` meets both, and phase 2 is reachable.
fn strict_bound() -> [Case; 2] {
    [
        rpc("r22-strict-unreachable", 4, "> 3", ">=", "2", false),
        rpc("r22-nonstrict-reachable", 4, ">= 3", ">=", "2", true),
    ]
}

/// R-22, an invariant that blocks a guard against its looser sibling.
///
/// `timeout` needs `x >= t ms` while a call is in flight, and the in-flight
/// invariant says `x <= 3 ms`. With `t = 4` no instant meets both, so phase 3
/// is unreachable; with `t = 3` the instant `x = 3 ms` does.
fn blocking_invariant() -> [Case; 2] {
    [
        rpc("r22-invariant-blocks-timeout", 4, ">= 1", ">=", "3", false),
        rpc(
            "r22-looser-invariant-reaches-timeout",
            3,
            ">= 1",
            ">=",
            "3",
            true,
        ),
    ]
}

/// R-26. One clock `x`, the invariant `x <= 3 ms`. `first` needs `x >= 2 ms`
/// and sets `retried`; `second` needs `retried` and `x <= 1 ms` and sets
/// `late`. Both guards read data and a clock. `possible late`.
///
/// With `first` resetting `x`, `first` fires at `x = 2 ms`, `x` is then 0, and
/// `second` fires at once: reachable. Without the reset `x >= 2 ms` stays true
/// after `first`, so `x <= 1 ms` never holds again: unreachable.
///
/// Valuations `(retried, late)`: `(F,F)`, `(T,F)` after `first`, `(T,T)` after
/// `second`. That is 3 locations and the edges `first`, `second` from `(T,F)`
/// and `second` from `(T,T)`: 3.
fn reset(name: &'static str, resets: bool, reachable: bool) -> Case {
    let reset = if resets { " and self.x = 0 ms" } else { "" };
    let modifies: &[&str] = if resets {
        &["retried", "x"]
    } else {
        &["retried"]
    };
    Case {
        name,
        route: "R-26",
        form: Form::Possible,
        claim: "LateReachable",
        reachable,
        counts: (3, 3),
        document: timed_world::document(&["x"], &[("first", modifies), ("second", &["late"])]),
        body: format!(
            "{DENSE}\
             pre Ready using v on M::Call::first {{ not self.retried and self.x >= 2 ms }}\n\
             post Done using v on M::Call::first {{ self.retried{reset} }}\n\
             pre Again using v on M::Call::second {{ self.retried and self.x <= 1 ms }}\n\
             post Late using v on M::Call::second {{ self.late }}\n\
             time invariant Cap when {{ true }} {{ self.x <= 3 ms }}\n\
             possible LateReachable using v over (c: M::Call) {{ c.late }}\n"
        ),
    }
}

fn cases() -> Vec<Case> {
    let mut cases = Vec::new();
    cases.extend(strict_bound());
    cases.extend(blocking_invariant());
    cases.push(reset("r26-reset-reachable", true, true));
    cases.push(reset("r26-no-reset-unreachable", false, false));
    cases
}

impl Case {
    fn world(&self) -> World {
        timed_world::world(&self.document, TIMED, &self.body)
    }

    fn operations(&self) -> Vec<&'static str> {
        match self.route {
            "R-22" => RPC_OPERATIONS.to_vec(),
            _ => vec!["first", "second"],
        }
    }

    /// The verdict analysis must settle the claim to.
    fn verdict(&self) -> &'static str {
        match (self.form, self.reachable) {
            (Form::Safety, true) | (Form::Possible, false) => "refuted",
            (Form::Safety, false) | (Form::Possible, true) => "proved",
        }
    }

    fn export(&self, world: &World) -> Result<ReferenceTcheckerExport, ReferenceRefusal> {
        let graph = world.package.graph();
        let reference = Value::Reference(world.reference("c"));
        let object = ReferenceObject {
            id: "c".to_owned(),
            type_name: "Call".to_owned(),
            reference: reference.clone(),
        };
        let operations: Vec<_> = self
            .operations()
            .into_iter()
            .map(|operation| ReferenceOperation {
                operation: operation.to_owned(),
                receiver: "c".to_owned(),
            })
            .collect();
        let integer = |field: &str| {
            (
                "c".to_owned(),
                field.to_owned(),
                Value::Integer(Integer::from(0_i64)),
            )
        };
        let flag = |field: &str| ("c".to_owned(), field.to_owned(), Value::Boolean(false));
        let initial = ReferenceFiniteState::new([
            integer("phase"),
            flag("inflight"),
            flag("late"),
            flag("retried"),
        ])
        .expect("the hand-written start is a finite valuation");
        let claim = match self.form {
            Form::Safety => ReferenceTimedClaim::Safety(
                graph
                    .temporal_clauses()
                    .iter()
                    .find(|node| node.clause().name() == self.claim)
                    .expect("the clause is declared"),
            ),
            Form::Possible => ReferenceTimedClaim::Possible(
                graph
                    .state_graph_claim(self.claim)
                    .expect("the claim is declared"),
            ),
        };
        export_tchecker(graph, claim, &object, &operations, &initial, &reference)
    }
}

/// What the analyzer settles the claim of `case` to.
fn settled(case: &Case) -> String {
    let workspace = Workspace::new(&format!("external-oracle-{}", case.name));
    let unit = timed_world::unit_text(timed_world::PACKAGE, TIMED, &case.body);
    let run = analyze(&request_over(
        &workspace,
        &unit,
        &case.document,
        &[rpc_snapshot()],
        json!({"items": [{"claim": case.claim}]}),
    ));
    label(&run.item(0)).to_owned()
}

#[trace("FR-1051-AC-33")]
#[test]
fn every_tchecker_row_has_a_case() {
    let found: BTreeSet<String> = cases().iter().map(|case| case.route.to_owned()).collect();
    assert_eq!(
        found,
        crate::external_oracle_rows::routes("TChecker"),
        "the cases are the TChecker rows of FR-1051 Named cases"
    );
}

#[trace("FR-1051-AC-33")]
#[test]
fn analysis_settles_each_hand_answer() {
    for case in cases() {
        assert_eq!(
            settled(&case),
            case.verdict(),
            "{} {}: reachable by hand {}",
            case.route,
            case.name,
            case.reachable
        );
    }
}

#[trace("FR-1051-AC-29")]
#[test]
fn each_unreachable_case_has_a_reachable_sibling_of_its_route() {
    for route in crate::external_oracle_rows::routes("TChecker") {
        let answers: BTreeSet<_> = cases()
            .iter()
            .filter(|case| case.route == route)
            .map(|case| case.reachable)
            .collect();
        assert_eq!(answers.len(), 2, "{route} has both answers");
    }
}

/// Where the reviewed export of each case is kept.
fn golden(case: &Case) -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/it/external_oracle/golden")
        .join(format!("{}.tck", case.name))
}

#[trace("FR-1051-AC-29")]
#[test]
fn each_case_exports_its_reviewed_golden() {
    for case in cases() {
        let world = case.world();
        let export = case
            .export(&world)
            .unwrap_or_else(|refusal| panic!("{}: {}", case.name, refusal.construct));
        assert_eq!(
            (export.locations, export.edges),
            case.counts,
            "{}: the counts differ from the hand count",
            case.name
        );
        let expected = std::fs::read_to_string(golden(&case))
            .unwrap_or_else(|error| panic!("{}: {error}", golden(&case).display()));
        assert_eq!(export.system, expected, "{}", case.name);
    }
}

#[trace("FR-1051-AC-29")]
#[test]
fn a_target_that_no_location_carries_is_refused_by_name() {
    let mut case = reset("never", true, false);
    case.body = case
        .body
        .replace("{ c.late }", "{ c.late and not c.retried }");
    let world = case.world();
    let refusal = case.export(&world).expect_err("no location is the target");
    assert_eq!(refusal.construct, "target label on no state");
}

/// The construct the export of the R-26 model with `from` written as `to` is
/// refused for.
fn refused(from: &str, to: &str) -> String {
    let mut case = reset("refused", true, true);
    assert!(case.body.contains(from), "the model has no {from}");
    case.body = case.body.replace(from, to);
    let world = case.world();
    case.export(&world)
        .expect_err("the export is refused")
        .construct
}

#[trace("FR-1051-AC-29")]
#[test]
fn a_disjunctive_timed_guard_is_refused_by_name() {
    assert_eq!(
        refused(
            "not self.retried and self.x >= 2 ms",
            "not self.retried and (self.x >= 2 ms or self.x <= 0 ms)"
        ),
        "disjunctive timed guard"
    );
}

#[trace("FR-1051-AC-29")]
#[test]
fn a_nonzero_clock_reset_is_refused_by_name() {
    assert_eq!(
        refused("self.x = 0 ms", "self.x = 1 ms"),
        "nonzero or selected clock reset"
    );
}

#[trace("FR-1051-AC-29")]
#[test]
fn an_urgent_operation_is_refused_by_name() {
    assert_eq!(
        refused(
            "possible LateReachable",
            "urgent Eager when { self.retried };\npossible LateReachable"
        ),
        "urgent operation"
    );
}

#[cfg(feature = "external-oracle")]
#[trace("FR-1051-AC-34")]
#[test]
fn tck_reach_agrees_with_each_exported_hand_answer() {
    use std::path::Path;
    use std::time::Duration;

    let found: BTreeSet<String> = cases().iter().map(|case| case.route.to_owned()).collect();
    assert_eq!(
        found,
        crate::external_oracle_rows::routes("TChecker"),
        "the external cross-check has a case for every TChecker row"
    );
    let pin = crate::external_oracle_runner::pins().tchecker;
    assert_eq!(
        pin.commit, "fa36f8aa26bc642510d92b56def4b6220845a588",
        "tck-reach upstream commit pin"
    );
    let program = std::env::var_os("TCK_REACH")
        .map(std::path::PathBuf::from)
        .expect("tck-reach: set TCK_REACH to the binary built from the pinned commit");

    for case in cases() {
        let world = case.world();
        let export = case
            .export(&world)
            .unwrap_or_else(|refusal| panic!("{}: {refusal}", case.route));
        let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{}.tck", case.name));
        std::fs::write(&file, &export.system)
            .unwrap_or_else(|error| panic!("{}: {error}", file.display()));
        let mut invocation = crate::external_oracle_runner::tck_reach(&pin, &program)
            .unwrap_or_else(|failure| panic!("{}: {failure}", case.route));
        invocation
            .command
            .args(["-a", "reach", "-l", export.label])
            .arg(&file);
        let output = crate::external_oracle_runner::run(invocation, Duration::from_secs(180))
            .unwrap_or_else(|failure| panic!("{}: {failure}", case.route));
        let reachable = crate::external_oracle_runner::parse_tck_reach_output(&output)
            .unwrap_or_else(|failure| panic!("{}: {failure}", case.route));
        assert_eq!(reachable, case.reachable, "{} {}", case.route, case.name);
    }
}
