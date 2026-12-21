// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hand truth tables and literal FR-338 vectors, without a producer monitor.

use super::*;
use fsl_eval::automaton::ContextRoot;
use fsl_foundation::SourceIdentity;
use fsl_semantics::check::{check_clauses, PackageDeclarations};
use ix_trace_rs::trace;

const EVENT: &str = "filament.temporal.event-position.false-extension/v1";
// Codec-only context; source/package tests exercise real clause identities.
const CONTEXT: &str =
    r#"[["deadlock-freedom"],"filament.temporal.event-position.false-extension/v1","origin",[]]"#;
const PROPERTY: &str = r#"["property-automaton-context/v1","bounded","ordinary",["2"],[[["0",["atom","0"]],["1",["not","0"]],["2",["future","always",["closed","0","10"],null,"0"]],["3",["future","eventually",["closed","0","10"],null,"1"]],["4",["future","eventually",["closed","0","100"],null,"2"]],["5",["future","always",["closed","0","100"],null,"3"]]],[false,false,true,true,true,true],["0","1","2","3","4","5"]],["property-state/v1",["4"],[],[],[]],[null,null,null,null,null]]"#;

fn with_formula<R>(body: &str, use_formula: impl FnOnce(&CheckedFormula) -> R) -> R {
    let root = crate::exec_fixture::Root::new();
    let ctx = root.ctx();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"{EVENT}\";\n\
         record Counter {{ level: Int[0,9]; }}\n\
         temporal C using t over (c: Counter) clock \"events\" on origin {{ {body} }}\n"
    );
    let parser = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser,
        SourceIdentity::new("monitor", "unit"),
        "unit.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).unwrap();
    let package = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        fsl_semantics::model::intake::SelectedModels::default(),
        Vec::new(),
        ctx.bounds(),
        ctx.builder(),
    )
    .unwrap();
    let clauses = check_clauses(&package);
    let [Ok(clause)] = clauses.as_slice() else {
        panic!("{clauses:?}")
    };
    use_formula(clause.0.formula())
}

fn context() -> StateContext {
    StateContext {
        root: ContextRoot::DeadlockFreedom,
        profile: TemporalProfile::EventPositionFalseExtension,
        activation: ContextActivation::Origin,
        binding: Vec::new(),
    }
}

fn monitor(body: &str) -> BoundedMonitor {
    with_formula(body, |formula| {
        BoundedMonitor::new(formula, &context(), 1000).unwrap()
    })
}

fn expected(body: &str) -> Vec<u8> {
    format!(r#"["filament.automaton-state-key/v1",{CONTEXT},{body}]"#).into_bytes()
}

fn nested_expected(counters: &[&str]) -> Vec<u8> {
    let mut members: Vec<_> = counters.iter().map(|counter| {
        format!(r#"["filament.automaton-state-key/v1",{PROPERTY},["property-state/v1",[],{counter},[],[]]]"#)
    }).collect();
    members.sort();
    // JSON's string escaping is the only codec used for this literal oracle.
    let members = serde_json::to_string(&members).unwrap();
    expected(&format!(r#"["qualified-formula-state/v1",{members}]"#))
}

#[trace("FR-201-AC-13", "FR-338-AC-4")]
#[test]
fn flat_truth_table_and_full_key_vectors() {
    for (operator, always) in [("eventually", false), ("always", true)] {
        let mut monitor = monitor(&format!("{operator}[0,2] holds(true)"));
        for bits in 0_u8..8 {
            let letters = (0..3).map(|bit| bits & (1 << bit) != 0).collect::<Vec<_>>();
            let mut state = monitor.start(letters[0]).unwrap();
            let distance = if always { "extent" } else { "deadline" };
            if matches!(monitor.state(state).unwrap(), Verdict::Open { .. }) {
                let body = format!(
                    r#"["bounded",["origin","2"],[[[],[],[[[],"positive","{distance}","2"]],[]]]]"#
                );
                assert_eq!(monitor.key(state).unwrap().as_bytes(), expected(&body));
                assert_eq!(monitor.rank(state).unwrap(), 2);
                assert_eq!(monitor.terminal(state).unwrap(), Verdict::Reject);
            }
            for letter in &letters[1..] {
                state = monitor.step(state, *letter).unwrap();
            }
            let accepted = if always {
                letters.iter().all(|v| *v)
            } else {
                letters.iter().any(|v| *v)
            };
            assert_eq!(
                monitor.state(state).unwrap(),
                if accepted {
                    Verdict::Accept
                } else {
                    Verdict::Reject
                }
            );
            assert_eq!(monitor.rank(state).unwrap(), 0);
            assert_eq!(
                monitor.key(state).unwrap().as_bytes(),
                expected(if accepted {
                    r#"["accept"]"#
                } else {
                    r#"["reject"]"#
                })
            );
        }
    }
    for body in [
        "holds(true)",
        "eventually[0,0] holds(true)",
        "always[0,0] holds(true)",
    ] {
        let mut monitor = monitor(body);
        for holds in [false, true] {
            let state = monitor.start(holds).unwrap();
            assert_eq!(
                monitor.state(state).unwrap(),
                if holds {
                    Verdict::Accept
                } else {
                    Verdict::Reject
                }
            );
        }
    }
}

#[trace("FR-186-AC-3", "FR-338-AC-4", "FR-1051-AC-25")]
#[test]
fn nested_members_rank_and_closed_endpoint_vectors() {
    let mut monitor = monitor("eventually[0,100] always[0,10] holds(true)");
    let initial_false = monitor.start(false).unwrap();
    assert_eq!(monitor.rank(initial_false).unwrap(), 1100);
    assert_eq!(
        monitor.key(initial_false).unwrap().as_bytes(),
        nested_expected(&[r#"[["4","deadline",true,"100"]]"#])
    );
    let initial_true = monitor.start(true).unwrap();
    assert_eq!(
        monitor.rank(initial_true).unwrap(),
        1100,
        "branches are alternatives, not a combined debt"
    );
    assert_eq!(
        monitor.key(initial_true).unwrap().as_bytes(),
        nested_expected(&[
            r#"[["2","extent",true,"10"]]"#,
            r#"[["4","deadline",true,"100"]]"#,
        ])
    );
    let twice = monitor.step(initial_true, true).unwrap();
    assert_eq!(
        monitor.key(twice).unwrap().as_bytes(),
        nested_expected(&[
            r#"[["2","extent",true,"9"]]"#,
            r#"[["2","extent",true,"10"]]"#,
            r#"[["4","deadline",true,"99"]]"#,
        ]),
        "a later selection cannot replace the earlier live G obligation",
    );
    let mut early = twice;
    for _ in 2..=10 {
        early = monitor.step(early, true).unwrap();
    }
    assert_eq!(monitor.state(early).unwrap(), Verdict::Accept);
    let counters = (1..=10)
        .map(|remaining| format!(r#"[["2","extent",true,"{remaining}"]]"#))
        .chain([
            r#"[["4","deadline",true,"90"]]"#.to_owned(),
            "[]".to_owned(),
        ])
        .collect::<Vec<_>>();
    assert_eq!(
        monitor.key(early).unwrap().as_bytes(),
        nested_expected(&counters.iter().map(String::as_str).collect::<Vec<_>>()),
        "the reached set preserves other choices even beside a settled member",
    );
    let interrupted = monitor.step(initial_true, false).unwrap();
    assert_eq!(
        monitor.key(interrupted).unwrap().as_bytes(),
        nested_expected(&[r#"[["4","deadline",true,"99"]]"#])
    );
    let mut state = initial_false;
    for _ in 1..100 {
        state = monitor.step(state, false).unwrap();
    }
    assert_eq!(monitor.rank(state).unwrap(), 11);
    let expired = monitor.step(state, false).unwrap();
    assert_eq!(monitor.state(expired).unwrap(), Verdict::Reject);
    assert_eq!(
        monitor.key(expired).unwrap().as_bytes(),
        expected(r#"["qualified-formula-state/v1",[]]"#)
    );
    state = monitor.step(state, true).unwrap();
    assert_eq!(monitor.rank(state).unwrap(), 10);
    assert_eq!(
        monitor.key(state).unwrap().as_bytes(),
        nested_expected(&[r#"[["2","extent",true,"10"]]"#])
    );
    for remaining in (1..10).rev() {
        state = monitor.step(state, true).unwrap();
        assert_eq!(monitor.rank(state).unwrap(), remaining);
        assert_eq!(monitor.terminal(state).unwrap(), Verdict::Reject);
    }
    let failed_endpoint = monitor.step(state, false).unwrap();
    assert_eq!(monitor.state(failed_endpoint).unwrap(), Verdict::Reject);
    state = monitor.step(state, true).unwrap();
    assert_eq!(monitor.state(state).unwrap(), Verdict::Accept);
    assert_eq!(
        monitor.key(state).unwrap().as_bytes(),
        nested_expected(&["[]"])
    );
    assert_eq!(
        monitor.decision_key(true).unwrap().as_bytes(),
        expected(r#"["qualified-formula-state/v1",["decided",true]]"#)
    );
    assert_ne!(
        monitor.key(state).unwrap(),
        monitor.decision_key(true).unwrap()
    );
}

#[trace("FR-338-AC-4", "FR-201-AC-11", "FR-202-AC-16")]
#[test]
fn allocation_order_is_not_identity_and_limits_are_typed() {
    let body = "eventually[0,2] holds(true)";
    let mut first = monitor(body);
    let mut reordered = monitor(body);
    let a = first.start(false).unwrap();
    reordered.start(true).unwrap();
    let b = reordered.start(false).unwrap();
    assert_ne!(a, b);
    assert_eq!(first.key(a).unwrap(), reordered.key(b).unwrap());
    assert_eq!(
        first.state(Handle(usize::MAX)),
        Err(MonitorError::UnknownState)
    );
    assert!(matches!(
        with_formula(body, |formula| BoundedMonitor::new(formula, &context(), 0)),
        Err(MonitorError::StateLimit { limit: 0 })
    ));
    let mut capped = with_formula(body, |formula| {
        BoundedMonitor::new(formula, &context(), 1).unwrap()
    });
    assert_eq!(
        capped.start(false),
        Err(MonitorError::StateLimit { limit: 1 })
    );
    let mut capped = with_formula(body, |formula| {
        BoundedMonitor::new(formula, &context(), 2).unwrap()
    });
    let state = capped.start(false).unwrap();
    assert_eq!(capped.start(false).unwrap(), state);
    assert_eq!(
        capped.step(state, false),
        Err(MonitorError::StateLimit { limit: 2 })
    );
}

#[trace("FR-201-AC-11", "FR-338-AC-4")]
#[test]
fn admission_is_derived_from_checked_syntax_and_context() {
    for body in [
        "holds(true)",
        "eventually[0,0] holds(true)",
        "always[0,2] holds(true)",
        "eventually[0,100] always[0,10] holds(true)",
    ] {
        with_formula(body, |formula| {
            assert!(BoundedMonitor::supports(
                formula,
                TemporalProfile::EventPositionFalseExtension
            ));
            assert!(!BoundedMonitor::supports(
                formula,
                TemporalProfile::InfiniteTrace
            ));
            let mut foreign = context();
            foreign.profile = TemporalProfile::InfiniteTrace;
            assert!(matches!(
                BoundedMonitor::new(formula, &foreign, 1000),
                Err(MonitorError::Unsupported)
            ));
            foreign = context();
            foreign.activation = ContextActivation::Each;
            assert!(matches!(
                BoundedMonitor::new(formula, &foreign, 1000),
                Err(MonitorError::Unsupported)
            ));
        });
    }
    for body in [
        "eventually[1,2] holds(true)",
        "eventually[0,99] always[0,10] holds(true)",
        "always[0,2] eventually[0,1] holds(true)",
        "holds(true) and holds(false)",
    ] {
        with_formula(body, |formula| {
            assert!(
                !BoundedMonitor::supports(formula, TemporalProfile::EventPositionFalseExtension),
                "{body}"
            );
            assert!(matches!(
                BoundedMonitor::new(formula, &context(), 1000),
                Err(MonitorError::Unsupported)
            ));
        });
    }
}
