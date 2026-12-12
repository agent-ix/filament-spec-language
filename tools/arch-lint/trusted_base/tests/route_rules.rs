// SPDX-License-Identifier: AGPL-3.0-or-later
//! Split-route ownership fails on copies, omissions and non-call references.

use ix_trace_rs::trace;

use super::super::{data, RouteRule};
use super::{Fixture, Policy, BARE};

const SHARED: RouteRule = RouteRule {
    id: "closed-subject",
    owner: "fsl_replay::certificate::closed",
    source: &["fsl_replay::certificate::source"],
    package: &["fsl_replay::certificate::package"],
    producer: &[],
};

fn run(source: &str) -> super::super::Outcome {
    let fixture = Fixture::new();
    fixture.checker(source);
    fixture.run(&Policy {
        route_rules: &[SHARED],
        ..BARE
    })
}

#[trace("FR-1051-AC-20")]
#[test]
fn an_inline_or_local_copy_does_not_replace_the_shared_rule_call() {
    for bodies in [
        "pub fn source(n:i32)->bool { n>=0 } pub fn package(n:i32)->bool { n>=0 }",
        "fn a(n:i32)->bool{n>=0} fn b(n:i32)->bool{n>=0}
         pub fn source(n:i32)->bool{a(n)} pub fn package(n:i32)->bool{b(n)}",
        "pub fn source(_:i32)->bool{let _=closed; true}
         pub fn package(_:i32)->bool{use self::closed as alias; let _=alias; true}",
        "fn a(n:i32)->bool{b(n)} fn b(n:i32)->bool{a(n)}
         pub fn source(n:i32)->bool{a(n)} pub fn package(n:i32)->bool{b(n)}",
    ] {
        let outcome = run(&format!("pub fn closed(n:i32)->bool{{n>=0}} {bodies}"));
        assert!(!outcome.passed(), "{bodies}");
        let findings = outcome.findings.join("\n");
        for text in [
            "route rule closed-subject",
            "certificate::closed",
            "source",
            "package",
            "certificate.rs:",
        ] {
            assert!(
                findings.contains(text),
                "missing {text}: {}",
                outcome.report()
            );
        }
    }
}

#[trace("FR-1051-AC-20")]
#[test]
fn actual_aliased_and_transitive_calls_share_one_rule() {
    let outcome = run("pub fn closed(n:i32)->bool{n>=0}
        fn hop(n:i32)->bool{closed(n)}
        pub fn source(n:i32)->bool{hop(n)}
        pub fn package(n:i32)->bool{use self::closed as alias; alias(n)}");
    assert!(outcome.passed(), "{}", outcome.report());
    let outcome = run("pub fn closed(n:i32)->bool{n>=0}
        pub fn source(n:i32)->bool{let closed=closed(n); closed}
        pub fn package(n:i32)->bool{let closed=closed(n); closed}");
    assert!(outcome.passed(), "{}", outcome.report());
}

#[trace("FR-1051-AC-20")]
#[test]
fn shadowed_bindings_and_uncalled_local_functions_are_not_the_owner() {
    for body in [
        "let closed = |n| n>=0; closed(n)",
        "let alias = |n| n>=0; if let Some(closed) = Some(alias) { closed(n) } else {false}",
        "match Some(|n|n>=0) { Some(closed)=>closed(n), None=>false }",
        "for closed in [|n|n>=0] { return closed(n); } false",
        "fn never_called(n:i32)->bool{closed(n)} n>=0",
        "fn closed(n:i32)->bool{n>=0} closed(n)",
    ] {
        let outcome = run(&format!(
            "pub fn closed(n:i32)->bool{{n>=0}}
            pub fn source(n:i32)->bool{{{body}}} pub fn package(n:i32)->bool{{{body}}}"
        ));
        assert!(!outcome.passed(), "{body}");
        assert!(
            outcome
                .findings
                .iter()
                .any(|line| line.contains("does not call the shared owner")),
            "{}",
            outcome.report()
        );
    }
    let parameter = run("pub fn closed(n:i32)->bool{n>=0}
        pub fn source(closed:fn(i32)->bool,n:i32)->bool{closed(n)}
        pub fn package(closed:fn(i32)->bool,n:i32)->bool{closed(n)}");
    assert!(!parameter.passed(), "{}", parameter.report());
}

#[trace("FR-1051-AC-20", "FR-1051-AC-22")]
#[test]
fn uncalled_closures_do_not_credit_the_enclosing_route() {
    for body in [
        "let unused = || closed(n); n >= 0",
        "let unused = async { closed(n) }; n >= 0",
        "let invoke = || async { closed(n) }; let unused = invoke(); n >= 0",
        "let invoke = async || closed(n); let unused = invoke(); n >= 0",
        "let invoked = || { let unused = || closed(n); n >= 0 }; invoked()",
        "fn ignore<T>(_:T) {} ignore(||closed(n)); n >= 0",
        "let invoked = || closed(n); { let invoked = || n >= 0; invoked() }",
    ] {
        let outcome = run(&format!(
            "pub fn closed(n:i32)->bool{{n>=0}}
             pub fn source(n:i32)->bool{{{body}}}
             pub fn package(n:i32)->bool{{{body}}}"
        ));
        assert!(!outcome.passed(), "uncalled owner: {body}");
        assert!(
            outcome
                .findings
                .iter()
                .any(|line| line.contains("does not call the shared owner")),
            "{}",
            outcome.report()
        );
    }
}

#[trace("FR-1051-AC-20")]
#[test]
fn invoked_local_and_immediate_closures_credit_their_own_calls() {
    for body in [
        "let invoke = || closed(n); invoke()",
        "(|| closed(n))()",
        "let invoke = || closed(n); let alias = invoke; alias()",
        "let invoke = |n| closed(n); invoke(n)",
    ] {
        let outcome = run(&format!(
            "pub fn closed(n:i32)->bool{{n>=0}}
             pub fn source(n:i32)->bool{{{body}}}
             pub fn package(n:i32)->bool{{{body}}}"
        ));
        assert!(
            outcome.passed(),
            "called owner: {body}: {}",
            outcome.report()
        );
    }
}

#[trace("FR-1051-AC-20", "FR-1051-AC-22")]
#[test]
fn only_a_resolved_callees_invoked_parameter_credits_its_callback() {
    for (dispatch, expected) in [
        (
            "fn dispatch(callback:impl FnOnce()->bool,n:i32)->bool{callback()}",
            true,
        ),
        (
            "fn dispatch(callback:impl FnOnce()->bool,n:i32)->bool{let unused=||callback();n>=0}",
            false,
        ),
        (
            "fn dispatch(callback:impl FnOnce()->bool,n:i32)->bool{let callback=||n>=0;callback()}",
            false,
        ),
        (
            "fn dispatch(callback:impl FnOnce()->bool,n:i32)->bool{n>=0}",
            false,
        ),
    ] {
        let outcome = run(&format!(
            "pub fn closed(n:i32)->bool{{n>=0}} {dispatch}
             pub fn source(n:i32)->bool{{dispatch(||closed(n),n)}}
             pub fn package(n:i32)->bool{{use self::dispatch as alias;alias(||closed(n),n)}}"
        ));
        assert_eq!(
            outcome.passed(),
            expected,
            "{dispatch}: {}",
            outcome.report()
        );
    }
    let asynchronous = run("pub fn closed(n:i32)->bool{n>=0}
        async fn dispatch(callback:impl FnOnce()->bool)->bool{callback()}
        pub fn source(n:i32)->bool{let unused=dispatch(||closed(n));n>=0}
        pub fn package(n:i32)->bool{let unused=dispatch(||closed(n));n>=0}");
    assert!(!asynchronous.passed(), "{}", asynchronous.report());
    for body in [
        "external::dispatch(||closed(n)); n>=0",
        "let dispatch=|callback| n>=0;dispatch(||closed(n))",
    ] {
        let outcome = run(&format!(
            "pub fn closed(n:i32)->bool{{n>=0}}
             pub fn source(n:i32)->bool{{{body}}}
             pub fn package(n:i32)->bool{{{body}}}"
        ));
        assert!(
            !outcome.passed(),
            "unresolved callback: {body}: {}",
            outcome.report()
        );
    }
}

#[trace("FR-1051-AC-20")]
#[test]
fn a_rule_owner_must_exist_once_on_the_checker_side() {
    for (owner, expected) in [
        ("", "has 0 definitions"),
        (
            "#[cfg(a)] pub fn closed(n:i32)->bool{n>=0}
          #[cfg(b)] pub fn closed(n:i32)->bool{n>=0}",
            "has 2 definitions",
        ),
    ] {
        let outcome = run(&format!(
            "{owner} pub fn source(n:i32)->bool{{closed(n)}}
            pub fn package(n:i32)->bool{{closed(n)}}"
        ));
        assert!(
            outcome.errors.iter().any(|line| line.contains(expected)),
            "{}",
            outcome.report()
        );
        let errors = outcome.errors.join("\n");
        for site in [
            "source fsl_replay::certificate::source",
            "package fsl_replay::certificate::package",
        ] {
            assert!(errors.contains(site), "{}", outcome.report());
        }
    }
}

#[trace("FR-1051-AC-22")]
#[test]
fn a_producer_copy_is_refused_even_when_both_checker_routes_call_the_owner() {
    let fixture = Fixture::new();
    fixture.write(
        "fsl-eval/src/lib.rs",
        &format!("{}\n", super::EVAL).replace(
            "pub struct StateKey;",
            "pub struct StateKey; pub fn closed(n:i32)->bool{n>=0}",
        ),
    );
    fixture.checker(
        "pub fn source(n:i32)->bool{fsl_eval::simulation::closed(n)}
        pub fn package(n:i32)->bool{fsl_eval::simulation::closed(n)}",
    );
    fixture.analyze("pub fn run(n:i32)->bool{n>=0}");
    let policy = Policy {
        route_rules: &[RouteRule {
            owner: "fsl_eval::simulation::closed",
            producer: &["fsl_analyze::run"],
            ..SHARED
        }],
        ..BARE
    };
    let outcome = fixture.run(&policy);
    assert!(
        outcome
            .findings
            .iter()
            .any(|line| line.contains("fsl_analyze::run")
                && line.contains("shared owner fsl_eval::simulation::closed")),
        "{}",
        outcome.report()
    );
    fixture.analyze("pub fn run(n:i32)->bool{fsl_eval::simulation::closed(n)}");
    let accepted = fixture.run(&policy);
    assert!(accepted.passed(), "{}", accepted.report());
}

#[trace("FR-1051-AC-20")]
#[test]
fn every_named_source_package_entry_pair_has_a_registered_owner() {
    for (package, _) in data::FSL.check_entries {
        let source = package
            .strip_suffix("_from_package")
            .map(str::to_owned)
            .or_else(|| {
                package
                    .strip_suffix("_package")
                    .map(|stem| format!("{stem}_source"))
            });
        let Some(source) = source else {
            continue;
        };
        // Source checks can be in the engine while the package route
        // remains in the independent checker. Check both exact paths.
        let moved = source
            .strip_prefix("fsl_replay_certificate_check::")
            .map(|path| format!("fsl_replay_engine::{path}"));
        for (entry, _) in data::FSL.check_entries {
            if *entry != source && Some(*entry) != moved.as_deref() {
                continue;
            }
            assert!(
                data::FSL
                    .route_rules
                    .iter()
                    .any(|rule| rule.source.contains(entry) && rule.package.contains(package)),
                "unregistered source/package pair: {entry}, {package}"
            );
        }
    }
}

#[trace("FR-1051-AC-10", "FR-1051-AC-20")]
#[test]
fn independent_preflight_decisions_share_the_source_routes_and_rule_owners() {
    for (decision, source) in [
        (
            "fsl_replay_certificate_check::model_check::replay::check_model_trace",
            "fsl_replay_engine::model_check::replay::replay_model_trace",
        ),
        (
            "fsl_replay_certificate_check::model_check::replay::check_protocol_trace",
            "fsl_replay_engine::model_check::replay::replay_protocol_trace_with_temporal_selections",
        ),
        (
            "fsl_replay_certificate_check::model_check::graph_replay::check_graph",
            "fsl_replay_engine::model_check::graph_replay::replay_model_graph",
        ),
    ] {
        let routes = |name: &str| {
            data::FSL.check_entries.iter().find_map(|(entry, ids)| (*entry == name).then_some(*ids))
        };
        let rules = |name: &str| {
            data::FSL.route_rules.iter().filter(|rule| rule.source.contains(&name))
                .map(|rule| rule.id).collect::<Vec<_>>()
        };
        assert!(routes(source).is_some(), "{source}");
        assert_eq!(routes(decision), routes(source), "{decision}");
        assert!(!rules(source).is_empty(), "{source}");
        assert_eq!(rules(decision), rules(source), "{decision}");
    }
}
