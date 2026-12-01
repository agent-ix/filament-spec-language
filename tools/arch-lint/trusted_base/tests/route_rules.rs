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
        if data::FSL
            .check_entries
            .iter()
            .any(|(path, _)| *path == source)
        {
            assert!(
                data::FSL
                    .route_rules
                    .iter()
                    .any(|rule| rule.source.contains(&source.as_str())
                        && rule.package.contains(package)),
                "unregistered source/package pair: {source}, {package}"
            );
        }
    }
}
