// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked set universals through the existing linked provider and replay.

use super::{
    assignment_counterexample, both_entries, both_entries_under, engines_for, Fixture, EXTERNAL,
};
use filament_checked::model::capability::Capability;
use filament_exact::{Cancel, Value};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::analyze::{AnalyzeLimits, BackendTool, DeadlineSupply, Engine, Engines};
use fsl_analyze::provider::{self, ExternalProvider, ProviderAnswer, ProviderRequest};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_foundation::{BackendId, Setting};
use fsl_replay::{
    Certification, CertificationPolicy, ScalarSmtOperation, SmtEncodingLimits, SmtRunLimits,
    SolverStatus, TerminalValue,
};
use fsl_replay_base::test_support::{fixture_integer_value, fixture_origin};
use fsl_route::request::ExtentClassification;
use fsl_route::{
    BackendDescriptor, Candidate, Mode, ObligationForm, ProviderOrigin, ProviderParty,
};
use ix_trace_rs::trace;
use std::num::NonZeroU64;

#[derive(Debug)]
struct Solver {
    expected_assertion: &'static str,
    status: SolverStatus,
    model: Option<&'static [u8]>,
    limits: SmtRunLimits,
}

struct Run<'a, 'r> {
    invocation: provider::ScalarSmtInvocation<'a, 'r>,
    solver: &'a Solver,
}

impl provider::ScalarSmtInvocationEvidence for Run<'_, '_> {
    fn invocation(&self) -> &provider::ScalarSmtInvocation<'_, '_> {
        &self.invocation
    }
    fn status(&self) -> SolverStatus {
        self.solver.status
    }
    fn stdout(&self) -> Option<&[u8]> {
        self.solver.model
    }
    fn model(&self) -> Option<&[u8]> {
        self.solver.model
    }
    fn proof(&self) -> Option<&[u8]> {
        None
    }
}

impl provider::ScalarSmtExecutionEvidence for Run<'_, '_> {
    fn primary(&self) -> &dyn provider::ScalarSmtInvocationEvidence {
        self
    }
    fn z3(&self) -> Option<&dyn provider::ScalarSmtInvocationEvidence> {
        None
    }
}

impl ExternalProvider for Solver {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        cancel: &Cancel,
        owner: &mut OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, OutputAdmissionFailure> {
        let [item] = request.items() else {
            panic!("expected one checked item")
        };
        assert_eq!(request.smt_run_limits(item.index()), Some(self.limits));
        let selected = request.scalar_query_selection(item.index()).unwrap();
        let root = crate::route::TestRoot::with_cancel(cancel);
        let mut exec = root.exec();
        let query = provider::encode_scalar_smt_query(
            &selected,
            &SmtEncodingLimits::default(),
            owner,
            &exec,
        )
        .expect("the selected universal encodes");
        assert_eq!(query.operation(), ScalarSmtOperation::IntegerSetUniversal);
        let expected = format!(
            "(set-logic QF_LIA)\n(declare-const p0 Int)\n(assert {})\n(check-sat)\n",
            self.expected_assertion,
        );
        assert_eq!(query.bytes(), expected.as_bytes());
        let invocation = provider::scalar_smt_invocation(
            &selected,
            &query,
            NonZeroU64::MIN,
            provider::ScalarSmtInvocationRole::Primary,
        )
        .unwrap();
        let run = Run {
            invocation,
            solver: self,
        };
        let answer =
            provider::settle_scalar_smt_provider_answer(&selected, &query, &run, &mut exec)
                .expect("FSL settles the associated result");
        Ok(vec![answer])
    }
}

fn fixture(predicate: &str) -> Fixture {
    let declaration = format!(
        "function q using v(s: Set<Integer>): Boolean pure {{ forall(x in s: {predicate}) }}"
    );
    let (package, source) = crate::value_validity_support::package_with_source(&declaration);
    let graph = package.checker_record();
    let function = graph.checked().functions().callable("q").unwrap();
    let body = graph
        .semantic_graph()
        .node(function.identity().clone())
        .unwrap()
        .function_body()
        .unwrap();
    let claim = ["declaration", "claim"]
        .into_iter()
        .map(|role| fixture_origin(role, 0))
        .find(|origin| {
            graph
                .checked()
                .occurrences()
                .resolve(&body, origin)
                .is_some()
        })
        .map(|origin| OccurrenceKey::new(body, origin))
        .expect("the declared predicate belongs to its occurrence");
    Fixture {
        package,
        source,
        claim,
    }
}

#[test]
#[trace("FR-1065-AC-11")]
fn integer_set_universal_foundation_checks_native_demand_and_refutation() {
    let extent = ExtentClassification::Unbounded {
        finite_bound_available: false,
    };
    let held = engines_for(
        Box::new(Solver {
            expected_assertion: "(not (> (+ p0 1) p0))",
            status: SolverStatus::Unsat,
            model: None,
            limits: SmtRunLimits {
                max_solver_steps: 2,
                max_solver_time: 3,
            },
        }),
        false,
        ProviderOrigin::Linked,
        ProviderParty::FirstParty,
    );
    let holding = fixture("x + 1 > x");
    let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    assert!(limits.engines.set(Setting::SmtMaxSolverSteps, 2));
    assert!(limits.engines.set(Setting::SmtMaxSolverTime, 3));
    let (_, outcome) = both_entries_under(
        &holding,
        &held,
        false,
        CertificationPolicy::AdmitAny,
        vec![holding.item(&held, extent)],
        limits,
    );
    assert!(matches!(
        outcome.records[0].value(),
        TerminalValue::Proved {
            certification: Certification::Uncertified,
            ..
        }
    ));

    for (model, reproduces) in [
        (b"sat\n((define-fun p0 () Int (- 2)))\n".as_slice(), true),
        (b"sat\n((define-fun p0 () Int 2))\n".as_slice(), false),
    ] {
        let solver = engines_for(
            Box::new(Solver {
                expected_assertion: "(not (> p0 0))",
                status: SolverStatus::Sat,
                model: Some(model),
                limits: SmtRunLimits::default(),
            }),
            false,
            ProviderOrigin::Linked,
            ProviderParty::FirstParty,
        );
        let (_, outcome) = both_entries(&fixture("x > 0"), &solver, extent, false);
        if reproduces {
            assert!(matches!(outcome.records[0].value(), TerminalValue::Refuted));
            let kept = assignment_counterexample(&outcome.counterexamples);
            let [Value::Collection(set)] = kept.reproduced.assignment() else {
                panic!("one typed set")
            };
            let [Value::Integer(element)] = set.elements() else {
                panic!("one exact element")
            };
            assert_eq!(element, &fixture_integer_value(-2));
        } else {
            assert!(matches!(
                outcome.records[0].value(),
                TerminalValue::Inconclusive(_)
            ));
            assert!(outcome.counterexamples.is_empty());
        }
    }
}

#[derive(Debug)]
struct MustNotRun;

impl ExternalProvider for MustNotRun {
    fn settle(
        &self,
        _request: &ProviderRequest<'_>,
        _cancel: &Cancel,
        _owner: &mut OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, OutputAdmissionFailure> {
        panic!("a linked solver cannot receive an unadvertised obligation form");
    }
}

#[test]
#[trace("FR-075-AC-25", "FSpec-FR-349-AC-2")]
fn named_solver_refuses_unadvertised_checked_quantification_before_dispatch() {
    let descriptor = BackendDescriptor::new(
        Candidate::new(BackendId::new(EXTERNAL)),
        ProviderOrigin::Linked,
        ProviderParty::FirstParty,
        [(Capability::ValueValidity, Mode::Unbounded)],
        None,
        None,
    )
    .unwrap()
    .with_obligation_forms([ObligationForm::MathematicalInteger]);
    let tool = BackendTool::new("fixture", "1").unwrap();
    let engine = Engine::external(descriptor, tool, Box::new(MustNotRun)).unwrap();
    let mut engines = Engines::fsl().unwrap();
    engines.with(engine).unwrap();
    let extent = ExtentClassification::Unbounded {
        finite_bound_available: false,
    };
    let (_, outcome) = both_entries(&fixture("x > 0"), &engines, extent, false);
    let record = &outcome.records[0];
    assert!(matches!(record.value(), TerminalValue::Unsupported(_)));
    assert_eq!(
        record.disposition_detail().unwrap()["form"],
        "unbounded-quantification"
    );
}
