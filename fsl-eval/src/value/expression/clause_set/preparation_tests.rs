// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared runner sequencing with real source/admission/evaluation. The host
//! decorates native calls; it does not substitute a clause result or qualify
//! the separate diagnostic Host's complete metadata cost schedule.

use filament_eval::{CallFailure, FamilyOutcome};
use filament_exact::{Meter, Outcome, Value};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{PackageDeclarations, SCALAR_LIMITS_UNLIMITED};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::clause_observation::Observation as ClauseObservation;
use fsl_semantics::model::observation::{
    admit_observations, AdmittedObservations, AnchorKind, ClauseFacts, ClauseSelection,
    ClauseSelectionInput, DocumentRef, ObservationLimits, Provisions, SelectedAnchor,
    SelectedObject,
};
use ix_trace_rs::trace;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

use super::{run_group, verdict, ClauseHost, ClauseSetEntry, Verdict};
use crate::value::{CheckedPackageEvaluation, ClauseEvaluation, QualifiedName};

fn fixture(run: impl FnOnce(&CheckedPackage, &[(QualifiedName, AdmittedObservations)])) {
    let models = fsl_model_intake::package_input([include_bytes!(
        "../../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("original selected model");
    let parser = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser,
        fsl_foundation::SourceIdentity::new("test", "clause-result-preparation"),
        "clause-result-preparation.native",
        br#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
model M = "example/config-version";
invariant AlphaFalse using v on M::ConfigVersion at current { false }
invariant BetaTrue using v on M::ConfigVersion at current { true }
"#,
        fsl_cst::Limits::default(),
    )
    .expect("authored clauses parse");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("original forms");
    let selected = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &models,
        ModelNormalizationLimits::default(),
    )
    .expect("original admitted model selection");
    let graph = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "clause-result-preparation".to_owned(),
        unit,
        selected,
        Vec::new(),
    )
    .expect("original declarations")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::value::S6aRewardEvaluator,
    )
    .expect("original clauses check");
    let identity = DocumentRef {
        authority: "test".to_owned(),
        identity: "clause-state".to_owned(),
    };
    let snapshot = serde_json::to_vec(&serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "clause-state"},
        "observation": "current", "model": {"identity": "example/config-version"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": "ix://example/config-version/config_history",
            "complete": true, "objects": [{"key": "c1", "type": "ix://example/config-version/ConfigVersion",
                "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}}]}]
    })).expect("actual snapshot document");
    let snapshots = BTreeMap::from([(identity.clone(), snapshot)]);
    let invocations = BTreeMap::new();
    let mut clauses = Vec::new();
    for name in ["AlphaFalse", "BetaTrue"] {
        let clause = graph.state_clause(name).expect("original checked clause");
        let observed = admit_observations(
            graph.model_selections(),
            graph.scope().types(),
            &ClauseFacts {
                identity: clause.identity(),
                kind: clause.kind(),
                context: clause.context(),
                operation: None,
                operations: Default::default(),
                named_populations: clause.named_reads(),
            },
            &models,
            ModelNormalizationLimits::default(),
            &Provisions {
                snapshots: &snapshots,
                invocations: &invocations,
            },
            &ClauseSelection {
                name: name.to_owned(),
                input: ClauseSelectionInput::Current {
                    snapshot: identity.clone(),
                    anchor: SelectedAnchor {
                        kind: AnchorKind::Initialization,
                        name: "start".to_owned(),
                    },
                    self_object: Some(SelectedObject {
                        population: "ix://example/config-version/config_history".to_owned(),
                        key: "c1".to_owned(),
                    }),
                },
            },
            ObservationLimits::default(),
        )
        .expect("actual checked clause observation admission");
        clauses.push((
            QualifiedName::unqualified(name).expect("native name"),
            observed,
        ));
    }
    run(&CheckedPackage::link(graph), &clauses);
}

/// A forwarding real source host with a real slot-admission owner. Owned names
/// use the ordinary native Clone contract; name cost qualification belongs to
/// the actual diagnostic Host. No body result is injected or synthesized.
struct Host<'a> {
    package: &'a CheckedPackage,
    events: RefCell<Vec<&'static str>>,
    bodies: Cell<usize>,
    native_verdict: Cell<Option<Verdict>>,
}
impl<'a> Host<'a> {
    fn new(package: &'a CheckedPackage) -> Self {
        Self {
            package,
            events: RefCell::new(Vec::new()),
            bodies: Cell::new(0),
            native_verdict: Cell::new(None),
        }
    }
}
impl ClauseHost for Host<'_> {
    fn clause_observation(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations,
    ) -> Result<ClauseObservation, CallFailure> {
        <CheckedPackage as ClauseHost>::clause_observation(self.package, name, observations)
    }
    fn clause(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations,
        types: &TypeEnvironment,
        meter: &mut Meter,
    ) -> Result<ClauseEvaluation, CallFailure> {
        self.events.borrow_mut().push("body");
        self.bodies.set(self.bodies.get() + 1);
        let evaluation =
            <CheckedPackage as ClauseHost>::clause(self.package, name, observations, types, meter)?;
        self.native_verdict.set(Some(verdict(&evaluation)));
        Ok(evaluation)
    }
}

#[trace("FR-107-AC-18")]
#[test]
fn ordinary_clause_runner_keeps_results_and_meter_refusals_in_order() {
    fixture(|package, clauses| {
        let group: Vec<_> = clauses
            .iter()
            .map(|(name, observed)| (name, observed))
            .collect();
        for stopped in [false, true] {
            let host = Host::new(package);
            let mut limits = SCALAR_LIMITS_UNLIMITED;
            if stopped {
                limits.work_units = 0;
            }
            let mut results = Vec::new();
            let mut seen = Vec::new();
            let complete = run_group(
                &host,
                &group,
                package.graph().scope().types(),
                &mut || Meter::new(limits),
                true,
                &mut results,
                &mut seen,
            )
            .expect("adequate ready-slot owner");
            assert!(!complete);
            assert_eq!(host.bodies.get(), 1);
            assert_eq!(results.len(), 1);
            assert_eq!(seen.len(), 1);
            assert_eq!(results[0].name, clauses[0].0);
            assert_eq!(*host.events.borrow(), ["body"]);
            if stopped {
                assert!(seen[0] == Verdict::Incomplete);
                assert!(
                    matches!(&results[0].evaluation.evaluation.outcome, FamilyOutcome::Evaluated(Outcome::Incomplete(original)) if original.limit_kind == filament_exact::LimitKind::WorkUnits && original.limit == 0 && original.consumed == 0)
                );
                assert_eq!(super::combine(&seen), super::ClauseSetOutcome::Incomplete);
            } else {
                assert!(seen[0] == Verdict::False);
                assert_eq!(super::combine(&seen), super::ClauseSetOutcome::False);
                assert!(matches!(
                    results[0].evaluation.evaluation.outcome,
                    FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false)))
                ));
            }
        }
    });
}

#[trace("FR-107-AC-23")]
#[test]
fn ordinary_clause_runner_records_the_evaluated_result_without_an_output_owner() {
    fixture(|package, clauses| {
        let host = Host::new(package);
        let group = [(&clauses[0].0, &clauses[0].1)];
        let mut results = Vec::new();
        let mut seen = Vec::new();
        assert!(!run_group(
            &host,
            &group,
            package.graph().scope().types(),
            &mut || {
                let mut limits = SCALAR_LIMITS_UNLIMITED;
                limits.work_units = 0;
                Meter::new(limits)
            },
            true,
            &mut results,
            &mut seen
        )
        .expect("ordinary evaluator reports its metered incomplete result"));
        assert_eq!(host.bodies.get(), 1);
        assert!(host.native_verdict.get() == Some(Verdict::Incomplete));
        assert_eq!(results.len(), 1);
        assert_eq!(seen, [Verdict::Incomplete]);
        assert!(matches!(
            &results[0].evaluation.evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Incomplete(original))
                if original.limit_kind == filament_exact::LimitKind::WorkUnits
                    && original.limit == 0
                    && original.consumed == 0
        ));
        assert_eq!(*host.events.borrow(), ["body"]);
        assert_eq!(super::combine(&seen), super::ClauseSetOutcome::Incomplete);
    });
}

#[trace("FR-107-AC-18")]
#[test]
fn ordinary_clause_result_order_and_names_keep_the_existing_native_sequence() {
    fixture(|package, clauses| {
        let host = Host::new(package);
        let group: Vec<_> = clauses
            .iter()
            .map(|(name, observed)| (name, observed))
            .collect();
        let mut results = Vec::new();
        let mut seen = Vec::new();
        assert!(run_group(
            &host,
            &group,
            package.graph().scope().types(),
            &mut || Meter::new(SCALAR_LIMITS_UNLIMITED),
            false,
            &mut results,
            &mut seen
        )
        .unwrap());
        assert_eq!(*host.events.borrow(), ["body", "body"]);
        assert!(seen == [Verdict::False, Verdict::True]);
        assert_eq!(super::combine(&seen), super::ClauseSetOutcome::False);
        let ordinary_entries: Vec<_> = clauses
            .iter()
            .map(|(name, observed)| (name.clone(), observed))
            .collect();
        let ordinary = package
            .evaluate_clause_set(&ordinary_entries, SCALAR_LIMITS_UNLIMITED)
            .expect("unchanged ordinary owner and source evaluator");
        assert_eq!(ordinary.outcome, super::ClauseSetOutcome::False);
        assert_eq!(ordinary.results.len(), results.len());
        for (actual, ordinary) in results.iter().zip(&ordinary.results) {
            assert_eq!(actual.name, ordinary.name);
            assert!(verdict(&actual.evaluation) == verdict(&ordinary.evaluation));
        }
    });
}
