// SPDX-License-Identifier: AGPL-3.0-or-later

use crate::counter;
use crate::counter::CounterStarts as _;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::model_check::{check_model, ModelCheckRefusal, ModelCheckRequest};
use fsl_eval::model_subject::{ModelLetters, ModelSubject};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::model::{ClauseLetters, PackageModelInput};
use fsl_package::{EmitLimits, EmitRequest, V2ReadLimits};
use fsl_replay::{ModelCheckItem, ModelCheckLimits, ModelCheckOutcome};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use ix_trace_rs::trace;

#[test]
#[trace("TC-3322")]
fn en1_source_and_package_refuse_a_disconnected_position_reader_after_selection() {
    use filament_checked::model::temporal::FormulaNodeId;
    use fsl_eval::context::EvalContext;
    use fsl_eval::model_subject::{AtomStop, ModelInstance};
    use fsl_eval::simulation::model::{ModelSimState, PreparedClauseLetters};
    use fsl_eval::temporal::AtomReading;
    use fsl_semantics::model::footprint::{FootprintDerivationError, SymbolicLocation};
    use std::collections::BTreeSet;

    struct Disconnected<'a, 's, 'm>(&'a ClauseLetters<'s, 'm>);

    impl ModelLetters for Disconnected<'_, '_, '_> {
        fn prepared_clause(&self) -> Option<&PreparedClauseLetters<'_, '_>> {
            self.0.prepared_clause()
        }

        fn atom(
            &self,
            _: FormulaNodeId,
            _: &ModelInstance,
            _: &ModelSimState,
            _: &mut EvalContext<'_>,
        ) -> Result<AtomReading, AtomStop> {
            panic!("the old atom path must stay unreachable")
        }

        fn activation(
            &self,
            _: &ModelInstance,
            _: &ModelSimState,
            _: &mut EvalContext<'_>,
        ) -> Result<AtomReading, AtomStop> {
            panic!("the old activation path must stay unreachable")
        }

        fn activation_reads(
            &self,
            ctx: &EvalContext<'_>,
        ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError> {
            self.0.activation_reads(ctx)
        }

        fn reads(
            &self,
            atom: FormulaNodeId,
            ctx: &EvalContext<'_>,
        ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError> {
            self.0.reads(atom, ctx)
        }
    }

    routes("always eventually holds(c.value = 0)", |_, subject, clause, letters, _| {
        let outcome = run(subject, clause, letters).expect("connected TP-4 route");
        let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
            panic!("the value stops rising at three: {outcome:?}");
        };
        assert_eq!(counterexample.prefix.len(), 3);
        assert_eq!(
            counterexample.lasso,
            Some(fsl_replay::Lasso {
                entry: 3,
                terminal_stutter: true,
                terminal_stutter_delay: None,
            })
        );
        let refusal = run(subject, clause, &Disconnected(letters)).expect_err("disconnected TP-4 route");
        assert!(matches!(
            refusal,
            ModelCheckRefusal::Fault(fault)
                if fault.invariant() == "materialized-c4-position-reader-disconnected"
        ));
    });
}

fn routes(
    formula: &str,
    control: impl Fn(
        &fsl_package::CheckedPackage,
        &ModelSubject<'_>,
        &filament_checked::model::temporal::CheckedTemporalClause,
        &ClauseLetters<'_, '_>,
        &OccurrenceKey,
    ),
) {
    let document = counter::document(false);
    let (package, _) = counter::package_with_activated_clause(
        &document,
        counter::CONTRACT,
        "Capture",
        "on origin",
        formula,
    );
    let mut documents = crate::shared_world::ModelDocuments::new(document);
    let initial = vec![documents.start("initial", &[("c", 0)])];
    let source = counter::subject(&package, &documents, initial, &["c"]);
    let system = ModelSystem::new(
        source.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("source subject admits");
    let node = &package.checked().temporal_clauses()[0];
    let claim = fsl_replay::node_occurrence(node);
    let letters = system
        .clause_letters(node, &crate::route::TestRoot::new().exec())
        .expect("source letters");
    control(&package, &source, node.clause(), &letters, &claim);

    let emit = EmitLimits::fixture();
    let emission = fsl_package::emit(&package, &EmitRequest::original(emit)).expect("emission");
    let limits = V2ReadLimits::bounded(1 << 24);
    let read = fsl_package::read_evaluation_emission(
        &package,
        &emission,
        fsl_semantics::library::LibraryName::new(package.checked().package_name())
            .expect("package name"),
        &documents.packages,
        limits,
        emit,
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .expect("strict package read");
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = limits.execution_resources(witness_bounds.cancel());
    let supply = fsl_package::source_supply(&read, witness_bounds, &witness_storage).expect("original source witnesses");
    let bare = supply.bare(&read, witness_bounds, &witness_storage).expect("witnesses join");
    let owner = PackageModelInput::of_bounded(
        &bare,
        &documents.packages,
        source.simulation.limits.normalization,
        witness_bounds,
        &witness_storage,
    )
    .expect("package model input")
    .with_reference_budget(
        std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(witness_bounds, &witness_storage)),
        filament_semantic_value::identity_limits::IdentityLimits {
            input_bytes: 1 << 24,
        },
    );
    let (clause, _) = owner
        .temporal_clause_with_source(&claim, 10_000, fixture_bounds(), fixture_storage())
        .expect("package clause");
    let mut packaged = source;
    packaged.simulation.input = owner.input();
    let system = ModelSystem::new(
        packaged.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("package subject admits");
    let letters = system
        .package_clause_letters_for_use(&clause, &claim, &crate::route::TestRoot::new().exec())
        .expect("package letters");
    control(&package, &packaged, &clause, &letters, &claim);
}

fn run(
    subject: &ModelSubject<'_>,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    letters: &dyn ModelLetters,
) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    check_model(
        ModelCheckRequest {
            subject: ModelSubject {
                simulation: subject.simulation.clone(),
                proof_bounds: subject.proof_bounds.iter().map(FixtureCheckedCopy::fixture_copy).collect(),
            },
            workers: 1,
            temporal_clock_selections: &[],
            item: ModelCheckItem::Clause { clause, letters },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            reductions: Default::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut crate::route::TestRoot::new().exec(),
    )
}

#[test]
#[trace("FR-337-AC-12")]
fn production_capture_lanes_preserve_the_unbounded_capture_denial() {
    routes(
        "capture n: Integer = c.value; always holds(c.value >= n)",
        |_, subject, clause, letters, _| {
            let refusal = run(subject, clause, letters).expect_err("unbounded capture refused");
            assert!(
                matches!(refusal, ModelCheckRefusal::CaptureRead { clause, capture }
                if clause == "Capture" && capture == "n")
            );
            assert_eq!(letters.observations(), 0, "denial precedes any observation");
        },
    );
}

#[test]
#[trace("FR-337-AC-12", "FR-338-AC-27")]
fn production_capture_lanes_decide_and_retain_a_checked_certificate() {
    routes(
        "always holds(c.value >= 0)",
        |_, subject, clause, letters, _| {
            assert!(matches!(
                run(subject, clause, letters).expect("capture-free run"),
                ModelCheckOutcome::Holds { .. }
            ));
        },
    );
    routes(
        "capture n: Int[0, 3] = c.value; always holds(c.value >= n)",
        |package, subject, clause, letters, claim| {
            let outcome = run(subject, clause, letters).expect("bounded capture decides");
            let ModelCheckOutcome::Holds {
                certificate: fsl_replay::ProofCertificate::Closure(certificate),
                ..
            } = outcome
            else {
                panic!("bounded capture retains a closure certificate: {outcome:?}");
            };
            assert!(!certificate.states.is_empty());
            let request = ModelCheckRequest::certificate_request_over(
                |subject| {
                    fsl_replay::checked_subject(&subject.simulation, subject.proof_bounds.iter().map(FixtureCheckedCopy::fixture_copy).collect())
                },
                subject,
                &[],
                &ModelCheckItem::Clause { clause, letters },
                Some(claim),
                Default::default(),
            )
            .expect("checker request names the actual source/package owner");
            let request = crate::model_intake_support::with_model_certificate_provision(
                request,
                package,
                &[],
            );
            assert!(matches!(
                fsl_replay::check_closure(
                    &request,
                    &certificate,
                    &ModelCheckLimits::default(),
                    &mut crate::route::TestRoot::new().exec()
                )
                .expect("independent checker runs"),
                fsl_replay::TemporalCertificateCheck::Accepted
            ));
            for state in &certificate.states {
                let key: serde_json::Value =
                    serde_json::from_slice(state.automaton_state.as_bytes())
                        .expect("canonical automaton key");
                let branches = key[2][1].as_array().expect("safety branches");
                assert!(!branches.is_empty());
                for branch in branches {
                    let obligations = branch[0].as_array().expect("obligations");
                    assert!(!obligations.is_empty());
                    for obligation in obligations {
                        let vector = obligation
                            .as_array()
                            .expect("obligation")
                            .last()
                            .expect("capture vector");
                        assert_eq!(vector[0], "captures");
                        assert_eq!(vector[1].as_array().expect("read captures").len(), 1);
                        assert_eq!(
                            vector[1][0][1],
                            serde_json::json!({"type":"integer","value":"0"})
                        );
                        assert!(vector[2].is_null());
                    }
                }
            }
        },
    );
}
