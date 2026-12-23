// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned match conjunct selection and checked-body execution.

pub(crate) mod step_value;

use crate::certificate::subject::SubjectPackage;
use crate::model_check::finite_hyper_replay::checked_body;
use filament_checked::model::hyper::{CheckedHyperClause, QuantifierKind, StepRead};
use filament_eval::CallFailure;
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::context::EvalContext;
use fsl_eval::hyper::{
    MatchIncomplete, MatchPart, MatchReading, ParameterBinding, StepLabel, StepMatch,
};
use fsl_eval::simulation::model::{verdict, ClauseEvaluationVerdict, ClauseOutcome};
use fsl_eval::value::stop::from_stop as outcome_from_stop;
use ix_trace_rs::implements;

pub(crate) struct MatchReader<'r, 'p> {
    package: &'r SubjectPackage<'p>,
    clause: &'r CheckedHyperClause,
}

impl<'r, 'p> MatchReader<'r, 'p> {
    pub(crate) fn new(package: &'r SubjectPackage<'p>, clause: &'r CheckedHyperClause) -> Self {
        Self { package, clause }
    }

    #[implements("FR-487-AC-4", "FR-487-AC-5", "FR-487-AC-11")]
    fn read(
        &self,
        part: MatchPart,
        labels: &[StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, MatchIncomplete> {
        // A clause holds its conjuncts either source-checked or read from a
        // package, never both: each is evaluated by its own index.
        let steps = self.clause.package_steps();
        let (checked, packaged, expected) = match part {
            MatchPart::Universal => (
                self.clause.mu_universal(),
                steps.mu_universal(),
                self.clause
                    .quantifiers()
                    .iter()
                    .filter(|q| q.kind() == QuantifierKind::Forall)
                    .count(),
            ),
            MatchPart::Existential => (
                self.clause.mu_existential(),
                steps.mu_existential(),
                self.clause.quantifiers().len(),
            ),
        };
        let conjuncts: Vec<&[String]> = checked
            .iter()
            .map(|predicate| predicate.variables())
            .chain(packaged.iter().map(|predicate| predicate.variables()))
            .collect();
        let ended: Vec<_> = self
            .clause
            .quantifiers()
            .iter()
            .zip(labels)
            .filter(|(_, label)| matches!(label, StepLabel::Ended))
            .map(|(q, _)| q.variable())
            .collect();
        for (conjunct, variables) in conjuncts.iter().enumerate() {
            if variables
                .iter()
                .any(|variable| ended.contains(&variable.as_str()))
            {
                continue;
            }
            if labels.len() != expected {
                return Ok(MatchReading::Fault(InternalFault::new(
                    "S6a",
                    "step-predicate-reads-one-label-per-trace",
                )));
            }
            // A package holds its conjuncts in the package form; a source holds
            // them source-checked. Each reads its labels through its own slots.
            let predicate = checked.get(conjunct);
            let slots: &[StepRead] = if matches!(self.package, SubjectPackage::Package(_)) {
                match packaged.get(conjunct) {
                    Some(packaged) => packaged.slots(),
                    None => {
                        return Ok(MatchReading::Fault(InternalFault::new(
                            "S6a",
                            "step-predicate-conjunct-in-range",
                        )))
                    }
                }
            } else {
                match predicate {
                    Some(predicate) => predicate.slots(),
                    None => {
                        return Ok(MatchReading::Fault(InternalFault::new(
                            "S6a",
                            "step-predicate-conjunct-in-range",
                        )))
                    }
                }
            };
            let mut arguments = Vec::with_capacity(slots.len());
            for read in slots {
                let trace = match read {
                    StepRead::Operation { trace } | StepRead::Receiver { trace, .. } => trace,
                    StepRead::Argument(argument) => argument.trace(),
                    StepRead::Stutter => {
                        return Ok(MatchReading::Fault(InternalFault::new(
                            "S6a",
                            "step-predicate-slot-is-a-read",
                        )))
                    }
                };
                let Some(label) = self
                    .clause
                    .quantifiers()
                    .iter()
                    .position(|q| q.variable() == trace)
                    .and_then(|index| labels.get(index))
                else {
                    return Ok(MatchReading::Fault(InternalFault::new(
                        "S6a",
                        "step-predicate-label-of-a-trace",
                    )));
                };
                let decoded = match step_value::slot_value(read, label, ctx.bounds(), ctx.builder())
                {
                    Ok(decoded) => decoded,
                    Err(stop) => match ctx.portable_stop(stop, None) {
                        Ok(stop) => {
                            return Err(MatchIncomplete {
                                conjunct,
                                stop: *stop,
                            })
                        }
                        Err(fsl_foundation::stop_record::NotAStop(stop)) => {
                            return Ok(MatchReading::Refused {
                                conjunct,
                                outcome: match outcome_from_stop::<()>(Err(stop)) {
                                    filament_exact::Outcome::Stopped(
                                        filament_exact::Stop::Semantic(
                                            filament_exact::SemanticStop::Undefined(undefined),
                                        ),
                                    ) => ClauseOutcome::KernelUndefined(undefined),
                                    filament_exact::Outcome::Stopped(
                                        filament_exact::Stop::Semantic(
                                            filament_exact::SemanticStop::Refused(refusal),
                                        ),
                                    ) => ClauseOutcome::KernelRefused(refusal),
                                    filament_exact::Outcome::Stopped(
                                        filament_exact::Stop::Physical(
                                            filament_exact::PhysicalStop::Allocation {
                                                requested_bytes,
                                            },
                                        ),
                                    ) => ClauseOutcome::Allocation {
                                        requested: requested_bytes,
                                        location: None,
                                    },
                                    filament_exact::Outcome::Stopped(_) => {
                                        return Ok(MatchReading::Fault(InternalFault::new(
                                            "hyper-match",
                                            "a-non-stop-is-not-classified",
                                        )))
                                    }
                                    filament_exact::Outcome::Completed(()) => unreachable!(),
                                },
                            });
                        }
                    },
                };
                let Some(value) = decoded else {
                    return Ok(MatchReading::Fault(InternalFault::new(
                        "S6a",
                        "step-label-decodes-at-its-type",
                    )));
                };
                arguments.push(value);
            }
            let evaluation = match checked_body::evaluate_hyper_match_condition(
                self.package,
                self.clause,
                part,
                conjunct,
                arguments,
                ctx.exec_mut(),
            ) {
                Ok(evaluation) => evaluation,
                Err(CallFailure::Fault(fault)) => return Ok(MatchReading::Fault(fault)),
                Err(_) => {
                    return Ok(MatchReading::Fault(InternalFault::new(
                        "hyper-match",
                        "a-conjunct-evaluates",
                    )))
                }
            };
            // A source conjunct is located by its checked condition; a package
            // conjunct has none, so it is located where the evaluation stopped.
            let location = match predicate {
                Some(predicate) => Some(predicate.condition().0.root().location()),
                None => evaluation.location.as_ref(),
            };
            match verdict(evaluation.outcome, location) {
                ClauseEvaluationVerdict::True => {}
                ClauseEvaluationVerdict::False => return Ok(MatchReading::Fails),
                ClauseEvaluationVerdict::Undecided(outcome) => {
                    if let Some(cause) = outcome.undefined_cause() {
                        return Ok(MatchReading::Undefined { conjunct, cause });
                    }
                    return match outcome {
                        ClauseOutcome::KernelStopped(stop) => {
                            Err(MatchIncomplete { conjunct, stop })
                        }
                        outcome => Ok(MatchReading::Refused { conjunct, outcome }),
                    };
                }
            }
        }
        Ok(MatchReading::Holds)
    }

    #[implements("FR-487-AC-4", "FR-487-AC-5", "FR-487-AC-11")]
    pub(crate) fn universal(
        &self,
        _instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, MatchIncomplete> {
        self.read(MatchPart::Universal, steps, ctx)
    }

    #[implements("FR-487-AC-4", "FR-487-AC-5", "FR-487-AC-11")]
    pub(crate) fn existential(
        &self,
        _instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, MatchIncomplete> {
        self.read(MatchPart::Existential, steps, ctx)
    }
}

impl StepMatch for MatchReader<'_, '_> {
    fn universal(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, MatchIncomplete> {
        MatchReader::universal(self, instance, steps, ctx)
    }

    fn existential(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, MatchIncomplete> {
        MatchReader::existential(self, instance, steps, ctx)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spine::{self, ComposedUnit};
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    fn packages() -> fsl_semantics::model::intake::ModelPackageInput {
        let fixture = FixtureContext::new();
        fsl_model_intake::package_input(
            [crate::reference_fixture::DOMAIN_PACKAGE.as_bytes()],
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the original ConfigVersion domain admits")
    }

    fn fixture(condition: &str) -> ComposedUnit {
        let packages = packages();
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             model Config = \"example/config-version\";\n\
             hyper Reads using inf over behaviours (v: Config::ConfigVersion) \
             forall trace a of Config forall trace b of Config \
             match {{ {condition} }} \
             {{ always holds(v.versionNumber @ a = v.versionNumber @ b) }}\n"
        );
        spine::compose(
            crate::SourceIdentity::new("checker-match", "match-reader"),
            "match-reader.native",
            source.as_bytes(),
            &packages,
            &spine::DependencyInput::default(),
            spine::SpineLimits::default(),
        )
        .expect("the genuine checked match clause compiles and emits")
    }

    #[test]
    #[trace("FR-487-AC-4")]
    fn own_match_reads_real_checked_conjuncts_and_skips_ended_traces() {
        let unit = fixture("a.step.op = b.step.op");
        let clause = &unit.package.checked().hyper_clauses()[0];
        let package = SubjectPackage::Source {
            package: &unit.package,
            read: None,
        };
        let root = crate::exec_fixture::Root::new();
        let mut ctx = root.ctx();
        let reader = MatchReader::new(&package, clause);
        assert!(matches!(
            reader
                .universal(&[], &[StepLabel::Stutter, StepLabel::Stutter], &mut ctx)
                .expect("the source equality completes"),
            MatchReading::Holds
        ));
        assert!(matches!(
            reader
                .universal(&[], &[StepLabel::Ended, StepLabel::Stutter], &mut ctx)
                .expect("the ended trace skips its conjunct"),
            MatchReading::Holds
        ));
        assert!(matches!(
            reader
                .universal(&[], &[StepLabel::Stutter], &mut ctx)
                .expect("the label arity fault is typed"),
            MatchReading::Fault(fault)
                if fault == InternalFault::new(
                    "S6a",
                    "step-predicate-reads-one-label-per-trace"
                )
        ));
    }

    #[test]
    #[trace("FR-487-AC-4", "FR-487-AC-5")]
    fn own_match_fails_on_the_first_conjunct_alone_or_followed_by_another() {
        let labels = [StepLabel::Stutter, StepLabel::Stutter];
        for condition in [
            "a.step.op != b.step.op",
            "a.step.op != b.step.op and a.step.op = b.step.op",
        ] {
            let unit = fixture(condition);
            let clause = &unit.package.checked().hyper_clauses()[0];
            let package = SubjectPackage::Source {
                package: &unit.package,
                read: None,
            };
            let root = crate::exec_fixture::Root::new();
            let mut ctx = root.ctx();
            let reader = MatchReader::new(&package, clause);
            assert!(matches!(
                reader
                    .universal(&[], &labels, &mut ctx)
                    .expect("inequality completes"),
                MatchReading::Fails
            ));
        }
    }

    #[test]
    #[trace("FR-487-AC-4")]
    fn own_package_match_evaluates_its_conjunct_and_refuses_malformed_label_arity() {
        let unit = fixture("a.step.op = b.step.op");
        let clause = &unit.package.checked().hyper_clauses()[0];
        let packages = packages();
        let read_limits =
            fsl_package_base::V2ReadLimits::bounded(16_777_216).with_artifact_bytes(1_048_576);
        let fixture = FixtureContext::new();
        let evidence = fsl_package_read::internal::package_admission::checked_package_evidence(
            &packages,
            &std::collections::BTreeMap::new(),
        )
        .expect("the actual domain supplies admission evidence");
        let admitted =
            fsl_package_read::internal::package_admission::admit_checked_package_with_catalog(
                unit.emitted.bytes(),
                &evidence,
                &fsl_semantics::library::bundle::DefinitionCatalog::default(),
                read_limits,
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("the genuine emission admits");
        let identities = fsl_package_read::source_read::identity_rows(
            unit.emitted_unit.emission(),
            &admitted,
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the emission identity rows join");
        let equality = fsl_package_read::source_read::equality_witness(
            unit.emitted_unit.emission(),
            &admitted,
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the emission equality witness joins");
        let bare = fsl_package_read::bare::BarePackage::new(&admitted)
            .with_canonical_bytes(unit.emitted.bytes())
            .with_supply(
                fsl_package_read::bare::BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("the actual package supplies admit");
        let input = fsl_eval::simulation::model::PackageModelInput::of_bounded(
            &bare,
            &packages,
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the original package metadata admits");
        let package_clause = input
            .hyper_clause(
                clause.occurrence().expect("the claim has an occurrence"),
                10_000,
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("the package reader reads the match conjunct");
        assert_eq!(package_clause.package_steps().mu_universal().len(), 1);
        let root = crate::exec_fixture::Root::new();
        let mut ctx = root.ctx();
        let package = SubjectPackage::Package(&input);
        let reader = MatchReader::new(&package, &package_clause);
        // A malformed label arity is refused before any expression is evaluated.
        assert!(matches!(
            reader
                .universal(&[], &[], &mut ctx)
                .expect("the arity refusal is a reading"),
            MatchReading::Fault(fault)
                if fault == InternalFault::new(
                    "S6a",
                    "step-predicate-reads-one-label-per-trace"
                )
        ));
        // The package conjunct evaluates over the labels as the source
        // conjunct does over the same clause.
        let labels = [StepLabel::Stutter, StepLabel::Stutter];
        let source = SubjectPackage::Source {
            package: &unit.package,
            read: None,
        };
        let source_reader = MatchReader::new(&source, clause);
        let expected = source_reader
            .universal(&[], &labels, &mut ctx)
            .expect("the source conjunct completes");
        assert!(matches!(expected, MatchReading::Holds));
        assert!(matches!(
            reader
                .universal(&[], &labels, &mut ctx)
                .expect("the package conjunct completes"),
            MatchReading::Holds
        ));
        // Differing operation labels must fail the equality on both routes,
        // so a package evaluator that holds whatever it is given is caught.
        let operation = |text: &str| {
            filament_semantic_value::model_transition::ModelTransition::new(
                text.to_owned(),
                None,
                Vec::new(),
                filament_canonical::Limits::new(1 << 16),
            )
            .expect("a canonical operation identity")
        };
        let (inc, dec) = (operation("\"inc\""), operation("\"dec\""));
        for (first, second, holds) in [(&inc, &dec, false), (&inc, &inc, true)] {
            let labels = [StepLabel::Operation(first), StepLabel::Operation(second)];
            let source_reading = source_reader
                .universal(&[], &labels, &mut ctx)
                .expect("the source conjunct completes");
            match (source_reading, holds) {
                (MatchReading::Holds, true) | (MatchReading::Fails, false) => {}
                (reading, _) => panic!("source conjunct returned {reading:?}"),
            }
            let package_reading = reader
                .universal(&[], &labels, &mut ctx)
                .expect("the package conjunct completes");
            match (package_reading, holds) {
                (MatchReading::Holds, true) | (MatchReading::Fails, false) => {}
                (reading, _) => panic!("package conjunct returned {reading:?}"),
            }
        }
    }
}
