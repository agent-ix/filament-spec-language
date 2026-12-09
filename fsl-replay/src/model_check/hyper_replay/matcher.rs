// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned match conjunct selection and checked-body execution.

pub(crate) mod step_value;

use crate::certificate::subject::SubjectPackage;
use crate::model_check::finite_hyper_replay::checked_body;
use filament_checked::model::hyper::{CheckedHyperClause, QuantifierKind, StepRead};
use filament_eval::CallFailure;
use filament_exact::{Cancel, Meter};
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::hyper::{
    MatchIncomplete, MatchPart, MatchReading, ParameterBinding, StepLabel, StepMatch,
};
use fsl_eval::simulation::model::{verdict, ClauseEvaluationVerdict, ClauseOutcome};
use ix_trace_rs::implements;

/// Whether `clause` has a `match` conjunct that reads universal variables
/// only, source-checked or read from a package.
pub(crate) fn has_universal_match(clause: &CheckedHyperClause) -> bool {
    !clause.mu_universal().is_empty() || !clause.package_steps().mu_universal().is_empty()
}

/// Whether `clause` has a `match` conjunct that reads an existential
/// variable, source-checked or read from a package.
pub(crate) fn has_existential_match(clause: &CheckedHyperClause) -> bool {
    !clause.mu_existential().is_empty() || !clause.package_steps().mu_existential().is_empty()
}

pub(crate) struct MatchReader<'r, 'p> {
    package: &'r SubjectPackage<'p>,
    clause: &'r CheckedHyperClause,
    cancel: &'r Cancel,
}

impl<'r, 'p> MatchReader<'r, 'p> {
    pub(crate) fn new(
        package: &'r SubjectPackage<'p>,
        clause: &'r CheckedHyperClause,
        cancel: &'r Cancel,
    ) -> Self {
        Self {
            package,
            clause,
            cancel,
        }
    }

    #[implements("FR-487-AC-4", "FR-487-AC-5", "FR-487-AC-11")]
    fn read(
        &self,
        part: MatchPart,
        labels: &[StepLabel<'_>],
        meter: &mut Meter,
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
                let Ok(value) = step_value::slot_value(read, label) else {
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
                meter,
                self.cancel,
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
                        ClauseOutcome::Incomplete(incomplete) => Err(MatchIncomplete {
                            conjunct,
                            incomplete,
                        }),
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
        meter: &mut Meter,
    ) -> Result<MatchReading, MatchIncomplete> {
        self.read(MatchPart::Universal, steps, meter)
    }

    #[implements("FR-487-AC-4", "FR-487-AC-5", "FR-487-AC-11")]
    pub(crate) fn existential(
        &self,
        _instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<MatchReading, MatchIncomplete> {
        self.read(MatchPart::Existential, steps, meter)
    }
}

impl StepMatch for MatchReader<'_, '_> {
    fn universal(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<MatchReading, MatchIncomplete> {
        MatchReader::universal(self, instance, steps, meter)
    }

    fn existential(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<MatchReading, MatchIncomplete> {
        MatchReader::existential(self, instance, steps, meter)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spine::{self, ComposedUnit};
    use filament_exact::LimitKind;
    use ix_trace_rs::trace;

    fn fixture(condition: &str) -> ComposedUnit {
        let packages = fsl_model_intake::package_input([
            crate::reference_codec::reference_fixture::DOMAIN_PACKAGE.as_bytes(),
        ])
        .expect("the original ConfigVersion domain admits");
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
        let clause = unit.package.graph().hyper_clauses()[0].evaluator_view();
        let package = SubjectPackage::Source {
            package: &unit.package,
            read: None,
        };
        let cancel = Cancel::new();
        let reader = MatchReader::new(&package, &clause, &cancel);
        let mut meter =
            Meter::new(crate::AccountingLimits::default().0).with_cancel(cancel.clone());
        assert!(matches!(
            reader
                .universal(&[], &[StepLabel::Stutter, StepLabel::Stutter], &mut meter)
                .expect("the source equality completes"),
            MatchReading::Holds
        ));
        assert!(meter.consumed(LimitKind::WorkUnits) > 0);
        let mut ended =
            Meter::new(crate::AccountingLimits::default().0).with_cancel(cancel.clone());
        assert!(matches!(
            reader
                .universal(&[], &[StepLabel::Ended, StepLabel::Stutter], &mut ended)
                .expect("the ended trace skips its conjunct"),
            MatchReading::Holds
        ));
        assert_eq!(ended.consumed(LimitKind::WorkUnits), 0);
        let mut malformed =
            Meter::new(crate::AccountingLimits::default().0).with_cancel(cancel.clone());
        assert!(matches!(
            reader
                .universal(&[], &[StepLabel::Stutter], &mut malformed)
                .expect("the label arity fault is typed"),
            MatchReading::Fault(fault)
                if fault == InternalFault::new(
                    "S6a",
                    "step-predicate-reads-one-label-per-trace"
                )
        ));
        assert_eq!(malformed.consumed(LimitKind::WorkUnits), 0);
    }

    #[test]
    #[trace("FR-487-AC-4", "FR-487-AC-5")]
    fn own_match_short_circuits_and_retains_the_original_expression_meter() {
        let labels = [StepLabel::Stutter, StepLabel::Stutter];
        let mut prefix_work = None;
        for condition in [
            "a.step.op != b.step.op",
            "a.step.op != b.step.op and a.step.op = b.step.op",
        ] {
            let unit = fixture(condition);
            let clause = unit.package.graph().hyper_clauses()[0].evaluator_view();
            let package = SubjectPackage::Source {
                package: &unit.package,
                read: None,
            };
            let cancel = Cancel::new();
            let reader = MatchReader::new(&package, &clause, &cancel);
            let mut meter =
                Meter::new(crate::AccountingLimits::default().0).with_cancel(cancel.clone());
            assert!(matches!(
                reader
                    .universal(&[], &labels, &mut meter)
                    .expect("inequality completes"),
                MatchReading::Fails
            ));
            let spent = meter.consumed(LimitKind::WorkUnits);
            assert!(spent > 0);
            if let Some(prefix) = prefix_work {
                assert_eq!(spent, prefix);
            } else {
                prefix_work = Some(spent);
            }
            let mut limits = crate::AccountingLimits::default().0;
            limits.work_units = 0;
            let mut exhausted = Meter::new(limits).with_cancel(cancel.clone());
            let stopped = reader
                .universal(&[], &labels, &mut exhausted)
                .expect_err("the caller's empty work budget stops the first conjunct");
            assert_eq!(stopped.conjunct, 0);
        }
    }

    #[test]
    #[trace("FR-487-AC-4")]
    fn own_package_match_evaluates_its_conjunct_and_refuses_malformed_label_arity() {
        let unit = fixture("a.step.op = b.step.op");
        let clause = unit.package.graph().hyper_clauses()[0].evaluator_view();
        let packages = fsl_model_intake::package_input([
            crate::reference_codec::reference_fixture::DOMAIN_PACKAGE.as_bytes(),
        ])
        .expect("the original domain admits");
        let read_limits =
            fsl_package::V2ReadLimits::bounded(16_777_216).with_artifact_bytes(1_048_576);
        let mut joins = read_limits.native_join_budget();
        let evidence =
            fsl_package::checked_package_evidence(&packages, &std::collections::BTreeMap::new())
                .expect("the actual domain supplies admission evidence");
        let admitted = fsl_package::admit_checked_package_with_catalog(
            unit.emitted.bytes(),
            &evidence,
            &fsl_semantics::library::bundle::DefinitionCatalog::default(),
            read_limits,
            &mut joins,
        )
        .expect("the genuine emission admits");
        let identities = unit
            .emitted_unit
            .emission()
            .identity_rows(&admitted, &mut joins)
            .expect("the emission identity rows join");
        let equality = unit
            .emitted_unit
            .emission()
            .equality_witness(&admitted, &mut joins)
            .expect("the emission equality witness joins");
        let bare = fsl_package::BarePackage::new(&admitted)
            .with_canonical_bytes(unit.emitted.bytes())
            .with_supply(
                fsl_package::BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &mut joins,
            )
            .expect("the actual package supplies admit");
        let input = fsl_eval::simulation::model::PackageModelInput::of(
            &bare,
            &packages,
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        )
        .expect("the original package metadata admits");
        let package_clause = input
            .hyper_clause(
                clause.occurrence().expect("the claim has an occurrence"),
                10_000,
            )
            .expect("the package reader reads the match conjunct");
        assert_eq!(package_clause.package_steps().mu_universal().len(), 1);
        let cancel = Cancel::new();
        let package = SubjectPackage::Package(&input);
        let reader = MatchReader::new(&package, &package_clause, &cancel);
        // A malformed label arity is refused before any expression charge.
        let mut malformed =
            Meter::new(crate::AccountingLimits::default().0).with_cancel(cancel.clone());
        assert!(matches!(
            reader
                .universal(&[], &[], &mut malformed)
                .expect("the arity refusal is a reading"),
            MatchReading::Fault(fault)
                if fault == InternalFault::new(
                    "S6a",
                    "step-predicate-reads-one-label-per-trace"
                )
        ));
        assert_eq!(malformed.consumed(LimitKind::WorkUnits), 0);
        // The package conjunct evaluates over the labels as the source
        // conjunct does over the same clause.
        let labels = [StepLabel::Stutter, StepLabel::Stutter];
        let source = SubjectPackage::Source {
            package: &unit.package,
            read: None,
        };
        let source_reader = MatchReader::new(&source, &clause, &cancel);
        let mut source_meter =
            Meter::new(crate::AccountingLimits::default().0).with_cancel(cancel.clone());
        let expected = source_reader
            .universal(&[], &labels, &mut source_meter)
            .expect("the source conjunct completes");
        assert!(matches!(expected, MatchReading::Holds));
        let mut meter =
            Meter::new(crate::AccountingLimits::default().0).with_cancel(cancel.clone());
        assert!(matches!(
            reader
                .universal(&[], &labels, &mut meter)
                .expect("the package conjunct completes"),
            MatchReading::Holds
        ));
        assert!(meter.consumed(LimitKind::WorkUnits) > 0);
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
            let mut source_meter =
                Meter::new(crate::AccountingLimits::default().0).with_cancel(cancel.clone());
            let mut package_meter =
                Meter::new(crate::AccountingLimits::default().0).with_cancel(cancel.clone());
            let source_reading = source_reader
                .universal(&[], &labels, &mut source_meter)
                .expect("the source conjunct completes");
            match (source_reading, holds) {
                (MatchReading::Holds, true) | (MatchReading::Fails, false) => {}
                (reading, _) => panic!("source conjunct returned {reading:?}"),
            }
            let package_reading = reader
                .universal(&[], &labels, &mut package_meter)
                .expect("the package conjunct completes");
            match (package_reading, holds) {
                (MatchReading::Holds, true) | (MatchReading::Fails, false) => {}
                (reading, _) => panic!("package conjunct returned {reading:?}"),
            }
        }
    }
}
