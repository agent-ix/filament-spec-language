// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-local view of the base certificate transport.

use filament_checked::model::temporal::CheckedTemporalClauseNode as TemporalClauseNode;
use filament_exact::{Cancel, CancelCause, Rational, ScalarLimits};
use fsl_eval::simulation::model::{
    ClauseOutcome, ExpansionLimits, ModelCheckInput, ModelSimState, ModelSimulationRequest,
    ModelSystem, SharedClauseOutcome,
};
use fsl_eval::simulation::{ExpansionLimit, ExpansionStop};
use fsl_foundation::budget::Budget;
use fsl_foundation::setting::Setting;
use fsl_package::CheckedPackage;
use fsl_semantics::check::CheckedSynthesis;

use crate::plan_certificate_transport::{CertificateObjective, PlanCertificateTransport};

use super::types::{
    ObjectiveKind, PlanLengths, PlanLimit, PlanRules, PlanScenario, PlanSearchLimits, PlanStep,
    RetainedPlanSemanticIncomplete, RuleStop,
};

/// Checked model binding evidence from which the checker constructs its own
/// model reader. This carries input documents and limits, never a producer
/// `ModelSystem` or a decision made by one.
pub struct PlanCertificateBinding<'a> {
    /// The admitted model package inputs.
    pub packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    /// Model normalization limits selected for the checked run.
    pub normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
    /// The admitted observation documents.
    pub snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
    /// Initial document references in the subject binding.
    pub initial: Vec<fsl_semantics::model::observation::DocumentRef>,
    /// Finite key sets for selected populations.
    pub universes: Vec<fsl_eval::simulation::model::PopulationUniverse>,
    /// Native expansion bound in force for the bound model input.
    pub expansion: ExpansionLimits,
    /// Observation admission limits.
    pub observation: fsl_semantics::model::observation::ObservationLimits,
    /// Package emission limit for model evaluation.
    pub emit: fsl_package_base::EmitLimits,
}

/// A rule the independent checker evaluates for each plan certificate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlanCertificateRule {
    /// A re-derived step or closure record is absent or inconsistent.
    Closure,
    /// A potential does not decrease by at least the step cost.
    Descent,
    /// A goal entry does not satisfy the potential bound.
    Goal,
    /// The initial entry or potential does not match the checked model.
    Initial,
    /// A checked goal has an objective better than the reported plan.
    Improvement,
    /// A closure certificate reaches no goal when one is required.
    GoalFree,
}

/// The independent checker's verdict for a plan certificate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PlanCertificateOutcome {
    /// The checker independently verified the certificate.
    Accepted,
    /// The first failed rule and entry in the certificate.
    Rejected {
        /// The first rule the certificate failed.
        rule: PlanCertificateRule,
        /// The certificate entry where the rule failed.
        entry: usize,
    },
}

/// The native failures encountered while independently re-deriving a plan.
#[derive(Debug)]
pub enum PlanCertificateCheckFailure {
    /// The model system could not expand the requested native state.
    Expansion(ExpansionStop),
    /// A native clause failed during model transition derivation.
    NativeEvaluation(Box<ClauseOutcome>),
    /// A retained native clause failed during stochastic derivation.
    RetainedNativeEvaluation(SharedClauseOutcome),
    /// The checked package could not be read by the checker.
    CheckerInput(String),
}

/// A stopped certificate check, kept independent of engine result payloads.
#[derive(Debug)]
pub enum PlanCertificateCheckStop {
    /// Native model evaluation failed.
    NativeFailure(Box<PlanCertificateCheckFailure>),
    /// A named counter reached its bound.
    LimitReached {
        /// The counter name.
        limit: &'static str,
        /// The active bound.
        value: u64,
        /// The setting name for the bound.
        setting: String,
    },
    /// A caller or request deadline cancelled checking.
    Cancelled(CancelCause),
    /// A contract clause was undefined at this state.
    ContractUndefined {
        /// The clause name.
        clause: String,
        /// The canonical model state.
        state: Vec<u8>,
    },
    /// An invariant was undetermined at this state.
    InvariantUndetermined {
        /// The invariant name.
        invariant: String,
        /// The canonical model state.
        state: Vec<u8>,
    },
    /// A semantic family could not complete the requested evaluation.
    FamilySemanticIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The original native clause outcome retaining its source authority.
    RetainedFamilySemanticIncomplete(SharedClauseOutcome),
}

/// All admitted inputs for one independent certificate check.
pub struct PlanCertificateCheckRequest<'a> {
    /// The checked model package whose plan is being verified.
    pub package: &'a CheckedPackage,
    /// The checked synthesis declaration whose certificate is being verified.
    pub synthesis: &'a CheckedSynthesis,
    /// Evidence and limits needed to construct the checker's own model reader.
    pub binding: &'a PlanCertificateBinding<'a>,
    /// The checked policy clauses, in the request's order.
    pub policies: Vec<&'a TemporalClauseNode>,
    /// Scalar limits selected for checker-owned model evaluation.
    pub scalar_limits: ScalarLimits,
    /// The data-only certificate supplied as evidence to the checker.
    pub transport: PlanCertificateTransport,
    /// Search budget available to certificate re-derivation.
    pub budget: Budget,
    /// Cancellation handle for checker-owned evaluation.
    pub cancel: &'a Cancel,
    /// Reported objective value, or `None` when checking infeasibility.
    pub plan_value: Option<&'a Rational>,
}

pub(super) type CertificateRule = PlanCertificateRule;
pub(super) type CertificateOutcome = PlanCertificateOutcome;
pub(super) type PlanSearchError = PlanCertificateCheckFailure;
pub(super) type PlanStopCause = PlanCertificateCheckStop;

pub(super) enum Stop {
    Cause(PlanStopCause),
    Error(PlanSearchError),
}

pub(super) enum Admission {
    Admitted,
    Violated,
    Undetermined(String),
}

pub(super) fn limit_reached(limit: PlanLimit, value: u64) -> PlanStopCause {
    PlanStopCause::LimitReached {
        limit: limit.member(),
        value,
        setting: limit.setting().to_owned(),
    }
}

pub(super) fn native_failure(failure: PlanSearchError) -> PlanStopCause {
    PlanStopCause::NativeFailure(Box::new(failure))
}

pub(super) fn stop_cause(stop: RuleStop) -> PlanStopCause {
    match stop {
        RuleStop::NativeConstruction(stop) => native_failure(PlanSearchError::Expansion(stop)),
        RuleStop::Accounting { counter, value } => PlanStopCause::LimitReached {
            limit: counter,
            value,
            setting: format!("accounting.{counter}"),
        },
        RuleStop::IdentityLimit { value } => PlanStopCause::LimitReached {
            limit: "input_bytes",
            value,
            setting: Setting::IdentityInputBytes.name().to_owned(),
        },
        RuleStop::Cancelled(cause) => PlanStopCause::Cancelled(cause),
        RuleStop::FamilyIncomplete(cause) => PlanStopCause::FamilySemanticIncomplete(cause),
    }
}

pub(super) fn expansion_stop(stop: ExpansionStop, system: &ModelSystem<'_>) -> Stop {
    match stop.limit {
        Some(ExpansionLimit::EvaluationMeter(kind)) => {
            let counter = kind.as_str();
            let limits = system.meter_limits();
            let value = match kind {
                filament_exact::LimitKind::IntegerBits => limits.integer_bits,
                filament_exact::LimitKind::DecimalDigits => limits.decimal_digits,
                filament_exact::LimitKind::ScaleExpansion => limits.scale_expansion,
                filament_exact::LimitKind::TextInputBytes => limits.text_input_bytes,
                filament_exact::LimitKind::TextScalars => limits.text_scalars,
                filament_exact::LimitKind::NormalizedScalars => limits.normalized_scalars,
                filament_exact::LimitKind::UnitEdges => limits.unit_edges,
                filament_exact::LimitKind::ValueOccurrences => limits.value_occurrences,
                filament_exact::LimitKind::WorkUnits => limits.work_units,
                filament_exact::LimitKind::ResultUnits => limits.result_units,
                filament_exact::LimitKind::ProjectionBytes => limits.projection_bytes,
                filament_exact::LimitKind::LiveOccurrences => u64::MAX,
            };
            Stop::Cause(PlanStopCause::LimitReached {
                limit: counter,
                value,
                setting: format!("accounting.{counter}"),
            })
        }
        Some(ExpansionLimit::MaxCandidates) | None => Stop::Error(PlanSearchError::Expansion(stop)),
    }
}

impl From<RuleStop> for Stop {
    fn from(stop: RuleStop) -> Self {
        Self::Cause(stop_cause(stop))
    }
}

pub(super) fn retained_family_incomplete_stop(
    outcome: SharedClauseOutcome,
) -> Result<PlanStopCause, SharedClauseOutcome> {
    RetainedPlanSemanticIncomplete::new(outcome)
        .map(|retained| PlanStopCause::RetainedFamilySemanticIncomplete(retained.into_source()))
}

pub(super) fn admission(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
) -> Result<Admission, ExpansionStop> {
    let mut undetermined = None;
    for finding in system.invariant_findings_at(state)? {
        match finding {
            fsl_eval::simulation::model::ModelFinding::InvariantUndetermined {
                clause,
                evaluation,
                ..
            } => {
                if system.shares_evaluation_meter() {
                    if let ClauseOutcome::Incomplete(incomplete) = evaluation.as_ref() {
                        return Err(ExpansionStop {
                            allocation_requested: None,
                            cause: filament_semantic_value::catalog::CatalogCode::new(
                                "resource_exhausted",
                                "insufficient-next-charge",
                            ),
                            limit: Some(ExpansionLimit::EvaluationMeter(incomplete.limit_kind)),
                        });
                    }
                }
                undetermined.get_or_insert(clause);
            }
            _ => return Ok(Admission::Violated),
        }
    }
    Ok(undetermined.map_or(Admission::Admitted, Admission::Undetermined))
}

/// Checker-local identity reconstructed from the data-only certificate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct NodeKey {
    pub(super) state: Vec<u8>,
    pub(super) monitors: Vec<Vec<u8>>,
    pub(super) depth: u64,
    pub(super) accumulated: Option<Rational>,
    pub(super) prefix: Option<usize>,
}

/// One checker-local certificate entry.
#[derive(Clone, Debug)]
pub(super) struct Entry {
    pub(super) key: NodeKey,
    pub(super) state: ModelSimState,
    pub(super) scenarios: Vec<PlanScenario>,
    pub(super) monitors: Vec<Vec<u8>>,
    pub(super) parent: Option<(usize, PlanStep)>,
    pub(super) value: Option<Rational>,
    pub(super) successors: Vec<(PlanStep, usize)>,
}

/// Checker-local certificate reconstructed from its base representation.
#[derive(Clone, Debug)]
pub(super) struct Certificate {
    pub(super) kind: Kind,
    pub(super) objective: ObjectiveKind,
    pub(super) merges: bool,
    pub(super) entries: Vec<Entry>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Kind {
    Potential,
    Closure,
}

impl Certificate {
    /// Rebuild checker-owned data without importing planner-owned types.
    pub(super) fn from_transport(transport: PlanCertificateTransport) -> Self {
        use crate::plan_certificate_transport::CertificateKind as TransportKind;

        let PlanCertificateTransport {
            kind,
            objective,
            merges,
            entries,
            ..
        } = transport;

        Self {
            kind: match kind {
                TransportKind::Potential => Kind::Potential,
                TransportKind::Closure => Kind::Closure,
            },
            objective: match objective {
                CertificateObjective::StepSum => ObjectiveKind::StepSum,
                CertificateObjective::General => ObjectiveKind::General,
            },
            merges,
            entries: entries
                .into_iter()
                .map(|entry| Entry {
                    key: NodeKey {
                        state: entry.key.state,
                        monitors: entry.key.monitors,
                        depth: entry.key.depth,
                        accumulated: entry.key.accumulated,
                        prefix: entry.key.prefix,
                    },
                    state: entry.state,
                    scenarios: entry
                        .scenarios
                        .into_iter()
                        .map(|scenario| PlanScenario {
                            outcomes: scenario
                                .outcomes
                                .into_iter()
                                .map(|outcome| super::types::PlanOutcome {
                                    state: outcome.state,
                                    probability: outcome.probability,
                                    monitors: outcome.monitors,
                                })
                                .collect(),
                        })
                        .collect(),
                    monitors: entry.monitors,
                    parent: entry
                        .parent
                        .map(|(parent, step)| (parent, PlanStep::from_certificate_step(step))),
                    value: entry.value,
                    successors: entry
                        .successors
                        .into_iter()
                        .map(|(step, target)| (PlanStep::from_certificate_step(step), target))
                        .collect(),
                })
                .collect(),
        }
    }
}

/// Construct the checker-owned reader and verify a data-only certificate.
pub fn check_plan_certificate(
    request: PlanCertificateCheckRequest<'_>,
) -> Result<PlanCertificateOutcome, PlanCertificateCheckStop> {
    let PlanCertificateCheckRequest {
        package,
        synthesis,
        binding,
        policies,
        scalar_limits,
        transport,
        budget,
        cancel,
        plan_value,
    } = request;
    let model = synthesis
        .grammar_model()
        .and_then(|alias| package.checked().model_package_identity(alias))
        .ok_or_else(|| {
            native_failure(PlanSearchError::CheckerInput(
                "checked plan has no admitted model".to_owned(),
            ))
        })?;
    let request = ModelSimulationRequest {
        input: ModelCheckInput::source(package),
        packages: binding.packages,
        normalization: binding.normalization,
        snapshots: binding.snapshots,
        initial: binding.initial.clone(),
        universes: binding.universes.clone(),
        observation: binding.observation,
        expansion: binding.expansion,
        meter: scalar_limits,
        emit: binding.emit,
    };
    let system = ModelSystem::over_model(request, model).map_err(|failure| {
        native_failure(PlanSearchError::CheckerInput(format!(
            "checker model admission failed: {failure}"
        )))
    })?;
    system.cancel_plan_with(cancel);
    let mut rules =
        super::reader::CheckedPlanReader::new(package, synthesis, &system, policies, scalar_limits)
            .map_err(|error| native_failure(PlanSearchError::CheckerInput(error.to_string())))?;
    check_with_rules(&system, &mut rules, transport, budget, cancel, plan_value)
}

/// Check the base transport through a checker-owned rule implementation.
/// The production entry supplies the checked-package reader; checker tests
/// supply local rule doubles against the same transport and algorithm.
fn check_with_rules<R: PlanRules>(
    system: &ModelSystem<'_>,
    rules: &mut R,
    transport: PlanCertificateTransport,
    budget: Budget,
    cancel: &Cancel,
    plan_value: Option<&Rational>,
) -> Result<PlanCertificateOutcome, PlanCertificateCheckStop> {
    let Some(lengths) = PlanLengths::new(transport.config.min_length, transport.config.max_length)
    else {
        return Err(native_failure(PlanSearchError::CheckerInput(
            "plan certificate has an invalid length domain".to_owned(),
        )));
    };
    if transport.config.max_state_key_bytes == 0 || transport.config.max_check_work == 0 {
        return Err(native_failure(PlanSearchError::CheckerInput(
            "plan certificate limits must be positive".to_owned(),
        )));
    }
    if transport.entries.iter().any(|entry| {
        entry
            .parent
            .as_ref()
            .is_some_and(|(parent, _)| *parent >= transport.entries.len())
            || entry
                .successors
                .iter()
                .any(|(_, target)| *target >= transport.entries.len())
    }) {
        return Err(native_failure(PlanSearchError::CheckerInput(
            "plan certificate contains an out-of-range entry index".to_owned(),
        )));
    }
    let max_state_key_bytes = std::num::NonZeroU64::new(transport.config.max_state_key_bytes)
        .ok_or_else(|| {
            native_failure(PlanSearchError::CheckerInput(
                "plan certificate limits must be positive".to_owned(),
            ))
        })?;
    let max_check_work =
        std::num::NonZeroU64::new(transport.config.max_check_work).ok_or_else(|| {
            native_failure(PlanSearchError::CheckerInput(
                "plan certificate limits must be positive".to_owned(),
            ))
        })?;
    let mut limits = PlanSearchLimits {
        max_states: Setting::PlanSearchMaxStates.default_bound().unwrap_or(0),
        max_work: Setting::PlanSearchMaxWork.default_bound().unwrap_or(0),
        max_certificate_entries: Setting::PlanSearchMaxCertificateEntries
            .default_bound()
            .unwrap_or(0),
        max_check_work: Setting::PlanSearchMaxCheckWork.default_bound().unwrap_or(0),
        max_state_key_bytes: Setting::PlanSearchMaxStateKeyBytes
            .default_bound()
            .unwrap_or(0),
    };
    limits.max_state_key_bytes = max_state_key_bytes.get();
    limits.max_check_work = max_check_work.get();
    let certificate = Certificate::from_transport(transport);
    super::algorithm::check(super::algorithm::CheckRequest {
        system,
        rules,
        certificate: &certificate,
        lengths,
        limits,
        budget,
        cancel,
        plan_value,
    })
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use filament_exact::{Cancel, Rational, ScalarLimits};
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelSimulationRequest, PopulationUniverse,
    };
    use fsl_eval::simulation::TransitionSystem;
    use fsl_foundation::SourceIdentity;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::intake::admit_unit;
    use fsl_semantics::model::observation::{document_reference, DocumentRef, ObservationLimits};
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::super::types::{
        Direction, MonitorStep, ObjectiveEvaluation, PlanSearchLimits, PlanStep, PlanView, RuleStop,
    };
    use super::*;
    use crate::plan_certificate_transport::{
        CertificateKind, CertificateNodeKey, CertificateObjective, PlanCertificateCheckConfig,
        PlanCertificateEntry, PlanCertificateTransport,
    };

    fn default_checker_limits() -> PlanSearchLimits {
        PlanSearchLimits {
            max_states: Setting::PlanSearchMaxStates.default_bound().unwrap_or(0),
            max_work: Setting::PlanSearchMaxWork.default_bound().unwrap_or(0),
            max_certificate_entries: Setting::PlanSearchMaxCertificateEntries
                .default_bound()
                .unwrap_or(0),
            max_check_work: Setting::PlanSearchMaxCheckWork.default_bound().unwrap_or(0),
            max_state_key_bytes: Setting::PlanSearchMaxStateKeyBytes
                .default_bound()
                .unwrap_or(0),
        }
    }

    struct EmptyRules {
        operations: std::sync::Arc<[(filament_exact::EffectiveId, String)]>,
    }

    impl PlanRules for EmptyRules {
        type StepKey = ();

        fn direction(&self) -> Direction {
            Direction::Minimize
        }

        fn step_key(&mut self, _: &PlanStep) -> Result<Self::StepKey, RuleStop> {
            Ok(())
        }

        fn policy_count(&self) -> usize {
            0
        }

        fn native_operations(
            &self,
        ) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String)]>> {
            Some(self.operations.clone())
        }

        fn policy_start(&mut self, _: usize, _: &ModelSimState) -> Result<MonitorStep, RuleStop> {
            unreachable!("the test has no policies")
        }

        fn policy_advance(
            &mut self,
            _: usize,
            _: &[u8],
            _: &ModelSimState,
        ) -> Result<MonitorStep, RuleStop> {
            unreachable!("the test has no policies")
        }

        fn policy_accepts(
            &mut self,
            _: usize,
            _: &[u8],
            _: &ModelSimState,
        ) -> Result<bool, RuleStop> {
            unreachable!("the test has no policies")
        }

        fn goal(&mut self, _: &PlanView<'_>) -> Result<bool, RuleStop> {
            Ok(false)
        }

        fn step_cost(&mut self, _: &PlanView<'_>, _: usize) -> Result<Option<Rational>, RuleStop> {
            Ok(Some(Rational::from_integer(0_i64.into())))
        }

        fn objective(&mut self, _: &PlanView<'_>) -> Result<Option<Rational>, RuleStop> {
            Ok(None)
        }

        fn objective_evaluation(
            &mut self,
            _: &PlanView<'_>,
        ) -> Result<ObjectiveEvaluation, RuleStop> {
            Ok(ObjectiveEvaluation::Undefined)
        }
    }

    fn with_system(contract: &str, test: impl FnOnce(&ModelSystem<'_>, ModelSimState)) {
        let domain = filament_specification::published_file(
            "proposals/planning-v1/fixtures/counter/model.semantic-ir.json",
        )
        .expect("FSpec publishes the planning counter model");
        let packages = fsl_model_intake::package_input([domain]).expect("the model package admits");
        let unit = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             model M = \"example/plan-counter\";\n\
             function q using v(x: Integer): Integer pure {{ 6 mod x }}\n{contract}"
        );
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new("agent-ix", "qsl4411-checker"),
            "qsl4411-checker.native",
            unit.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("the unit parses");
        assert!(
            parsed.is_admissible(),
            "diagnostics: {:?}",
            parsed.diagnostics()
        );
        let built = fsl_forms::build_unit(&parsed).expect("the unit forms build");
        let models = admit_unit(
            &built.selections().models,
            &packages,
            ModelNormalizationLimits::default(),
        )
        .expect("the model selection admits")
        .with_parsed_operation_clauses(|text| {
            fsl_forms::parse_clause_text(
                &fsl_cst::ParserContext::new(),
                text,
                fsl_cst::SyntaxLimits::default(),
            )
        })
        .expect("the operation clauses parse");
        let declarations = fsl_semantics::check::PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "qsl4411-checker".to_owned(),
            built,
            models,
            Vec::new(),
        )
        .expect("the unit assembles");
        let graph = declarations
            .check(
                CheckMode::Kernel,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the unit checks");
        let package = fsl_package::CheckedPackage::link(graph);
        let snapshot = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "s0"},
            "observation": "current",
            "model": {"identity": "example/plan-counter"},
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": [{
                "population": "ix://example/plan-counter/counters",
                "complete": true,
                "objects": [{
                    "key": "c",
                    "type": "ix://example/plan-counter/Counter",
                    "fields": {"value": {"integer": "1"}}
                }]
            }]
        })
        .to_string()
        .into_bytes();
        let reference = document_reference(&snapshot).expect("snapshot reference");
        let snapshots = BTreeMap::from([(reference, snapshot)]);
        let system = ModelSystem::new(ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(&package),
            packages: &packages,
            normalization: ModelNormalizationLimits::default(),
            snapshots: &snapshots,
            initial: vec![DocumentRef {
                authority: "test".to_owned(),
                identity: "s0".to_owned(),
            }],
            universes: vec![PopulationUniverse {
                population: filament_checked::key::DeclarationKey {
                    package: "example/plan-counter".to_owned(),
                    node: "ix://example/plan-counter/counters".to_owned(),
                },
                keys: vec!["c".to_owned()],
            }],
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            meter: ScalarLimits {
                integer_bits: 1 << 20,
                decimal_digits: 1 << 20,
                scale_expansion: 1 << 20,
                text_input_bytes: 1 << 20,
                text_scalars: 1 << 20,
                normalized_scalars: 1 << 20,
                unit_edges: 1 << 20,
                value_occurrences: 1 << 20,
                work_units: 1 << 30,
                result_units: 1 << 30,
                projection_bytes: 1 << 30,
            },
            emit: fsl_package_base::EmitLimits::fixture(),
        })
        .expect("the model system admits");
        let initial = system
            .try_initial()
            .expect("the initial states construct")
            .into_iter()
            .next()
            .expect("one initial state");
        test(&system, initial);
    }

    fn make_rules(system: &ModelSystem<'_>) -> EmptyRules {
        let operations = system
            .operations()
            .iter()
            .filter(|(_, name, _)| *name == "inc")
            .map(|(declaring, name, _)| (declaring.clone(), (*name).to_owned()))
            .collect::<Vec<_>>();
        EmptyRules {
            operations: operations.into(),
        }
    }

    fn entry(
        system: &ModelSystem<'_>,
        state: ModelSimState,
        depth: u64,
        parent: Option<(usize, crate::plan_certificate_transport::CertificateStep)>,
    ) -> PlanCertificateEntry {
        let key = system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .expect("the state key constructs")
            .0;
        PlanCertificateEntry {
            key: CertificateNodeKey {
                state: key,
                monitors: vec![],
                depth,
                accumulated: None,
                prefix: None,
            },
            state,
            scenarios: vec![],
            monitors: vec![],
            parent,
            value: None,
            successors: vec![],
        }
    }

    fn transport(entries: Vec<PlanCertificateEntry>) -> PlanCertificateTransport {
        PlanCertificateTransport {
            kind: CertificateKind::Closure,
            objective: CertificateObjective::General,
            merges: false,
            config: PlanCertificateCheckConfig {
                min_length: 0,
                max_length: 1,
                max_state_key_bytes: 1 << 20,
                max_check_work: 1 << 20,
            },
            entries,
        }
    }

    fn one_steps(
        system: &ModelSystem<'_>,
        initial: &ModelSimState,
    ) -> Vec<(
        crate::plan_certificate_transport::CertificateStep,
        ModelSimState,
    )> {
        use fsl_eval::simulation::model::{
            NativeCandidateControl as Control, NativeCandidateEvent as Event,
        };

        let operations = make_rules(system).operations;
        let mut found = Vec::new();
        system
            .visit_plan_candidates(initial, &operations, None, &mut |event| {
                if let Event::Completed {
                    transition,
                    receiver,
                    arguments,
                    state,
                    outcome,
                } = event
                {
                    found.push((
                        crate::plan_certificate_transport::CertificateStep {
                            invocation: transition.clone(),
                            outcome_ordinal: outcome,
                            delay: Rational::from_integer(0_i64.into()),
                            objective_bound: None,
                            native: Some(std::sync::Arc::new((
                                receiver.clone(),
                                arguments.to_vec(),
                            ))),
                            scheduled: None,
                        },
                        state.clone(),
                    ));
                    Control::Continue
                } else {
                    Control::Continue
                }
            })
            .expect("the counter transition expands");
        assert!(!found.is_empty(), "inc has an enabled transition");
        found
    }

    fn two_entry_transport(
        system: &ModelSystem<'_>,
        initial: ModelSimState,
    ) -> PlanCertificateTransport {
        let steps = one_steps(system, &initial);
        let mut root = entry(system, initial, 0, None);
        let mut entries = vec![root.clone()];
        for (step, successor) in steps {
            let target = entries.len();
            root.successors.push((step.clone(), target));
            entries.push(entry(system, successor, 1, Some((0, step))));
        }
        entries[0] = root;
        transport(entries)
    }

    #[test]
    #[trace("TC-2862", "FR-1012-AC-9")]
    fn independent_checker_reports_reachable_undefined_contract() {
        with_system(
            "pre CanDivide using v on M::Counter::inc { q(self.value - 1) > 0 }\n",
            |system, initial| {
                let mut input = transport(vec![entry(system, initial, 0, None)]);
                input.entries[0].successors.clear();
                let limits = default_checker_limits();
                let cancel = Cancel::new();
                let budget = Budget::from_settings(&limits, system.meter_limits(), &cancel);
                let mut rules = make_rules(system);
                let stop = check_with_rules(system, &mut rules, input, budget, &cancel, None)
                    .expect_err("the checker reports the undefined reachable contract");
                assert!(matches!(
                    stop,
                    PlanCertificateCheckStop::ContractUndefined { clause, .. }
                        if clause == "CanDivide"
                ));
            },
        );
    }

    #[test]
    #[trace("TC-2105", "FR-755-AC-2")]
    fn omitted_enabled_successor_is_rejected_by_checker_local_rules() {
        with_system("", |system, initial| {
            let input = transport(vec![entry(system, initial, 0, None)]);
            let limits = default_checker_limits();
            let cancel = Cancel::new();
            let budget = Budget::from_settings(&limits, system.meter_limits(), &cancel);
            let mut rules = make_rules(system);
            let outcome = check_with_rules(system, &mut rules, input, budget, &cancel, None)
                .expect("a rejected certificate is a checker verdict");
            assert_eq!(
                outcome,
                PlanCertificateOutcome::Rejected {
                    rule: PlanCertificateRule::Closure,
                    entry: 0,
                }
            );
        });
    }

    #[test]
    #[trace("TC-2105", "FR-755-AC-2")]
    fn invalid_transport_limits_are_refused_without_panicking() {
        with_system("", |system, initial| {
            let mut input = transport(vec![entry(system, initial, 0, None)]);
            input.config.max_check_work = 0;
            let limits = default_checker_limits();
            let cancel = Cancel::new();
            let budget = Budget::from_settings(&limits, system.meter_limits(), &cancel);
            let mut rules = make_rules(system);
            let Err(PlanCertificateCheckStop::NativeFailure(failure)) =
                check_with_rules(system, &mut rules, input, budget, &cancel, None)
            else {
                panic!("zero transport limit must be refused as invalid checker input");
            };
            assert!(matches!(
                *failure,
                PlanCertificateCheckFailure::CheckerInput(message)
                    if message.contains("positive")
            ));
        });
    }

    #[test]
    #[trace("TC-2105", "FR-755-AC-2")]
    fn transported_tampering_is_rejected_by_the_independent_checker() {
        with_system("", |system, initial| {
            let limits = default_checker_limits();
            let cancel = Cancel::new();

            let mut dropped = two_entry_transport(system, initial.clone());
            dropped.entries[0].successors.clear();
            let budget = Budget::from_settings(&limits, system.meter_limits(), &cancel);
            let mut rules = make_rules(system);
            assert_eq!(
                check_with_rules(system, &mut rules, dropped, budget, &cancel, None)
                    .expect("drop is a verdict"),
                PlanCertificateOutcome::Rejected {
                    rule: PlanCertificateRule::Closure,
                    entry: 0,
                }
            );

            let forged = two_entry_transport(system, initial.clone());
            let mut forged_state = forged.clone();
            forged_state.entries[1].state = forged_state.entries[0].state.clone();
            let budget = Budget::from_settings(&limits, system.meter_limits(), &cancel);
            let mut rules = make_rules(system);
            assert_eq!(
                check_with_rules(system, &mut rules, forged_state, budget, &cancel, None)
                    .expect("forged state is a verdict"),
                PlanCertificateOutcome::Rejected {
                    rule: PlanCertificateRule::Closure,
                    entry: 1,
                }
            );

            let mut cycle = forged.clone();
            cycle.entries[1].parent.as_mut().expect("child parent").0 = 1;
            let budget = Budget::from_settings(&limits, system.meter_limits(), &cancel);
            let mut rules = make_rules(system);
            assert_eq!(
                check_with_rules(system, &mut rules, cycle, budget, &cancel, None)
                    .expect("cycle is a verdict"),
                PlanCertificateOutcome::Rejected {
                    rule: PlanCertificateRule::Closure,
                    entry: 0,
                }
            );

            let mut accumulated = forged;
            accumulated.objective = CertificateObjective::StepSum;
            accumulated.entries[1].key.accumulated = Some(Rational::from_integer(999_i64.into()));
            let budget = Budget::from_settings(&limits, system.meter_limits(), &cancel);
            let mut rules = make_rules(system);
            assert_eq!(
                check_with_rules(system, &mut rules, accumulated, budget, &cancel, None)
                    .expect("accumulated value is a verdict"),
                PlanCertificateOutcome::Rejected {
                    rule: PlanCertificateRule::Closure,
                    entry: 0,
                }
            );

            let mut initial_value = two_entry_transport(system, initial.clone());
            initial_value.kind = CertificateKind::Potential;
            initial_value.objective = CertificateObjective::StepSum;
            initial_value.entries[0].value = Some(Rational::from_integer((-5_i64).into()));
            initial_value.entries[1].value = None;
            let budget = Budget::from_settings(&limits, system.meter_limits(), &cancel);
            let mut rules = make_rules(system);
            assert_eq!(
                check_with_rules(
                    system,
                    &mut rules,
                    initial_value,
                    budget,
                    &cancel,
                    Some(&Rational::from_integer(0_i64.into())),
                )
                .expect("initial value is a verdict"),
                PlanCertificateOutcome::Rejected {
                    rule: PlanCertificateRule::Initial,
                    entry: 0,
                }
            );

            let mut policy_states = transport(vec![entry(system, initial, 0, None)]);
            policy_states.entries[0].monitors = vec![vec![1]];
            policy_states.entries[0].key.monitors = vec![vec![1]];
            let budget = Budget::from_settings(&limits, system.meter_limits(), &cancel);
            let mut rules = make_rules(system);
            assert_eq!(
                check_with_rules(system, &mut rules, policy_states, budget, &cancel, None)
                    .expect("policy-state mutation is a verdict"),
                PlanCertificateOutcome::Rejected {
                    rule: PlanCertificateRule::Initial,
                    entry: 0,
                }
            );
        });
    }
}
