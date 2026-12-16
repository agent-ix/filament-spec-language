// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-local view of the base certificate transport.

use crate::certificate::subject::{subject_simulation, SubjectPackage};
use filament_exact::{Cancel, Rational, ValueType};
use fsl_eval::simulation::model::{ClauseOutcome, ModelSimState, ModelSystem, SharedClauseOutcome};
use fsl_eval::simulation::{ExpansionLimit, ExpansionStop, TransitionSystem};
use fsl_foundation::budget::Budget;
use fsl_foundation::setting::Setting;
use ix_trace_rs::implements;

use crate::plan_certificate_transport::{CertificateObjective, PlanCertificateTransport};

use super::types::{
    ObjectiveKind, PlanLengths, PlanLimit, PlanRules, PlanScenario, PlanSearchLimits, PlanStep,
    RetainedPlanSemanticIncomplete, RuleStop,
};

use fsl_replay_base::certificate::plan::checker::vocabulary;
pub use vocabulary::{
    PlanCertificateCheckFailure, PlanCertificateCheckRequest, PlanCertificateCheckStop,
    PlanCertificateOutcome, PlanCertificateRule, PlanCertificateSelection, SourcePlanSelection,
};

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

#[implements("FR-755-AC-2")]
#[implements("FR-1012-AC-19")]
pub(super) fn stop_cause(stop: RuleStop) -> PlanStopCause {
    match stop {
        RuleStop::NativePolicy(fsl_eval::automaton::PolicyStateError::Cancelled(original)) => {
            PlanStopCause::Cancelled(original)
        }
        RuleStop::NativePolicy(fsl_eval::automaton::PolicyStateError::Automaton(
            fsl_eval::automaton::AutomatonError::StateLimit { limit },
        )) => limit_reached(PlanLimit::MaxCheckWork, limit),
        RuleStop::NativePolicy(fsl_eval::automaton::PolicyStateError::Automaton(
            fsl_eval::automaton::AutomatonError::Work { limit_kind, limit },
        )) => PlanStopCause::LimitReached {
            limit: limit_kind.as_str(), value: limit, setting: format!("accounting.{}", limit_kind.as_str()),
        },
        RuleStop::NativePolicy(original) => native_failure(PlanSearchError::NativePolicy(original)),
        RuleStop::NativeTimed(fsl_eval::simulation::model::TimedStop::MaxClocks { max_clocks }) => {
            let limit = fsl_replay_base::result::terminal_data::ModelCheckLimit::MaxClocks;
            PlanStopCause::LimitReached {
                limit: limit.as_str(),
                value: max_clocks,
                setting: limit.setting().to_owned(),
            }
        }
        RuleStop::NativeTimed(fsl_eval::simulation::model::TimedStop::PredicateReadingRefused(original))
            if matches!(&*original, ClauseOutcome::FamilyIncomplete(_)) =>
        {
            PlanStopCause::RetainedFamilySemanticIncomplete(SharedClauseOutcome::from_reading(original))
        }
        RuleStop::NativeTimed(original) => native_failure(PlanSearchError::NativeTimed(original)),
        RuleStop::NativeCopy(original) => native_failure(PlanSearchError::NativeCopy(original)),
        RuleStop::NativeEvaluation(original) => {
            native_failure(PlanSearchError::NativeEvaluation(original))
        }
        RuleStop::NativeUse(original) => native_failure(PlanSearchError::NativeUse(original)),
        RuleStop::Letters(refusal) => native_failure(PlanSearchError::Letters(refusal)),
        RuleStop::TemporalOutcome(outcome) => {
            native_failure(PlanSearchError::TemporalOutcome(outcome))
        }
        RuleStop::Temporal(refusal) => native_failure(PlanSearchError::Temporal(refusal)),
        RuleStop::SharedFamilyIncomplete(cause) => {
            PlanStopCause::SharedFamilySemanticIncomplete(cause)
        }
        RuleStop::Fault(fault) => native_failure(PlanSearchError::Fault(fault)),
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
    pub(super) timed_cells: Vec<crate::plan_certificate_transport::TimedCertificateCell>,
    pub(super) weighted_clock_cell: Option<crate::plan_certificate_transport::TimedCertificateCell>,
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
    #[implements("FR-1012-AC-18", "FSpec-FR-808-AC-1")]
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
                    timed_cells: entry.timed_cells,
                    weighted_clock_cell: entry.weighted_clock_cell,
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
#[implements("FR-1051-AC-4", "FR-1051-AC-16", "FR-755-AC-2")]
pub fn check_plan_certificate(
    request: PlanCertificateCheckRequest<'_>,
) -> Result<PlanCertificateOutcome, PlanCertificateCheckStop> {
    if let (SubjectPackage::Package(owner), PlanCertificateSelection::Package { package, declaration, policies }) =
        (request.subject.package, request.selection)
    {
        return check_package_plan(request, owner, package, declaration, policies);
    }
    let PlanCertificateCheckRequest {
        subject,
        selection,
        ledger,
        transport,
        budget,
        cancel,
        plan_value,
    } = request;
    let invalid = |reason: &str| native_failure(PlanSearchError::CheckerInput(reason.to_owned()));
    let (SubjectPackage::Source { package, .. }, PlanCertificateSelection::Source(selection)) =
        (subject.package, selection)
    else {
        return Err(invalid("the plan selection does not match the subject route"));
    };
    if !std::ptr::eq(package, selection.package()) {
        return Err(invalid("plan inputs belong to another checked package"));
    }
    let (synthesis, policies) = {
        let mut meter = ledger.meter();
        checked_source_selection(package, selection, &mut meter, cancel)?
    };
    let model = synthesis
        .grammar_model()
        .and_then(|alias| package.checked().model_package_identity(alias))
        .ok_or_else(|| invalid("checked plan has no admitted model"))?;
    let ValueType::Int(domain) = synthesis.domain() else {
        return Err(invalid("checked plan requires an integer length domain"));
    };
    let lengths = domain
        .lower()
        .to_u64()
        .zip(domain.upper().to_u64())
        .and_then(|(min, max)| PlanLengths::new(min, max))
        .ok_or_else(|| invalid("checked plan length domain is out of range"))?;
    let scalar_limits = ledger.limits();
    let mut input = subject_simulation(subject);
    input.limits.meter = scalar_limits;
    let system = ModelSystem::over_model(input, model)
        .map_err(|failure| invalid(&format!("checker model admission failed: {failure}")))?
        .with_plan_ledger(ledger);
    system.cancel_plan_with(cancel);
    let mut rules = super::reader::CheckedPlanReader::with_shared_meter(
        package,
        synthesis,
        &system,
        policies,
        scalar_limits,
    )
    .map_err(|error| match error {
        super::reader::PlanReaderError::Policy(original) => stop_cause(original.into()),
        other => native_failure(PlanSearchError::CheckerInput(other.to_string())),
    })?;
    check_with_rules(
        &system, &mut rules, lengths, transport, budget, cancel, plan_value,
    )
}

#[implements("FR-1051-AC-4", "FR-1011-AC-2", "FSpec-FR-806-AC-3")]
fn checked_source_selection<'a>(
    package: &'a fsl_package_base::CheckedPackage,
    selection: &SourcePlanSelection<'_>,
    meter: &mut filament_exact::Meter,
    cancel: &Cancel,
) -> Result<(
    &'a fsl_semantics::check::CheckedSynthesis,
    Vec<&'a filament_checked::model::temporal::CheckedTemporalClauseNode>,
), PlanCertificateCheckStop> {
    let invalid = |reason: &str| native_failure(PlanSearchError::CheckerInput(reason.to_owned()));
    let mut synthesis = None;
    for declared in package.checker_record().syntheses() {
        source_selection_work(meter, cancel)?;
        if std::ptr::eq(declared, selection.declaration()) {
            synthesis = Some(declared);
            break;
        }
    }
    let synthesis = synthesis.ok_or_else(|| invalid("the plan declaration is absent from its checked package"))?;
    let checked = package.checked();
    let ValueType::Reference(grammar) = synthesis.grammar() else {
        return Err(invalid("checked plan requires an object grammar"));
    };
    let grammar = checked.object_type_key(grammar)
        .ok_or_else(|| invalid("the plan grammar has no checked model owner"))?;
    let mut resolved = Vec::new();
    fsl_eval::automaton::grow_policy_storage(&mut resolved, selection.policies().len(), meter)
        .map_err(|original| stop_cause(original.into()))?;
    for requested in selection.policies() {
        let mut policy = None;
        for original in checked.temporal_clauses() {
            source_selection_work(meter, cancel)?;
            if std::ptr::eq(original, *requested) {
                policy = Some(original);
                break;
            }
        }
        let policy = policy.ok_or_else(|| invalid("the policy occurrence is absent from its checked package"))?;
        let ValueType::Reference(over) = &policy.clause().over().1 else {
            return Err(invalid("the policy over type is not an object of the plan's model"));
        };
        if !checked.object_type_key(over).is_some_and(|over| over.package == grammar.package) {
            return Err(invalid("the policy over type is not an object of the plan's model"));
        }
        resolved.push(policy);
    }
    Ok((synthesis, resolved))
}

#[implements("FR-1051-AC-4", "FR-1011-AC-2")]
fn source_selection_work(
    meter: &mut filament_exact::Meter,
    cancel: &Cancel,
) -> Result<(), PlanCertificateCheckStop> {
    use filament_exact::{Charge, ChargePoint, Integer};
    use fsl_eval::automaton::PolicyStateError;
    if cancel.poll() {
        if let Some(cause) = cancel.cause() {
            return Err(PlanStopCause::Cancelled(cause));
        }
    }
    meter.charge(Charge::new(ChargePoint::ModelCandidate).work(Integer::one()))
        .map_err(|original| stop_cause(PolicyStateError::Accounting(original).into()))
}

/// Resolve the plan and all its claimed policy occurrences under this checker's
/// own checked subject before deriving any certificate entries.
#[implements("FR-1012-AC-13", "FR-1012-AC-18", "FR-1051-AC-4")]
fn check_package_plan<'a>(
    request: PlanCertificateCheckRequest<'a>,
    owner: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
    declaring: &fsl_package_read::BarePackage<'_>,
    declaration: &filament_contract_model::CheckedNodeId,
    policies: &[(&filament_contract_model::CheckedNodeId, filament_semantic_value::provenance::OccurrenceKey)],
) -> Result<PlanCertificateOutcome, PlanCertificateCheckStop> {
    use crate::certificate::subject::OwnClause;
    use fsl_eval::simulation::model::{ClauseSource, FiniteReplayAdmissionError, PendingPackageForm};
    let invalid = |reason: &str| native_failure(PlanSearchError::CheckerInput(reason.to_owned()));
    let pending = |original| native_failure(PlanSearchError::PackageInput(Box::new(original)));
    let PlanCertificateCheckRequest { subject, ledger, transport, budget, cancel, plan_value, .. } = request;
    let mut input = subject_simulation(subject);
    if !std::ptr::eq(owner.package(), declaring)
        || !input.input.package_owner().is_some_and(|actual| std::ptr::eq(owner, actual))
    {
        return Err(pending(PendingPackageForm::InvalidBinding));
    }
    let projected = owner.project_plan(declaring, declaration, &mut ledger.meter()).map_err(pending)?;
    let view = owner.plan_view(&projected).map_err(pending)?;
    let lengths = projected.domain().lower().to_u64().zip(projected.domain().upper().to_u64())
        .and_then(|(min, max)| PlanLengths::new(min, max))
        .ok_or_else(|| invalid("checked package plan length domain is out of range"))?;
    let time = owner.plan_time_source(&projected);
    input.limits.meter = ledger.limits();
    let system = ModelSystem::over_plan_model(
        input, &view.domain_package().model_selection.identity, &ledger, cancel,
    ).map_err(|original| match original {
        FiniteReplayAdmissionError::Setup(original) => stop_cause(original.into()),
        FiniteReplayAdmissionError::Admission(original) => pending(PendingPackageForm::Model(original)),
    })?;
    let shape = owner.admit_plan_shape(&projected, view, &system, time).map_err(pending)?;
    let bounds = projected.population_bounds();
    if !bounds.is_empty() {
        let initial = system.try_initial().map_err(|original| native_failure(PlanSearchError::Expansion(original)))?;
        if let Some((population, count, maximum)) = system
            .violated_plan_population_bound(shape.shape(), bounds, &initial)
            .map_err(|original| stop_cause(original.into()))?
        {
            use fsl_semantics::model::observation::{AdmissionFailure, AdmissionRecord};
            return Err(pending(PendingPackageForm::Model(AdmissionFailure::Refused(Box::new(
                AdmissionRecord {
                    catalog: filament_semantic_value::catalog::CatalogCode::new(
                        "cardinality_out_of_bound", "above-maximum",
                    ),
                    fields: std::collections::BTreeMap::from([
                        ("population", population.field().to_owned()),
                        ("count", count.to_string()),
                        ("maximum", maximum.to_string()),
                    ]),
                    path: Vec::new(),
                    kernel: None,
                },
            )))));
        }
    }
    let mut resolved = Vec::new();
    fsl_eval::automaton::grow_policy_storage(&mut resolved, policies.len(), &mut system.evaluation_meter())
        .map_err(|original| stop_cause(original.into()))?;
    for (declaration, claim) in policies {
        let identity = owner.prepare_node_key(declaring, declaration).map_err(pending)?;
        if &identity != claim.node() {
            return Err(pending(PendingPackageForm::InvalidBinding));
        }
        let positions = filament_semantic_value::checking::CheckingLimits::default().nodes();
        let (clause, _) = owner.temporal_run_clause_with_source(claim, positions)
            .map_err(|original| native_failure(PlanSearchError::PackagePolicy(Box::new(original))))?;
        if !owner.plan_policy_matches_model(view, &clause.over().1).map_err(pending)? {
            return Err(pending(PendingPackageForm::InvalidBinding));
        }
        let parameter = owner.plan_policy_parameter(
            declaration, &mut system.evaluation_meter(),
        ).map_err(pending)?;
        resolved.push((OwnClause::Package { clause: Box::new(clause), node: identity }, parameter));
    }
    for (policy, _) in &resolved {
        if let Some(population) = system.unlisted_population_overlapping(&policy.clause().over().1) {
            use fsl_semantics::model::observation::{AdmissionFailure, AdmissionRecord};
            let identity = fsl_eval::simulation::model::declaration_identity_text(&population.key)
                .ok_or_else(|| pending(PendingPackageForm::InvalidBinding))?;
            return Err(pending(PendingPackageForm::Model(AdmissionFailure::Refused(Box::new(
                AdmissionRecord {
                    catalog: filament_semantic_value::catalog::CatalogCode::new(
                        "incomplete_population", "missing-required-artifact",
                    ),
                    fields: std::collections::BTreeMap::from([("population", identity)]),
                    path: Vec::new(),
                    kernel: None,
                },
            )))));
        }
    }
    let mut policy_sources = Vec::new();
    fsl_eval::automaton::grow_policy_storage(&mut policy_sources, policies.len(), &mut system.evaluation_meter())
        .map_err(|original| stop_cause(original.into()))?;
    policy_sources.extend(resolved.iter().zip(policies).map(|((clause, parameter), (_, claim))| {
        ClauseSource::Package { clause: clause.clause(), key: claim.node(), use_claim: Some(claim), parameter: Some(parameter) }
    }));
    let name = declaring.package().claim_names().unwrap_or_default().iter()
        .find(|claim| &claim.declaration == declaration)
        .map(|claim| claim.name.as_ref())
        .ok_or_else(|| invalid("the plan is absent from its package's named claims"))?;
    let mut rules = super::reader::CheckedPlanReader::in_package(
        owner, &projected, name, shape, &system, policy_sources, time,
    ).map_err(|error| match error {
        super::reader::PlanReaderError::Policy(original) => stop_cause(original.into()),
        super::reader::PlanReaderError::PackageInput(original) => {
            native_failure(PlanSearchError::PackageInput(original))
        }
        other => invalid(&other.to_string()),
    })?;
    check_with_rules(&system, &mut rules, lengths, transport, budget, cancel, plan_value)
}

/// Check the base transport through a checker-owned rule implementation.
/// The production entry supplies the checked-package reader; checker tests
/// supply local rule doubles against the same transport and algorithm.
#[implements("FR-755-AC-2", "FR-1051-AC-16")]
fn check_with_rules<R: PlanRules>(
    system: &ModelSystem<'_>,
    rules: &mut R,
    lengths: PlanLengths,
    transport: PlanCertificateTransport,
    budget: Budget,
    cancel: &Cancel,
    plan_value: Option<&Rational>,
) -> Result<PlanCertificateOutcome, PlanCertificateCheckStop> {
    if PlanLengths::new(transport.config.min_length, transport.config.max_length) != Some(lengths) {
        return Ok(PlanCertificateOutcome::Rejected {
            rule: PlanCertificateRule::Closure,
            entry: 0,
        });
    }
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
    let limits: PlanSearchLimits = fsl_replay_base::limits::PlanCheckerBounds {
        max_states: Setting::PlanSearchMaxStates.default_bound().unwrap_or(0),
        max_work: Setting::PlanSearchMaxWork.default_bound().unwrap_or(0),
        max_certificate_entries: Setting::PlanSearchMaxCertificateEntries
            .default_bound()
            .unwrap_or(0),
        max_check_work,
        max_state_key_bytes,
    }
    .into();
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

    fn fixture_lengths() -> PlanLengths {
        PlanLengths::new(0, 1).expect("the fixture's declared domain")
    }

    fn default_checker_limits() -> PlanSearchLimits {
        PlanSearchLimits::default()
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
            _: &filament_exact::Rational,
            _: &ModelSimState,
        ) -> Result<MonitorStep, RuleStop> {
            unreachable!("the test has no policies")
        }

        fn policy_accepts(
            &mut self,
            _: usize,
            _: &[u8],
            _: &PlanView<'_>,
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
        with_system_identity(
            contract,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            "",
            test,
        );
    }

    #[test]
    fn wide_tick_endpoint_uses_the_exact_original_storage_and_cancellation() {
        use filament_exact::{CancelCause, ChargePoint, Integer, LimitKind};
        use fsl_eval::automaton::{policy_number, PolicyStateError};
        use crate::certificate::automaton::plan_word::tick_endpoint;

        with_system("", |system, _| {
            let wide: Integer = "170141183460469231731687303715884105727".parse().unwrap();
            let integer = |n| Rational::from_integer(n);
            let endpoint = integer(wide.add(&Integer::from(2_i64)));
            let period = integer(wide);
            let scalar = system.meter_limits();
            system.share_evaluation_meter(scalar);
            let _ratio = policy_number(system, |mut budget| endpoint.div_with_funding(&period, &mut budget))
                .unwrap().unwrap();
            let ratio_storage = system.evaluation_meter().consumed(LimitKind::ResultUnits);
            system.share_evaluation_meter(scalar);
            assert_eq!(tick_endpoint(system, &endpoint, &period, true).unwrap(), 2);
            let exact = system.evaluation_meter().consumed(LimitKind::ResultUnits);
            assert!(exact > ratio_storage, "floor division allocates beyond forming the ratio");

            system.share_evaluation_meter(ScalarLimits { result_units: exact, ..scalar });
            assert_eq!(tick_endpoint(system, &endpoint, &period, true).unwrap(), 2);
            system.share_evaluation_meter(ScalarLimits { result_units: exact - 1, ..scalar });
            let Err(RuleStop::NativePolicy(PolicyStateError::Accounting(first))) =
                tick_endpoint(system, &endpoint, &period, true)
            else {
                panic!("one short result byte must deny the original division reservation")
            };
            assert_eq!(first.limit_kind, LimitKind::ResultUnits);
            assert_eq!(first.limit, exact - 1);
            assert_eq!(first.consumed, system.evaluation_meter().consumed(LimitKind::ResultUnits));
            assert_eq!(first.consumed + first.next_charge.to_u64().unwrap(), exact);
            assert_eq!(first.charge_point, ChargePoint::ModelCandidate);

            let cancel = Cancel::new();
            system.share_evaluation_meter(scalar);
            system.cancel_plan_with(&cancel);
            cancel.cancel(CancelCause::Requested);
            assert!(matches!(
                tick_endpoint(system, &endpoint, &period, true),
                Err(RuleStop::Cancelled(CancelCause::Requested))
            ));
            assert_eq!(system.evaluation_meter().consumed(LimitKind::ResultUnits), 0);
        });
    }


    #[test]
    #[trace("FR-1012-AC-22")]
    fn independent_compound_counted_reader_retains_original_undefined_precedence() {
        use fsl_eval::simulation::model::{read_prepared_plan_clause, ClauseSource};
        use fsl_eval::temporal::{TemporalOutcome, TemporalPosition};
        use crate::certificate::automaton::plan_word::{self, PlanClock};

        let profile = "profile positions = \"filament.temporal.event-position.false-extension/v1\";\n";
        for (activation, formula, expected) in [
            ("on origin", "always[0,0] (holds(c.value = 1) or holds(q(c.value - 1) >= 0))", "undefined-zero"),
            ("on origin", "always[0,0] (holds(false) and holds(q(c.value - 1) >= 0))", "undefined-zero"),
            ("on origin", "always[0,0] (holds(c.value = 1) and holds(q(c.value - 2) >= 0))", "holds"),
            ("on origin", "always[0,1] (holds(q(c.value - 2) > 0) and holds(true))", "violated"),
            ("on origin", "always[0,1] (holds(q(c.value - 2) >= 0) and holds(true))", "undefined-one"),
            ("on origin", "once[1,1] (eventually[1,1] (holds(c.value = 1) or holds(q(c.value - 2) >= 0)))", "undefined-one"),
            ("on each (q0: M::Counter) when (q0.value < 0)", "capture e: Integer = q(q0.value - 1); always[0,0] (holds(q(c.value - 1) >= 0) or holds(e >= 0))", "undefined-zero"),
        ] {
            let authored = format!(
                "post Advance using v on M::Counter::inc {{ self.value = 2 }}\n\
                 pre NoDouble using v on M::Counter::double {{ false }}\n\
                 temporal P using positions over (c: M::Counter) clock \"model-steps\" {activation} {{ {formula} }}\n"
            );
            with_system_identity(&authored, Default::default(), profile, |system, initial| {
                let (_, next) = one_steps(system, &initial).pop().unwrap();
                let states = [initial, next];
                let clause = &system.source_package().unwrap().checked().temporal_clauses()[0];
                let mut meter = system.fresh_meter();
                let instances = system.instances_with_meter(&clause.clause().over().1, &mut meter).unwrap();
                let letters = system.prepare_plan_clause_letters(ClauseSource::Source(clause), &mut meter).unwrap();
                let original = read_prepared_plan_clause::<RuleStop>(&letters, &instances, &states, true, &mut meter).unwrap();
                let checked = plan_word::read(system, &letters, &instances, &states, PlanClock::Positions, true).unwrap();
                match (expected, original, checked) {
                    ("undefined-zero" | "undefined-one", TemporalOutcome::Undefined(original), TemporalOutcome::Undefined(checked)) => {
                        assert_eq!(original.at, TemporalPosition::new(u64::from(expected == "undefined-one")));
                        assert_eq!(checked, original);
                    }
                    ("holds", TemporalOutcome::Holds, TemporalOutcome::Holds) => {}
                    ("violated", TemporalOutcome::Violated { at: original }, TemporalOutcome::Violated { at: checked }) => {
                        assert_eq!(original, TemporalPosition::new(0));
                        assert_eq!(checked, original);
                    }
                    other => panic!("{activation} {formula}: {other:?}"),
                }
            });
        }
    }
    fn with_system_identity(
        contract: &str,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        profiles: &str,
        test: impl FnOnce(&ModelSystem<'_>, ModelSimState),
    ) {
        with_system_packages(contract, identity, profiles, false, test);
    }

    fn with_system_packages(
        contract: &str,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        profiles: &str,
        second_model: bool,
        test: impl FnOnce(&ModelSystem<'_>, ModelSimState),
    ) {
        with_counter_subject(contract, identity, profiles, second_model, |_, system, initial| {
            test(system, initial);
        });
    }

    fn with_counter_subject(
        contract: &str,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        profiles: &str,
        second_model: bool,
        test: impl FnOnce(&ModelSimulationRequest<'_>, &ModelSystem<'_>, ModelSimState),
    ) {
        let domain = filament_specification::published_file(
            "proposals/planning-v1/fixtures/counter/model.semantic-ir.json",
        )
        .expect("FSpec publishes the planning counter model");
        let other = second_model.then(|| {
            std::str::from_utf8(domain).unwrap()
                .replace("example/plan-counter", "example/other-counter")
        });
        let packages = fsl_model_intake::package_input(
            std::iter::once(domain).chain(other.as_deref().map(str::as_bytes)),
        ).expect("the model packages admit");
        let unit = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             {profiles}model M = \"example/plan-counter\";\n\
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
            fsl_forms::parse_clause_form(
                &fsl_cst::ParserContext::new(),
                text,
                fsl_cst::SyntaxLimits::default(),
                &filament_exact::Cancel::new(),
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
        let package = fsl_package_base::CheckedPackage::link(graph);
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
        let request = ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(&package),
            packages: &packages,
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
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: ModelNormalizationLimits::default(),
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
            },
        };
        let system = if second_model {
            ModelSystem::over_model(request.clone(), "example/plan-counter")
        } else {
            ModelSystem::new(request.clone())
        }
        .expect("the model system admits")
        .with_identity_limits(identity);
        let initial = system
            .try_initial()
            .expect("the initial states construct")
            .into_iter()
            .next()
            .expect("one initial state");
        test(&request, &system, initial);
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

    #[test]
    #[trace("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2", "FR-1012-AC-18")]
    fn checker_weighted_cells_ignore_zero_mass_and_require_every_positive_draw() {
        use fsl_eval::simulation::model::TimedSystem;

        use super::super::weighted_timed::Timing;

        with_system_identity(
            "dimension Time; unit s : Time = rational(1,1); time M dense unit s;\n\
             post Advance using v on M::Counter::inc { self.value = 2 }",
            Default::default(),
            "profile timing = \"filament.temporal.complete/v1\";\n",
            |system, initial| {
                let cancel = Cancel::new();
                system.cancel_plan_with(&cancel);
                system.share_evaluation_meter(system.meter_limits());
                let timed = TimedSystem::new(system, "M").expect("the dense subject admits");
                let (timing, root) =
                    Timing::initial(&timed, &cancel, &initial, Vec::new(), std::iter::empty())
                        .expect("the checker derives the native root cell");
                let increment = fsl_eval::simulation::model::declaration_identity_text(
                    &filament_checked::key::DeclarationKey {
                        package: "example/plan-counter".to_owned(),
                        node: "ix://example/plan-counter/Counter/inc".to_owned(),
                    },
                ).expect("the original operation identity encodes");
                let mut action = system.actions_with_cancel(&initial, &cancel)
                    .expect("native expansion runs")
                    .expect("native draws decide")
                    .into_iter()
                    .find(|action| action.identity.operation == increment)
                    .expect("inc is available at the original initial state");
                assert_eq!(action.draws.len(), 1);
                let mut missing = action.draws[0].clone();
                missing.successors.clear();
                missing.probability = Rational::from_integer(0_i64.into());
                action.draws.push(missing);
                let cells = timing.advance(&timed, &cancel, &root, 1, &[&action])
                    .expect("the zero-weight draw needs no native successor");
                assert_eq!(cells.len(), 1);
                let zero = Some((filament_exact::Integer::zero(), false));
                let nonnegative = (vec![zero.clone(), zero.clone(), None, zero], false);
                assert!(timing.agrees(&timed, &cancel, &cells[0], &nonnegative)
                    .expect("the checker reads the original unbounded interval"));
                assert_eq!(cells[0].support.len(), 1);
                let support = &cells[0].support[0];
                assert_eq!(support.len(), 1);
                assert_eq!(*support[0].probability, Rational::from_integer(1_i64.into()));
                assert_eq!(support[0].predecessor, Some((0, 0)));
                assert_eq!(support[0].states.len(), 2);

                let half = Rational::new(1_i64.into(), 2_i64.into()).unwrap();
                for draw in &mut action.draws {
                    draw.probability = half.clone();
                }
                let cells = timing.advance(&timed, &cancel, &root, 1, &[&action])
                    .expect("the checker completes the impossible support census");
                assert!(cells.is_empty(), "a missing positive draw leaves no common cell");
            },
        );
    }

    #[trace("FR-1012-AC-15", "FR-327-AC-5")]
    #[test]
    fn independent_event_reader_preserves_undefined_before_window_and_after_truth() {
        use fsl_eval::simulation::model::{read_prepared_plan_clause, ClauseSource};
        use fsl_eval::temporal::{TemporalOutcome, TemporalPosition};
        let profile = "profile positions = \"filament.temporal.event-position.false-extension/v1\";\n";
        for (formula, expected) in [
            ("eventually[1,1] holds(q(c.value - 1) >= 0)", Some(0)),
            ("eventually[0,1] holds(q(c.value - 2) >= 0)", Some(1)),
            ("always[0,1] holds(q(c.value - 2) > 0)", None),
        ] {
            let authored = format!(
                "post Advance using v on M::Counter::inc {{ self.value = 2 }}\n\
                 pre NoDouble using v on M::Counter::double {{ false }}\n\
                 temporal P using positions over (c: M::Counter) clock \"model-steps\" on origin {{ {formula} }}\n"
            );
            with_system_identity(&authored, Default::default(), profile, |system, initial| {
                let mut next_states = one_steps(system, &initial);
                assert_eq!(next_states.len(), 1, "the authored inc post has exactly one successor");
                let (_, next) = next_states.pop().expect("the authored inc reaches value 2");
                let states = [initial, next];
                let clause = &system.source_package().unwrap().checked().temporal_clauses()[0];
                let mut meter = system.fresh_meter();
                let instances = system.instances_with_meter(&clause.clause().over().1, &mut meter).unwrap();
                let letters = system.prepare_plan_clause_letters(ClauseSource::Source(clause), &mut meter).unwrap();
                let original = read_prepared_plan_clause::<RuleStop>(
                    &letters, &instances, &states, true, &mut system.fresh_meter(),
                ).unwrap();
                let checked = super::super::event_window::read(
                    &letters, &instances, &states, true, &mut system.fresh_meter(),
                ).unwrap();
                match (expected, original, checked) {
                    (Some(position), TemporalOutcome::Undefined(original), TemporalOutcome::Undefined(checked)) => {
                        assert_eq!(original.at, TemporalPosition::new(position));
                        assert_eq!(checked, original);
                    }
                    (None, TemporalOutcome::Violated { at: original }, TemporalOutcome::Violated { at: checked }) => {
                        assert_eq!(original, TemporalPosition::new(0));
                        assert_eq!(checked, original);
                    }
                    other => panic!("the checker and native reader disagree for {formula}: {other:?}"),
                }
            });
        }
    }

    #[trace("FR-1051-AC-4", "FR-1011-AC-2", "FSpec-FR-806-AC-3")]
    #[test]
    fn independent_source_selection_funds_ownership_before_copy_and_refuses_non_reference() {
        use filament_exact::{CancelCause, ChargePoint, Integer, LimitKind, Meter};
        use fsl_eval::simulation::model::plan_ledger::PlanLedger;
        use fsl_foundation::intake_limits::IntakeLimits;

        use crate::certificate::subject::checked_subject;
        let profiles = "profile t = \"filament.temporal.infinite-trace/v1\";\nprofile positions = \"filament.temporal.event-position.false-extension/v1\";\nmodel Other = \"example/other-counter\";\n";
        let declarations = r#"type Lengths = Int[0,1];
record Local { qty: Integer; }
synthesis Reach using v grammar M::Counter domain Lengths satisfies { true };
temporal Good using t over (c: M::Counter) clock "model-steps" on origin { always holds(c.value >= 0) }
temporal Different using t over (c: Other::Counter) clock "model-steps" on origin { always holds(c.value >= 0) }
temporal NonReference using positions over (c: Local) clock "events" on origin { always[0,1] holds(c.qty >= 0) }
"#;
        with_counter_subject(declarations, Default::default(), profiles, true, |request, system, _initial| {
            let package = system.source_package().unwrap();
            let synthesis = &package.checker_record().syntheses()[0];
            let policies = package.checked().temporal_clauses();
            let policy = |name| policies.iter().find(|node| node.clause().name() == name).unwrap();
            let subject = checked_subject(request, Vec::new()).expect("the source subject");
            let direct = |selection: &PlanCertificateSelection<'_>, limits, cancel: &Cancel| {
                check_plan_certificate(PlanCertificateCheckRequest {
                    subject: &subject,
                    selection,
                    ledger: PlanLedger::from_original_meter(Meter::new(limits).with_cancel(cancel.clone())),
                    transport: transport(Vec::new()),
                    budget: Budget::from_settings(&IntakeLimits::default(), limits, cancel),
                    cancel,
                    plan_value: None,
                }).expect_err("the requested selection must refuse before checking proof entries")
            };
            let good = [policy("Good"); 32];
            let selected = SourcePlanSelection::new(package, synthesis, &good);
            let limits = ScalarLimits { work_units: 0, ..system.meter_limits() };
            let mut tiny = Meter::new(limits);
            let stop = checked_source_selection(package, &selected, &mut tiny, &Cancel::new()).unwrap_err();
            let PlanStopCause::NativeFailure(failure) = stop else {
                panic!("the selection must retain its first original stop: {stop:?}");
            };
            let PlanSearchError::NativePolicy(fsl_eval::automaton::PolicyStateError::Accounting(original)) = *failure else {
                panic!("the selection must retain its original charge: {failure:?}");
            };
            assert_eq!(original.limit_kind, LimitKind::WorkUnits);
            assert_eq!(original.consumed, 0);
            assert_eq!(original.next_charge, Integer::from(1_u64));
            assert_eq!(original.charge_point, ChargePoint::ModelCandidate);
            assert_eq!(tiny.consumed(LimitKind::ResultUnits), 0);

            let cancel = Cancel::new();
            cancel.cancel(CancelCause::Deadline);
            let stop = checked_source_selection(package, &selected, &mut tiny, &cancel).unwrap_err();
            assert!(matches!(stop, PlanStopCause::Cancelled(CancelCause::Deadline)));
            let selected = PlanCertificateSelection::Source(selected);
            assert!(matches!(direct(&selected, limits, &cancel), PlanStopCause::Cancelled(CancelCause::Deadline)));
            assert!(matches!(direct(&selected, limits, &Cancel::new()),
                PlanStopCause::NativeFailure(original) if matches!(&*original,
                    PlanSearchError::NativePolicy(fsl_eval::automaton::PolicyStateError::Accounting(original))
                    if original.limit_kind == LimitKind::WorkUnits && original.consumed == 0
                        && original.charge_point == ChargePoint::ModelCandidate)));
            for name in ["NonReference", "Different"] {
                let refused = [policy(name)];
                let invalid = PlanCertificateSelection::Source(SourcePlanSelection::new(package, synthesis, &refused));
                let error = direct(&invalid, system.meter_limits(), &Cancel::new());
                assert!(matches!(error, PlanStopCause::NativeFailure(failure)
                    if matches!(&*failure, PlanSearchError::CheckerInput(reason) if reason.contains("over type"))), "{name}");
            }
        });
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
            timed_cells: vec![],
            weighted_clock_cell: None,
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

    /// The same real native prefix leaves the goal undefined under either
    /// window. The cut and terminal stutter calibrations carry the origin
    /// capture across the switch from value 1 to value 2.
    #[test]
    #[trace("FR-1012-AC-15", "FSpec-FR-803-AC-5")]
    fn independent_event_windows_preserve_undefined_on_both_original_routes() {
        const DECLARATIONS: &str = r#"
            type Lengths = Int[1,1];
            post Advance using v on M::Counter::inc {
                (pre(self.value) = 1 and self.value = 2)
                or (pre(self.value) = 2 and self.value = 3)
            }
            pre NoDouble using v on M::Counter::double { false }
            synthesis Reach using v grammar M::Counter domain Lengths satisfies { true };
            temporal Before using positions over (c: M::Counter) clock "model-steps" on origin {
                capture start: Integer = c.value;
                eventually[1,1] holds(q(c.value - start) = 0)
            }
            temporal After using positions over (c: M::Counter) clock "model-steps" on origin {
                capture start: Integer = c.value;
                eventually[0,2] holds(q(start + 1 - c.value) = 0)
            }
            temporal Stutter using positions over (c: M::Counter) clock "model-steps" on origin {
                capture start: Integer = c.value;
                eventually[2,2] holds(q(c.value) = 0 and c.value = 2 and start = 1)
            }
        "#;

        for (last_enabled, terminal) in [(1, true), (2, false)] {
            let declarations = format!(
                "{DECLARATIONS}\npre IncEnabled using v on M::Counter::inc \
                 {{ self.value <= {last_enabled} }}",
            );
            with_counter_subject(
                &declarations,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                "profile positions = \"filament.temporal.event-position.false-extension/v1\";\n",
                false,
                |request, system, initial| check_event_window_routes(
                    request, system, initial, terminal, &[
                        ("Before", PlanCertificateOutcome::Accepted),
                        ("After", PlanCertificateOutcome::Accepted),
                        ("Stutter", PlanCertificateOutcome::Rejected { rule: PlanCertificateRule::GoalFree, entry: 1 }),
                    ],
                ),
            );
        }
    }

    #[test]
    #[trace("FR-1012-AC-22")]
    fn independent_compound_counted_routes_agree_on_required_undefined_letters() {
        let declarations = r#"
            type Lengths = Int[1,1];
            post Advance using v on M::Counter::inc { self.value = 2 }
            pre IncEnabled using v on M::Counter::inc { self.value = 1 }
            pre NoDouble using v on M::Counter::double { false }
            synthesis Reach using v grammar M::Counter domain Lengths satisfies { true };
            temporal Masked using positions over (c: M::Counter) clock "model-steps" on origin {
                always[0,0] (holds(c.value = 1) or holds(q(c.value - 1) >= 0))
            }
            temporal Outside using positions over (c: M::Counter) clock "model-steps" on origin {
                always[0,0] (holds(c.value = 1) and holds(q(c.value - 2) >= 0))
            }
            temporal Refuted using positions over (c: M::Counter) clock "model-steps" on origin {
                always[0,1] (holds(q(c.value - 2) > 0) and holds(true))
            }
            temporal Inactive using positions over (c: M::Counter) clock "model-steps"
                on each (q0: M::Counter) when (q0.value < 0) {
                capture e: Integer = q(q0.value - 1);
                always[0,0] (holds(q(c.value - 1) >= 0) or holds(e >= 0))
            }
        "#;
        with_counter_subject(
            declarations,
            Default::default(),
            "profile positions = \"filament.temporal.event-position.false-extension/v1\";\n",
            false,
            |request, system, initial| check_event_window_routes(request, system, initial, true, &[
                ("Masked", PlanCertificateOutcome::Accepted),
                ("Outside", PlanCertificateOutcome::Rejected { rule: PlanCertificateRule::GoalFree, entry: 1 }),
                ("Refuted", PlanCertificateOutcome::Rejected { rule: PlanCertificateRule::Initial, entry: 0 }),
                ("Inactive", PlanCertificateOutcome::Accepted),
            ]),
        );
    }

    fn check_event_window_routes(
        request: &ModelSimulationRequest<'_>,
        system: &ModelSystem<'_>,
        initial: ModelSimState,
        terminal: bool,
        cases: &[(&str, PlanCertificateOutcome)],
    ) {
        use std::sync::{Arc, Mutex};

        use filament_contract_model::ClockConfiguration;
        use filament_exact::{Origin, Role};
        use filament_semantic_value::identity_limits::IdentityLimits;
        use filament_semantic_value::provenance::OccurrenceKey;
        use fsl_eval::simulation::model::{plan_ledger::PlanLedger, PackageModelInput};
        use fsl_foundation::intake_limits::IntakeLimits;
        use fsl_package_base::{EmitLimits, V2ReadLimits};
        use fsl_package_read::equality_file::ReadEqualityRows;
        use fsl_package_read::internal::package_admission::{
            admit_checked_package_with_evidence, checked_package_evidence,
        };
        use fsl_package_read::source_read::{equality_witness, identity_rows};
        use fsl_package_read::{BarePackage, BareSupply, ReadIdentityRows};
        use fsl_package_write::{emit, temporal_clock_selection, EmitRequest};

        use crate::certificate::subject::checked_subject;

        let source = request.source_package().expect("the kernel-checked source unit");
        let graph = source.checker_record();
        let synthesis = graph.syntheses().iter().find(|item| item.name() == "Reach")
            .expect("the checked Reach declaration");
        let policy_nodes = source.checked().temporal_clauses();
        let clocks: Vec<_> = graph.temporal_clause_facts().iter().map(|facts| {
            temporal_clock_selection(
                graph.source().clone(),
                facts.span(),
                ClockConfiguration::EventPosition { sequence_authority: "model-steps".into() },
            )
        }).collect();
        let emission = emit(
            source,
            &EmitRequest {
                temporal_selections: Some(&clocks),
                ..EmitRequest::new(EmitLimits::fixture())
            },
        ).expect("the actual kernel-checked source, modulo function and policies emit");

        let limits = V2ReadLimits::fixture();
        let mut join = limits.native_join_budget();
        let evidence = checked_package_evidence(request.packages, &BTreeMap::new())
            .expect("the original model evidence");
        let document = admit_checked_package_with_evidence(
            emission.package().bytes(), &evidence, limits, &mut join,
        ).expect("the strict package reader admits the emitted bytes");
        let identity_bytes = identity_rows(&emission, &document, &mut join)
            .expect("the original identity rows").to_bytes(&document).unwrap();
        let equality_bytes = equality_witness(&emission, &document, &mut join)
            .expect("the original equality rows").to_bytes(&document).unwrap();
        let identities = ReadIdentityRows::read(&identity_bytes, &document, &mut join)
            .expect("the strict package reader admits the identity file");
        let equality = ReadEqualityRows::read(&equality_bytes, &document)
            .expect("the strict package reader admits the equality file");
        let bare = BarePackage::new(&document).with_supply(
            BareSupply { identities: &identities, equality: Some(&equality) }, &mut join,
        ).expect("the package admits its emitted witnesses");

        let cancel = Cancel::new();
        let scalar = request.limits.meter;
        let package_owner = PackageModelInput::of_with_native_budget(
            &bare, request.packages, request.limits.normalization, &cancel, Some(&mut join),
        ).expect("the source-free package model input admits").with_reference_budget(
            Arc::new(Mutex::new(join)), IdentityLimits::default(),
        );
        let package_request = ModelSimulationRequest {
            input: package_owner.input(),
            ..request.clone()
        };
        let source_subject = checked_subject(request, Vec::new()).expect("the source subject");
        let package_subject = checked_subject(&package_request, Vec::new())
            .expect("the package subject");
        let package_synthesis = &document.claim_names().unwrap().iter()
            .find(|row| row.name.as_ref() == "Reach").expect("the emitted Reach row").declaration;

        let mut certificate = two_entry_transport(system, initial);
        certificate.config.min_length = 1;
        assert_eq!(certificate.entries.len(), 2, "the real first inc has one native post");
        let last = &certificate.entries[1].state;
        assert_eq!(
            system.actions_with_cancel(last, &cancel).unwrap().unwrap().is_empty(),
            terminal,
            "the last state is terminal only in the first case",
        );
        let mut prefix = Vec::new();
        let mut traces = Vec::new();
        let mut trace_ids = Vec::new();
        let mut meter = filament_exact::Meter::new(scalar).with_cancel(cancel.clone());
        for entry in &mut certificate.entries {
            prefix.push(entry.state.clone());
            let monitor = fsl_eval::automaton::retain_policy_trace(
                system, 0, prefix.clone(), Vec::new(), &mut traces, &mut trace_ids, &mut meter,
            ).expect("retain the native prefix state keys used by the monitor transport");
            entry.monitors = vec![monitor.clone()];
            entry.key.monitors = vec![monitor];
        }

        for &(name, ref expected) in cases {
            let policy = policy_nodes.iter().find(|node| node.clause().name() == name).unwrap();
            let source_policies = [policy];
            let source_selection = PlanCertificateSelection::Source(
                SourcePlanSelection::new(source, synthesis, &source_policies),
            );
            let row = document.temporal_clause_names().unwrap().iter()
                .find(|row| row.name.as_ref() == name).expect("the emitted policy row");
            let key = package_owner.prepare_node_key(&bare, &row.declaration)
                .expect("the exact emitted policy declaration");
            let occurrence = OccurrenceKey::new(key, Origin::new(Role::new("claim"), row.occurrence));
            let package_policies = [(&row.declaration, occurrence)];
            let package_selection = PlanCertificateSelection::Package {
                package: &bare, declaration: package_synthesis, policies: &package_policies,
            };
            for (route, subject, selection) in [
                ("source", &source_subject, &source_selection),
                ("package", &package_subject, &package_selection),
            ] {
                let checked = check_plan_certificate(PlanCertificateCheckRequest {
                    subject,
                    selection,
                    ledger: PlanLedger::from_original_meter(
                        filament_exact::Meter::new(scalar).with_cancel(cancel.clone()),
                    ),
                    transport: certificate.clone(),
                    budget: Budget::from_settings(&IntakeLimits::default(), scalar, &cancel),
                    cancel: &cancel,
                    plan_value: None,
                }).unwrap_or_else(|stop| panic!("{route} {name}, terminal={terminal}: {stop:?}"));
                assert_eq!(&checked, expected, "{route} {name}, terminal={terminal}");
            }
        }
    }

    /// A key denial is an original native stop, not a false initial/closure
    /// comparison; the exact boundary still checks the ordinary certificate.
    #[test]
    #[trace("FR-259-AC-6", "FR-259-AC-7", "FR-755-AC-2", "FR-1012-AC-19")]
    fn independent_checker_keeps_the_original_state_key_refusal() {
        use filament_semantic_value::identity_limits::IdentityLimits;
        use fsl_foundation::diagnostic::EncodingRefusal;
        let mut exact = None;
        with_system("", |system, initial| {
            exact = Some(
                u64::try_from(
                    system
                        .state_key(
                            &initial,
                            IdentityLimits {
                                input_bytes: u64::MAX,
                            },
                        )
                        .unwrap()
                        .0
                        .len(),
                )
                .unwrap(),
            );
        });
        let exact = exact.unwrap();
        for bound in [0, exact - 1, exact, u64::MAX] {
            with_system_identity(
                "",
                IdentityLimits { input_bytes: bound },
                "",
                |system, initial| {
                    let mut input = transport(vec![entry(system, initial, 0, None)]);
                    input.config.max_length = 0;
                    let limits = default_checker_limits();
                    let cancel = Cancel::new();
                    let budget = Budget::from_settings(&limits, system.meter_limits(), &cancel);
                    let mut rules = make_rules(system);
                    let checked = check_with_rules(
                        system,
                        &mut rules,
                        PlanLengths::new(0, 0).unwrap(),
                        input,
                        budget,
                        &cancel,
                        None,
                    );
                    if bound >= exact {
                        assert_eq!(checked.unwrap(), PlanCertificateOutcome::Accepted);
                    } else {
                        let Err(PlanCertificateCheckStop::NativeFailure(original)) = checked else {
                            panic!("the original encoder stop, not a rejected certificate: {checked:?}");
                        };
                        let PlanCertificateCheckFailure::Temporal(
                            fsl_eval::temporal::TemporalRefusal::Encoding(EncodingRefusal::Limit(
                                limit,
                            )),
                        ) = *original
                        else {
                            panic!("the original encoder limit is retained: {original:?}");
                        };
                        assert_eq!(limit.configured_bound(), bound);
                        assert!(limit.actual() > u128::from(bound));
                        assert_eq!(limit.setting().name(), "identity.input_bytes");
                    }
                },
            );
        }
    }

    /// The independent reader preserves native observation stops before it
    /// can decide a compact policy or issue a certificate verdict.
    #[test]
    #[trace("FR-259-AC-6", "FR-259-AC-7", "FR-1012-AC-19")]
    fn checker_compact_policy_keeps_the_original_identity_refusal() {
        use filament_semantic_value::identity_limits::IdentityLimits;
        use fsl_foundation::diagnostic::EncodingRefusal;
        let profiles = "profile t = \"filament.temporal.infinite-trace/v1\";\n";
        let declarations = r#"type Lengths = Int[0,1];
synthesis Reach using t grammar M::Counter domain Lengths satisfies { true };
temporal Safe using t over(c: M::Counter) clock "model-steps" on origin {
    always holds(c.value >= 0)
}"#;
        with_system_identity(
            declarations,
            IdentityLimits::default(),
            profiles,
            |wide, initial| {
                let exact = u64::try_from(
                    wide.state_key(
                        &initial,
                        IdentityLimits {
                            input_bytes: u64::MAX,
                        },
                    )
                    .unwrap()
                    .0
                    .len(),
                )
                .unwrap();
                assert!(exact > 0);
                for bound in [0, exact - 1, exact, u64::MAX] {
                    with_system_identity(
                        declarations,
                        IdentityLimits { input_bytes: bound },
                        profiles,
                        |system, initial| {
                            let package = system
                                .source_package()
                                .expect("the original checker subject");
                            let mut reader = super::super::reader::CheckedPlanReader::with_shared_meter(
                                package,
                                &package.checker_record().syntheses()[0],
                                system,
                                vec![&package.checked().temporal_clauses()[0]],
                                system.meter_limits(),
                            )
                            .unwrap();
                            let actual = reader.policy_start(0, &initial);
                            if bound >= exact {
                                assert!(
                                    matches!(actual, Ok(MonitorStep::Continue(_))),
                                    "{actual:?}"
                                );
                            } else {
                                let original =
                                    actual.expect_err("an unread atom cannot reject the policy");
                                let PlanCertificateCheckStop::NativeFailure(failure) =
                                    stop_cause(original)
                                else {
                                    panic!("the checker must preserve the original native stop");
                                };
                                let PlanCertificateCheckFailure::Temporal(
                                    fsl_eval::temporal::TemporalRefusal::Encoding(
                                        EncodingRefusal::Limit(limit),
                                    ),
                                ) = *failure
                                else {
                                    panic!(
                                    "the original native identity refusal is required: {failure:?}"
                                );
                                };
                                assert_eq!(limit.configured_bound(), bound);
                                assert!(limit.actual() > u128::from(bound));
                                assert_eq!(limit.setting().name(), "identity.input_bytes");
                            }
                        },
                    );
                }
            },
        );
    }

    #[test]
    #[trace("FR-755-AC-2", "FR-1051-AC-16")]
    fn a_complete_closure_cannot_raise_the_checked_minimum() {
        with_system("", |system, initial| {
            let mut input = two_entry_transport(system, initial);
            let limits = default_checker_limits();
            let cancel = Cancel::new();
            let check = |transport| {
                let budget = Budget::from_settings(&limits, system.meter_limits(), &cancel);
                check_with_rules(
                    system,
                    &mut make_rules(system),
                    fixture_lengths(),
                    transport,
                    budget,
                    &cancel,
                    None,
                )
                .expect("a closure verdict")
            };
            assert_eq!(check(input.clone()), PlanCertificateOutcome::Accepted);
            input.config.min_length = 1;
            assert_eq!(
                check(input),
                PlanCertificateOutcome::Rejected {
                    rule: PlanCertificateRule::Closure,
                    entry: 0,
                }
            );
        });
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
                let stop = check_with_rules(
                    system,
                    &mut rules,
                    fixture_lengths(),
                    input,
                    budget,
                    &cancel,
                    None,
                )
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
            let outcome = check_with_rules(
                system,
                &mut rules,
                fixture_lengths(),
                input,
                budget,
                &cancel,
                None,
            )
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
    #[trace("FR-755-AC-2", "FR-1012-AC-19")]
    fn independent_checker_retains_a_reachable_native_contract_charge() {
        use filament_exact::{CancelCause, ChargePoint, Integer, LimitKind};
        use fsl_eval::simulation::model::{
            NativeCandidateControl as Control, NativeCandidateError, NativeCandidateEvent as Event,
        };

        with_system(
            "pre CanAdd using v on M::Counter::inc { not (self.value + 4095 = 4095) }\n",
            |system, initial| {
                let scalar = ScalarLimits {
                    integer_bits: 12,
                    ..system.meter_limits()
                };
                let input = transport(vec![entry(system, initial.clone(), 0, None)]);
                let mut rules = make_rules(system);
                system.begin_plan_replay(ScalarLimits { integer_bits: 13, ..scalar });
                let mut completed = false;
                system
                    .visit_plan_candidates(&initial, &rules.operations, None, &mut |event| {
                        completed |= matches!(event, Event::Completed { .. });
                        Control::Continue
                    })
                    .expect("the active allowance admits the native arithmetic");
                assert!(completed);
                assert_eq!(system.evaluation_meter().consumed(LimitKind::IntegerBits), 13);

                system.begin_plan_replay(scalar);
                let original = system
                    .visit_plan_candidates(&initial, &rules.operations, None, &mut |event| {
                        assert!(matches!(event, Event::Begin(_)));
                        Control::Continue
                    })
                    .expect_err("the active allowance denies the native arithmetic");
                let NativeCandidateError::ContractAccounting(original) = original else {
                    panic!("the native sum must keep its first stop: {original:?}");
                };
                assert_eq!(original.limit_kind, LimitKind::IntegerBits);
                assert_eq!(original.limit, scalar.integer_bits);
                assert_eq!(original.consumed, 12);
                assert_eq!(original.next_charge, Integer::from(13_u64));
                assert_eq!(original.charge_point, ChargePoint::IntegerArithmeticArithmetic);

                system.begin_plan_replay(scalar);
                let limits = default_checker_limits();
                let cancel = Cancel::new();
                let budget = Budget::from_settings(&limits, scalar, &cancel);
                let stop = check_with_rules(
                    system,
                    &mut rules,
                    fixture_lengths(),
                    input,
                    budget,
                    &cancel,
                    None,
                )
                .expect_err("the checker must not turn the native denial into closure");
                let PlanCertificateCheckStop::NativeFailure(original_stop) = stop else {
                    panic!("the original charge must survive the checker: {stop:?}");
                };
                let PlanCertificateCheckFailure::NativePolicy(
                    fsl_eval::automaton::PolicyStateError::Accounting(actual),
                ) = *original_stop
                else {
                    panic!("the original metering payload must survive: {original_stop:?}");
                };
                assert_eq!(actual.limit_kind, original.limit_kind);
                assert_eq!(actual.limit, original.limit);
                assert_eq!(actual.consumed, original.consumed);
                assert_eq!(actual.next_charge, original.next_charge);
                assert_eq!(actual.charge_point, original.charge_point);

                system.begin_plan_replay(scalar);
                let cancel = Cancel::new();
                system.cancel_plan_with(&cancel);
                let stopped = system
                    .visit_plan_candidates(&initial, &rules.operations, None, &mut |event| {
                        assert!(matches!(event, Event::Begin(_)));
                        cancel.cancel(CancelCause::Deadline);
                        Control::Continue
                    })
                    .expect_err("cancellation at invocation entry prevents the first clause read");
                assert!(matches!(
                    stopped,
                    NativeCandidateError::Cancelled(CancelCause::Deadline)
                ));
            },
        );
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
            let Err(PlanCertificateCheckStop::NativeFailure(failure)) = check_with_rules(
                system,
                &mut rules,
                fixture_lengths(),
                input,
                budget,
                &cancel,
                None,
            ) else {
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
                check_with_rules(
                    system,
                    &mut rules,
                    fixture_lengths(),
                    dropped,
                    budget,
                    &cancel,
                    None
                )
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
                check_with_rules(
                    system,
                    &mut rules,
                    fixture_lengths(),
                    forged_state,
                    budget,
                    &cancel,
                    None
                )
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
                check_with_rules(
                    system,
                    &mut rules,
                    fixture_lengths(),
                    cycle,
                    budget,
                    &cancel,
                    None
                )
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
                check_with_rules(
                    system,
                    &mut rules,
                    fixture_lengths(),
                    accumulated,
                    budget,
                    &cancel,
                    None
                )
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
                    fixture_lengths(),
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
                check_with_rules(
                    system,
                    &mut rules,
                    fixture_lengths(),
                    policy_states,
                    budget,
                    &cancel,
                    None
                )
                .expect("policy-state mutation is a verdict"),
                PlanCertificateOutcome::Rejected {
                    rule: PlanCertificateRule::Initial,
                    entry: 0,
                }
            );
        });
    }
}
