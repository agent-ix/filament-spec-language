// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-local view of the base certificate transport.

use crate::certificate::subject::{subject_simulation, SubjectPackage};
use filament_exact::{Rational, ValueType};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ClauseOutcome, ModelSimState, ModelSystem, SharedClauseOutcome};
use fsl_eval::simulation::{ExpansionStop, TransitionSystem};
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

/// The check's stop for a kernel stop: a cancel or deadline keeps its cause,
/// any other stop is carried unchanged.
pub(super) fn kernel_cause(stop: filament_exact::Stop) -> PlanStopCause {
    match stop {
        filament_exact::Stop::Cancelled { cause } => PlanStopCause::Cancelled(cause),
        other => PlanStopCause::Stopped(other),
    }
}

/// The check's stop for a model admission that stopped, or the refusal it
/// reports.
fn admission_failure(
    failure: fsl_semantics::model::observation::AdmissionFailure,
    refused: impl FnOnce(fsl_semantics::model::observation::AdmissionFailure) -> PlanStopCause,
) -> PlanStopCause {
    match failure {
        fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => kernel_cause(stop),
        other => refused(other),
    }
}

#[implements("FR-755-AC-2")]
#[implements("FR-1012-AC-19")]
pub(super) fn stop_cause(stop: RuleStop) -> PlanStopCause {
    match stop {
        RuleStop::NativePolicy(fsl_eval::automaton::PolicyStateError::Automaton(
            fsl_eval::automaton::AutomatonError::StateLimit { limit },
        )) => limit_reached(PlanLimit::MaxCheckWork, limit),
        RuleStop::NativePolicy(original) => native_failure(PlanSearchError::NativePolicy(original)),
        RuleStop::NativeTimed(fsl_eval::simulation::model::TimedStop::MaxClocks { max_clocks }) => {
            let limit = fsl_replay_base::result::terminal_data::ModelCheckLimit::MaxClocks;
            PlanStopCause::LimitReached {
                limit: limit.as_str(),
                value: max_clocks,
                setting: limit.setting().to_owned(),
            }
        }
        RuleStop::NativeTimed(fsl_eval::simulation::model::TimedStop::PredicateReadingRefused(
            original,
        )) if matches!(&*original, ClauseOutcome::FamilyIncomplete(_)) => {
            PlanStopCause::RetainedFamilySemanticIncomplete(SharedClauseOutcome::from_reading(
                original,
            ))
        }
        RuleStop::NativeTimed(original) => native_failure(PlanSearchError::NativeTimed(original)),
        RuleStop::Kernel(stop) => kernel_cause(stop),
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
        RuleStop::Stopped(record) => native_failure(PlanSearchError::Temporal(
            fsl_eval::temporal::TemporalRefusal::Stopped(record),
        )),
        RuleStop::IdentityLimit { value } => PlanStopCause::LimitReached {
            limit: "input_bytes",
            value,
            setting: Setting::IdentityInputBytes.name().to_owned(),
        },
        RuleStop::Cancelled(cause) => PlanStopCause::Cancelled(cause),
        RuleStop::FamilyIncomplete(cause) => PlanStopCause::FamilySemanticIncomplete(cause),
    }
}

/// A carried kernel stop is the check's stop; any other expansion stop is
/// the native failure it reports.
pub(super) fn expansion_stop(stop: ExpansionStop) -> Stop {
    match stop.into_kernel_stop() {
        Ok(filament_exact::Stop::Cancelled { cause }) => {
            Stop::Cause(PlanStopCause::Cancelled(cause))
        }
        Ok(kernel) => Stop::Cause(PlanStopCause::Stopped(kernel)),
        Err(stop) => Stop::Error(PlanSearchError::Expansion(stop)),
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
    exec: &mut EvalContext<'_>,
) -> Result<Admission, ExpansionStop> {
    let mut undetermined = None;
    for finding in system.invariant_findings_at(state, exec)? {
        match finding {
            fsl_eval::simulation::model::ModelFinding::InvariantUndetermined {
                clause,
                evaluation,
                ..
            } => {
                match evaluation.as_ref() {
                    ClauseOutcome::KernelStopped(stop) => {
                        return Err(ExpansionStop::from_stop(stop.clone()));
                    }
                    ClauseOutcome::Stopped(cause) => {
                        return Err(ExpansionStop {
                            cause: *cause,
                            limit: None,
                            allocation_requested: None,
                            kernel: None,
                        });
                    }
                    _ => {}
                }
                undetermined.get_or_insert(clause);
            }
            _ => return Ok(Admission::Violated),
        }
    }
    Ok(undetermined.map_or(Admission::Admitted, Admission::Undetermined))
}

/// Checker-local identity reconstructed from the data-only certificate.
#[derive(Debug, PartialEq)]
pub(super) struct NodeKey {
    pub(super) state: Vec<u8>,
    pub(super) monitors: Vec<Vec<u8>>,
    pub(super) depth: u64,
    pub(super) accumulated: Option<Rational>,
    pub(super) prefix: Option<usize>,
}

/// One checker-local certificate entry.
#[derive(Debug)]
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
#[derive(Debug)]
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
    exec: &mut EvalContext<'_>,
) -> Result<PlanCertificateOutcome, PlanCertificateCheckStop> {
    if let (
        SubjectPackage::Package(owner),
        PlanCertificateSelection::Package {
            package,
            declaration,
            policies,
        },
    ) = (request.subject.package, request.selection)
    {
        return check_package_plan(request, owner, package, declaration, policies, exec);
    }
    let PlanCertificateCheckRequest {
        subject,
        selection,
        transport,
        plan_value,
        ..
    } = request;
    let invalid = |reason: &str| native_failure(PlanSearchError::CheckerInput(reason.to_owned()));
    let (SubjectPackage::Source { package, .. }, PlanCertificateSelection::Source(selection)) =
        (subject.package, selection)
    else {
        return Err(invalid(
            "the plan selection does not match the subject route",
        ));
    };
    if !std::ptr::eq(package, selection.package()) {
        return Err(invalid("plan inputs belong to another checked package"));
    }
    let check_work = transport.config.max_check_work;
    let (synthesis, policies) = checked_source_selection(package, selection, exec, check_work)?;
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
    let input = subject_simulation(subject);
    let system = ModelSystem::over_model(input, model, exec).map_err(|failure| {
        admission_failure(failure, |refused| {
            invalid(&format!("checker model admission failed: {refused}"))
        })
    })?;
    let mut rules = super::reader::CheckedPlanReader::new(
        package, synthesis, &system, policies, exec, check_work,
    )
    .map_err(|error| match error {
        super::reader::PlanReaderError::Policy(original) => stop_cause(original.into()),
        super::reader::PlanReaderError::Stopped(stop) => kernel_cause(stop),
        super::reader::PlanReaderError::Native(original) => match expansion_stop(original) {
            Stop::Cause(cause) => cause,
            Stop::Error(original) => native_failure(original),
        },
        other => native_failure(PlanSearchError::CheckerInput(other.to_string())),
    })?;
    check_with_rules(&system, &mut rules, lengths, transport, exec, plan_value)
}

#[implements("FR-1051-AC-4", "FR-1011-AC-2", "FSpec-FR-806-AC-3")]
fn checked_source_selection<'a>(
    package: &'a fsl_package_base::CheckedPackage,
    selection: &SourcePlanSelection<'_>,
    exec: &EvalContext<'_>,
    check_work: u64,
) -> Result<
    (
        &'a fsl_semantics::check::CheckedSynthesis,
        Vec<&'a filament_checked::model::temporal::CheckedTemporalClauseNode>,
    ),
    PlanCertificateCheckStop,
> {
    let invalid = |reason: &str| native_failure(PlanSearchError::CheckerInput(reason.to_owned()));
    let mut synthesis = None;
    for declared in package.checker_record().syntheses() {
        source_selection_visit(exec, check_work)?;
        if std::ptr::eq(declared, selection.declaration()) {
            synthesis = Some(declared);
            break;
        }
    }
    let synthesis = synthesis
        .ok_or_else(|| invalid("the plan declaration is absent from its checked package"))?;
    let checked = package.checked();
    let ValueType::Reference(grammar) = synthesis.grammar() else {
        return Err(invalid("checked plan requires an object grammar"));
    };
    let grammar = checked
        .object_type_key(grammar)
        .ok_or_else(|| invalid("the plan grammar has no checked model owner"))?;
    let mut resolved = Vec::new();
    fsl_eval::automaton::grow_policy_storage(&mut resolved, selection.policies().len(), exec)
        .map_err(|original| stop_cause(original.into()))?;
    for requested in selection.policies() {
        let mut policy = None;
        for original in checked.temporal_clauses() {
            source_selection_visit(exec, check_work)?;
            if std::ptr::eq(original, *requested) {
                policy = Some(original);
                break;
            }
        }
        let policy = policy
            .ok_or_else(|| invalid("the policy occurrence is absent from its checked package"))?;
        let ValueType::Reference(over) = &policy.clause().over().1 else {
            return Err(invalid(
                "the policy over type is not an object of the plan's model",
            ));
        };
        if !checked
            .object_type_key(over)
            .is_some_and(|over| over.package == grammar.package)
        {
            return Err(invalid(
                "the policy over type is not an object of the plan's model",
            ));
        }
        resolved.push(policy);
    }
    Ok((synthesis, resolved))
}

#[implements("FR-1051-AC-4", "FR-1011-AC-2")]
fn source_selection_visit(
    exec: &EvalContext<'_>,
    check_work: u64,
) -> Result<(), PlanCertificateCheckStop> {
    super::reader::admit_visit(exec, check_work).map_err(|record| stop_cause(record.into()))
}

/// Resolve the plan and all its claimed policy occurrences under this checker's
/// own checked subject before deriving any certificate entries.
#[implements("FR-1012-AC-13", "FR-1012-AC-18", "FR-1051-AC-4")]
fn check_package_plan<'a>(
    request: PlanCertificateCheckRequest<'a>,
    owner: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
    declaring: &fsl_package_read::BarePackage<'_>,
    declaration: &filament_contract_model::CheckedNodeId,
    policies: &[(
        &filament_contract_model::CheckedNodeId,
        filament_semantic_value::provenance::OccurrenceKey,
    )],
    exec: &mut EvalContext<'_>,
) -> Result<PlanCertificateOutcome, PlanCertificateCheckStop> {
    use crate::certificate::subject::OwnClause;
    use fsl_eval::simulation::model::{ClauseSource, PendingPackageForm};
    let invalid = |reason: &str| native_failure(PlanSearchError::CheckerInput(reason.to_owned()));
    let pending = |original| native_failure(PlanSearchError::PackageInput(Box::new(original)));
    let PlanCertificateCheckRequest {
        subject,
        transport,
        plan_value,
        ..
    } = request;
    let check_work = transport.config.max_check_work;
    let input = subject_simulation(subject);
    if !std::ptr::eq(owner.package(), declaring)
        || !input
            .input
            .package_owner()
            .is_some_and(|actual| std::ptr::eq(owner, actual))
    {
        return Err(pending(PendingPackageForm::InvalidBinding));
    }
    let projected = owner
        .project_plan(declaring, declaration, exec)
        .map_err(pending)?;
    let view = owner
        .plan_view(&projected, exec.bounds(), exec.builder())
        .map_err(pending)?;
    let lengths = projected
        .domain()
        .lower()
        .to_u64()
        .zip(projected.domain().upper().to_u64())
        .and_then(|(min, max)| PlanLengths::new(min, max))
        .ok_or_else(|| invalid("checked package plan length domain is out of range"))?;
    let time = owner
        .plan_time_source(&projected, exec.bounds(), exec.builder())
        .map_err(kernel_cause)?;
    let system =
        ModelSystem::over_model(input, &view.domain_package().model_selection.identity, exec)
            .map_err(|original| {
                admission_failure(original, |refused| {
                    pending(PendingPackageForm::Model(refused))
                })
            })?;
    let shape = owner
        .admit_plan_shape(
            &projected,
            view,
            &system,
            time,
            exec.bounds(),
            exec.builder(),
        )
        .map_err(pending)?;
    let bounds = projected.population_bounds();
    if !bounds.is_empty() {
        let initial =
            system
                .try_initial(exec)
                .map_err(|original| match expansion_stop(original) {
                    Stop::Cause(cause) => cause,
                    Stop::Error(original) => native_failure(original),
                })?;
        if let Some((population, count, maximum)) = system
            .violated_plan_population_bound(shape.shape(), bounds, &initial, exec)
            .map_err(|original| stop_cause(original.into()))?
        {
            use fsl_semantics::model::observation::{AdmissionFailure, AdmissionRecord};
            return Err(pending(PendingPackageForm::Model(
                AdmissionFailure::Refused(Box::new(AdmissionRecord {
                    catalog: filament_semantic_value::catalog::CatalogCode::new(
                        "cardinality_out_of_bound",
                        "above-maximum",
                    ),
                    fields: std::collections::BTreeMap::from([
                        ("population", population.field().to_owned()),
                        ("count", count.to_string()),
                        ("maximum", maximum.to_string()),
                    ]),
                    path: Vec::new(),
                    kernel: None,
                })),
            )));
        }
    }
    let mut resolved = Vec::new();
    fsl_eval::automaton::grow_policy_storage(&mut resolved, policies.len(), exec)
        .map_err(|original| stop_cause(original.into()))?;
    for (declaration, claim) in policies {
        let identity = owner
            .prepare_node_key(declaring, declaration, exec.bounds(), exec.builder())
            .map_err(pending)?;
        if &identity != claim.node() {
            return Err(pending(PendingPackageForm::InvalidBinding));
        }
        let positions = filament_semantic_value::checking::CheckingLimits::default().nodes();
        let (clause, _) = owner
            .temporal_run_clause_with_source(claim, positions, exec.bounds(), exec.builder())
            .map_err(|original| {
                native_failure(PlanSearchError::PackagePolicy(Box::new(original)))
            })?;
        if !owner
            .plan_policy_matches_model(view, &clause.over().1, exec.bounds(), exec.builder())
            .map_err(pending)?
        {
            return Err(pending(PendingPackageForm::InvalidBinding));
        }
        let parameter = owner
            .plan_policy_parameter(declaration, exec)
            .map_err(pending)?;
        resolved.push((
            OwnClause::Package {
                clause: Box::new(clause),
                node: identity,
            },
            parameter,
        ));
    }
    for (policy, _) in &resolved {
        if let Some(population) = system
            .unlisted_population_overlapping(
                &policy.clause().over().1,
                exec.bounds(),
                exec.builder(),
            )
            .map_err(kernel_cause)?
        {
            use fsl_semantics::model::observation::{AdmissionFailure, AdmissionRecord};
            let identity = fsl_eval::simulation::model::declaration_identity_text(&population.key)
                .ok_or_else(|| pending(PendingPackageForm::InvalidBinding))?;
            return Err(pending(PendingPackageForm::Model(
                AdmissionFailure::Refused(Box::new(AdmissionRecord {
                    catalog: filament_semantic_value::catalog::CatalogCode::new(
                        "incomplete_population",
                        "missing-required-artifact",
                    ),
                    fields: std::collections::BTreeMap::from([("population", identity)]),
                    path: Vec::new(),
                    kernel: None,
                })),
            )));
        }
    }
    let mut policy_sources = Vec::new();
    fsl_eval::automaton::grow_policy_storage(&mut policy_sources, policies.len(), exec)
        .map_err(|original| stop_cause(original.into()))?;
    policy_sources.extend(resolved.iter().zip(policies).map(
        |((clause, parameter), (_, claim))| ClauseSource::Package {
            clause: clause.clause(),
            key: claim.node(),
            use_claim: Some(claim),
            parameter: Some(parameter),
        },
    ));
    let name = declaring
        .package()
        .claim_names()
        .unwrap_or_default()
        .iter()
        .find(|claim| &claim.declaration == declaration)
        .map(|claim| claim.name.as_ref())
        .ok_or_else(|| invalid("the plan is absent from its package's named claims"))?;
    let mut rules = super::reader::CheckedPlanReader::in_package(
        owner,
        &projected,
        name,
        shape,
        &system,
        policy_sources,
        time,
        exec,
        check_work,
    )
    .map_err(|error| match error {
        super::reader::PlanReaderError::Policy(original) => stop_cause(original.into()),
        super::reader::PlanReaderError::Stopped(stop) => kernel_cause(stop),
        super::reader::PlanReaderError::Native(original) => match expansion_stop(original) {
            Stop::Cause(cause) => cause,
            Stop::Error(original) => native_failure(original),
        },
        super::reader::PlanReaderError::PackageInput(original) => {
            native_failure(PlanSearchError::PackageInput(original))
        }
        other => invalid(&other.to_string()),
    })?;
    check_with_rules(&system, &mut rules, lengths, transport, exec, plan_value)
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
    exec: &mut EvalContext<'_>,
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
        exec,
        plan_value,
    })
}

#[cfg(test)]
#[path = "../../../../tests/support/plan_counter_subject.rs"]
mod plan_counter_subject;

#[cfg(test)]
mod tests {
    use filament_exact::{Cancel, Rational};
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    use super::super::types::{
        Direction, MonitorStep, ObjectiveEvaluation, PlanStep, PlanView, RuleStop,
    };
    use super::plan_counter_subject::{
        entry, increment_operations, one_steps, transport, two_entry_transport,
        with_counter_subject,
    };
    use super::*;
    use crate::plan_certificate_transport::CertificateKind;

    fn fixture_lengths() -> PlanLengths {
        PlanLengths::new(0, 1).expect("the fixture's declared domain")
    }

    struct EmptyRules {
        operations: std::sync::Arc<[(filament_exact::EffectiveId, String)]>,
    }

    impl PlanRules for EmptyRules {
        type StepKey = ();

        fn direction(&self) -> Direction {
            Direction::Minimize
        }

        fn compare_step_keys(
            &mut self,
            _: &Self::StepKey,
            _: &Self::StepKey,
            _: &mut EvalContext<'_>,
        ) -> Result<std::cmp::Ordering, RuleStop> {
            Ok(std::cmp::Ordering::Equal)
        }

        fn step_key(
            &mut self,
            _: &PlanStep,
            _: &mut EvalContext<'_>,
        ) -> Result<Self::StepKey, RuleStop> {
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

        fn policy_start(
            &mut self,
            _: usize,
            _: &ModelSimState,
            _: &mut EvalContext<'_>,
        ) -> Result<MonitorStep, RuleStop> {
            unreachable!("the test has no policies")
        }

        fn policy_advance(
            &mut self,
            _: usize,
            _: &[u8],
            _: &filament_exact::Rational,
            _: &ModelSimState,
            _: &mut EvalContext<'_>,
        ) -> Result<MonitorStep, RuleStop> {
            unreachable!("the test has no policies")
        }

        fn policy_accepts(
            &mut self,
            _: usize,
            _: &[u8],
            _: &PlanView<'_>,
            _: &ModelSimState,
            _: &mut EvalContext<'_>,
        ) -> Result<bool, RuleStop> {
            unreachable!("the test has no policies")
        }

        fn goal(&mut self, _: &PlanView<'_>, _: &mut EvalContext<'_>) -> Result<bool, RuleStop> {
            Ok(false)
        }

        fn step_cost(
            &mut self,
            _: &PlanView<'_>,
            _: usize,
            exec: &mut EvalContext<'_>,
        ) -> Result<Option<Rational>, RuleStop> {
            super::super::types::zero(&*exec)
                .map(Some)
                .map_err(|stop| RuleStop::from_stop(exec, stop))
        }

        fn objective(
            &mut self,
            _: &PlanView<'_>,
            _: &mut EvalContext<'_>,
        ) -> Result<Option<Rational>, RuleStop> {
            Ok(None)
        }

        fn objective_evaluation(
            &mut self,
            _: &PlanView<'_>,
            _: &mut EvalContext<'_>,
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
    fn wide_tick_endpoint_observes_cancellation() {
        use crate::certificate::automaton::plan_word::tick_endpoint;
        use crate::exec_fixture::Root;
        use filament_exact::{CancelCause, Integer};

        with_system("", |_, _| {
            let wide = fixture_integer_value(i128::MAX);

            let root = Root::new();
            let mut exec = root.ctx();
            let period = crate::certificate::exact_ops::whole(&wide, &exec).unwrap();
            let endpoint_integer = crate::certificate::exact_ops::integer(
                filament_exact::IntegerArithmetic::Add(&wide, &fixture_integer_value(2)),
                &exec,
            )
            .unwrap();
            let endpoint = crate::certificate::exact_ops::whole(&endpoint_integer, &exec).unwrap();
            assert_eq!(tick_endpoint(&endpoint, &period, true, &exec).unwrap(), 2);

            let cancel = Cancel::new();
            let root = Root::with_cancel(&cancel);
            let exec = root.ctx();
            cancel.cancel(CancelCause::Requested);
            assert!(matches!(
                tick_endpoint(&endpoint, &period, true, &exec),
                Err(RuleStop::Cancelled(CancelCause::Requested))
            ));
        });
    }

    #[test]
    #[trace("FR-1012-AC-22")]
    fn independent_compound_counted_reader_retains_original_undefined_precedence() {
        use crate::certificate::automaton::plan_word::{self, PlanClock};
        use fsl_eval::simulation::model::{read_prepared_plan_clause, ClauseSource};
        use fsl_eval::temporal::{TemporalOutcome, TemporalPosition};

        let profile =
            "profile positions = \"filament.temporal.event-position.false-extension/v1\";\n";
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
                let root = crate::exec_fixture::Root::new();
                let mut exec = root.ctx();
                let instances = system.instances(
                    &clause.clause().over().1,
                    exec.bounds(),
                    exec.builder(),
                ).unwrap();
                let letters = system.prepare_plan_clause_letters(ClauseSource::Source(clause), &mut exec).unwrap();
                let original = read_prepared_plan_clause::<RuleStop>(&letters, &instances, &states, true, &mut exec).unwrap();
                let checked = plan_word::read(&letters, &instances, &states, PlanClock::Positions, true, &mut exec).unwrap();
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
        with_counter_subject(
            contract,
            identity,
            profiles,
            second_model,
            |_, system, initial| {
                test(system, initial);
            },
        );
    }

    fn make_rules(system: &ModelSystem<'_>) -> EmptyRules {
        let operations = increment_operations(system);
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
                let root_context = crate::exec_fixture::Root::new();
                let mut exec = root_context.ctx();
                let timed = TimedSystem::new(system, "M", &exec).expect("the dense subject admits");
                let (timing, root) =
                    Timing::initial(&timed, &mut exec, &initial, Vec::new(), std::iter::empty())
                        .expect("the checker derives the native root cell");
                let increment = fsl_eval::simulation::model::declaration_identity_text(
                    &filament_checked::key::DeclarationKey {
                        package: "example/plan-counter".to_owned(),
                        node: "ix://example/plan-counter/Counter/inc".to_owned(),
                    },
                )
                .expect("the original operation identity encodes");
                let mut action = system
                    .actions(&initial, &mut exec)
                    .expect("native expansion runs")
                    .expect("native draws decide")
                    .into_iter()
                    .find(|action| action.identity.operation == increment)
                    .expect("inc is available at the original initial state");
                assert_eq!(action.draws.len(), 1);
                let mut missing_action = system
                    .actions(&initial, &mut exec)
                    .expect("native expansion runs")
                    .expect("native draws decide")
                    .into_iter()
                    .find(|candidate| candidate.identity.operation == increment)
                    .expect("inc is available at the original initial state");
                let mut missing = missing_action.draws.remove(0);
                missing.successors.clear();
                missing.probability =
                    crate::certificate::exact_ops::whole(&0_i64.into(), &exec).unwrap();
                action.draws.push(missing);
                let cells = timing
                    .advance(&timed, &mut exec, &root, 1, &[&action])
                    .expect("the zero-weight draw needs no native successor");
                assert_eq!(cells.len(), 1);
                let nonnegative = (
                    vec![
                        Some((filament_exact::Integer::zero(), false)),
                        Some((filament_exact::Integer::zero(), false)),
                        None,
                        Some((filament_exact::Integer::zero(), false)),
                    ],
                    false,
                );
                assert!(timing
                    .agrees(&timed, &mut exec, &cells[0], &nonnegative)
                    .expect("the checker reads the original unbounded interval"));
                assert_eq!(cells[0].support.len(), 1);
                let support = &cells[0].support[0];
                assert_eq!(support.len(), 1);
                assert_eq!(
                    *support[0].probability,
                    crate::certificate::exact_ops::whole(&1_i64.into(), &exec).unwrap()
                );
                assert_eq!(support[0].predecessor, Some((0, 0)));
                assert_eq!(support[0].states.len(), 2);

                let one = crate::certificate::exact_ops::whole(&1_i64.into(), &exec).unwrap();
                let two = crate::certificate::exact_ops::whole(&2_i64.into(), &exec).unwrap();
                for draw in &mut action.draws {
                    draw.probability = crate::certificate::exact_ops::rational(
                        filament_exact::RationalArithmetic::Divide(&one, &two),
                        &exec,
                    )
                    .unwrap();
                }
                let cells = timing
                    .advance(&timed, &mut exec, &root, 1, &[&action])
                    .expect("the checker completes the impossible support census");
                assert!(
                    cells.is_empty(),
                    "a missing positive draw leaves no common cell"
                );
            },
        );
    }

    #[trace("FR-1012-AC-15", "FR-327-AC-5")]
    #[test]
    fn independent_event_reader_preserves_undefined_before_window_and_after_truth() {
        use fsl_eval::simulation::model::{read_prepared_plan_clause, ClauseSource};
        use fsl_eval::temporal::{TemporalOutcome, TemporalPosition};
        let profile =
            "profile positions = \"filament.temporal.event-position.false-extension/v1\";\n";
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
                assert_eq!(
                    next_states.len(),
                    1,
                    "the authored inc post has exactly one successor"
                );
                let (_, next) = next_states.pop().expect("the authored inc reaches value 2");
                let states = [initial, next];
                let clause = &system
                    .source_package()
                    .unwrap()
                    .checked()
                    .temporal_clauses()[0];
                let root = crate::exec_fixture::Root::new();
                let mut exec = root.ctx();
                let instances = system
                    .instances(&clause.clause().over().1, exec.bounds(), exec.builder())
                    .unwrap();
                let letters = system
                    .prepare_plan_clause_letters(ClauseSource::Source(clause), &mut exec)
                    .unwrap();
                let original = read_prepared_plan_clause::<RuleStop>(
                    &letters, &instances, &states, true, &mut exec,
                )
                .unwrap();
                let checked = super::super::event_window::read(
                    &letters, &instances, &states, true, &mut exec,
                )
                .unwrap();
                match (expected, original, checked) {
                    (
                        Some(position),
                        TemporalOutcome::Undefined(original),
                        TemporalOutcome::Undefined(checked),
                    ) => {
                        assert_eq!(original.at, TemporalPosition::new(position));
                        assert_eq!(checked, original);
                    }
                    (
                        None,
                        TemporalOutcome::Violated { at: original },
                        TemporalOutcome::Violated { at: checked },
                    ) => {
                        assert_eq!(original, TemporalPosition::new(0));
                        assert_eq!(checked, original);
                    }
                    other => {
                        panic!("the checker and native reader disagree for {formula}: {other:?}")
                    }
                }
            });
        }
    }

    #[trace("FR-1051-AC-4", "FR-1011-AC-2", "FSpec-FR-806-AC-3")]
    #[test]
    #[ignore = "QSL-4939: StopRecord no longer exposes the bound details this test asserts; no public replacement exists"]
    fn independent_source_selection_funds_ownership_before_copy_and_refuses_non_reference() {
        use crate::exec_fixture::Root;
        use filament_exact::CancelCause;

        use crate::certificate::subject::checked_subject;
        let profiles = "profile t = \"filament.temporal.infinite-trace/v1\";\nprofile positions = \"filament.temporal.event-position.false-extension/v1\";\nmodel Other = \"example/other-counter\";\n";
        let declarations = r#"type Lengths = Int[0,1];
record Local { qty: Integer; }
synthesis Reach using v grammar M::Counter domain Lengths satisfies { true };
temporal Good using t over (c: M::Counter) clock "model-steps" on origin { always holds(c.value >= 0) }
temporal Different using t over (c: Other::Counter) clock "model-steps" on origin { always holds(c.value >= 0) }
temporal NonReference using positions over (c: Local) clock "events" on origin { always[0,1] holds(c.qty >= 0) }
"#;
        with_counter_subject(
            declarations,
            Default::default(),
            profiles,
            true,
            |request, system, _initial| {
                let package = system.source_package().unwrap();
                let synthesis = &package.checker_record().syntheses()[0];
                let policies = package.checked().temporal_clauses();
                let policy = |name| {
                    policies
                        .iter()
                        .find(|node| node.clause().name() == name)
                        .unwrap()
                };
                let subject = checked_subject(request, Vec::new()).expect("the source subject");
                let direct =
                    |selection: &PlanCertificateSelection<'_>,
                     check_work: u64,
                     exec: &mut EvalContext<'_>| {
                        let mut transport = transport(Vec::new());
                        transport.config.max_check_work = check_work;
                        check_plan_certificate(PlanCertificateCheckRequest {
                        subject: &subject,
                        selection,
                        transport,
                        budget: fsl_foundation::budget::Budget::from_settings(
                            &filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &Cancel::new(),
                        ),
                        plan_value: None,
                    }, exec)
                    .expect_err("the requested selection must refuse before checking proof entries")
                    };
                let good = [policy("Good"); 32];
                let selected = SourcePlanSelection::new(package, synthesis, &good);

                // A visit bound the selection overruns is a search-limit stop,
                // never a verdict.
                let root = Root::new();
                let mut exec = root.ctx();
                let stop = checked_source_selection(package, &selected, &mut exec, 1).unwrap_err();
                let PlanStopCause::Stopped(record) = stop else {
                    panic!("the selection must retain its first stop: {stop:?}");
                };
                let _ = record;

                let cancel = Cancel::new();
                cancel.cancel(CancelCause::Deadline);
                let root = Root::with_cancel(&cancel);
                let mut exec = root.ctx();
                let stop =
                    checked_source_selection(package, &selected, &mut exec, 1 << 20).unwrap_err();
                assert!(matches!(
                    stop,
                    PlanStopCause::Cancelled(CancelCause::Deadline)
                ));
                let selected = PlanCertificateSelection::Source(selected);
                assert!(matches!(
                    direct(&selected, 1 << 20, &mut exec),
                    PlanStopCause::Cancelled(CancelCause::Deadline)
                ));
                let root = Root::new();
                let mut exec = root.ctx();
                assert!(matches!(
                    direct(&selected, 1, &mut exec),
                    PlanStopCause::Stopped(_)
                ));
                for name in ["NonReference", "Different"] {
                    let refused = [policy(name)];
                    let invalid = PlanCertificateSelection::Source(SourcePlanSelection::new(
                        package, synthesis, &refused,
                    ));
                    let error = direct(&invalid, 1 << 20, &mut exec);
                    assert!(
                        matches!(error, PlanStopCause::NativeFailure(failure)
                    if matches!(&*failure, PlanSearchError::CheckerInput(reason) if reason.contains("over type"))),
                        "{name}"
                    );
                }
            },
        );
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
                            &crate::exec_fixture::Root::new().ctx(),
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
                    let exec_root = crate::exec_fixture::Root::new();
                    let mut exec = exec_root.ctx();
                    let mut rules = make_rules(system);
                    let checked = check_with_rules(
                        system,
                        &mut rules,
                        PlanLengths::new(0, 0).unwrap(),
                        input,
                        &mut exec,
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
                        &crate::exec_fixture::Root::new().ctx(),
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
                            let exec_root = crate::exec_fixture::Root::new();
                            let mut exec = exec_root.ctx();
                            let mut reader = super::super::reader::CheckedPlanReader::new(
                                package,
                                &package.checker_record().syntheses()[0],
                                system,
                                vec![&package.checked().temporal_clauses()[0]],
                                &mut exec,
                                1 << 20,
                            )
                            .unwrap();
                            let actual = reader.policy_start(0, &initial, &mut exec);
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
            let exec_root = crate::exec_fixture::Root::new();
            let mut exec = exec_root.ctx();
            let mut check = |transport| {
                check_with_rules(
                    system,
                    &mut make_rules(system),
                    fixture_lengths(),
                    transport,
                    &mut exec,
                    None,
                )
                .expect("a closure verdict")
            };
            assert_eq!(
                check(two_entry_transport(system, initial.clone())),
                PlanCertificateOutcome::Accepted
            );
            let mut raised_minimum = two_entry_transport(system, initial.clone());
            raised_minimum.config.min_length = 1;
            assert_eq!(
                check(raised_minimum),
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
                let exec_root = crate::exec_fixture::Root::new();
                let mut exec = exec_root.ctx();
                let mut rules = make_rules(system);
                let stop = check_with_rules(
                    system,
                    &mut rules,
                    fixture_lengths(),
                    input,
                    &mut exec,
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
            let exec_root = crate::exec_fixture::Root::new();
            let mut exec = exec_root.ctx();
            let mut rules = make_rules(system);
            let outcome = check_with_rules(
                system,
                &mut rules,
                fixture_lengths(),
                input,
                &mut exec,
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
    fn a_deadline_stops_the_checker_without_a_verdict() {
        use crate::exec_fixture::Root;
        use filament_exact::CancelCause;

        with_system("", |system, initial| {
            let input = two_entry_transport(system, initial);
            let mut rules = make_rules(system);
            let cancel = Cancel::new();
            let root = Root::with_cancel(&cancel);
            let mut exec = root.ctx();
            cancel.cancel(CancelCause::Deadline);
            let stop = check_with_rules(
                system,
                &mut rules,
                fixture_lengths(),
                input,
                &mut exec,
                None,
            )
            .expect_err("a deadline must not become a verdict");
            assert!(matches!(
                stop,
                PlanCertificateCheckStop::Cancelled(CancelCause::Deadline)
            ));
        });
    }

    #[test]
    #[trace("FR-755-AC-2", "FR-1012-AC-19")]
    fn the_check_work_bound_stops_the_checker_without_a_verdict() {
        use crate::exec_fixture::Root;

        with_system("", |system, initial| {
            let mut input = two_entry_transport(system, initial);
            input.config.max_check_work = 1;
            let mut rules = make_rules(system);
            let root = Root::new();
            let mut exec = root.ctx();
            let stop = check_with_rules(
                system,
                &mut rules,
                fixture_lengths(),
                input,
                &mut exec,
                None,
            )
            .expect_err("the second entry visit exceeds the bound");
            assert!(matches!(
                stop,
                PlanCertificateCheckStop::LimitReached { value: 1, .. }
            ));
        });
    }

    #[test]
    #[trace("TC-2105", "FR-755-AC-2")]
    fn invalid_transport_limits_are_refused_without_panicking() {
        with_system("", |system, initial| {
            let mut input = transport(vec![entry(system, initial, 0, None)]);
            input.config.max_check_work = 0;
            let exec_root = crate::exec_fixture::Root::new();
            let mut exec = exec_root.ctx();
            let mut rules = make_rules(system);
            let Err(PlanCertificateCheckStop::NativeFailure(failure)) = check_with_rules(
                system,
                &mut rules,
                fixture_lengths(),
                input,
                &mut exec,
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
            let exec_root = crate::exec_fixture::Root::new();
            let mut exec = exec_root.ctx();

            let mut dropped = two_entry_transport(system, initial.clone());
            dropped.entries[0].successors.clear();
            let mut rules = make_rules(system);
            let zero = crate::certificate::exact_ops::whole(&0_i64.into(), &exec).unwrap();
            assert_eq!(
                check_with_rules(
                    system,
                    &mut rules,
                    fixture_lengths(),
                    dropped,
                    &mut exec,
                    None
                )
                .expect("drop is a verdict"),
                PlanCertificateOutcome::Rejected {
                    rule: PlanCertificateRule::Closure,
                    entry: 0,
                }
            );

            let mut forged_state = two_entry_transport(system, initial.clone());
            forged_state.entries[1].state = forged_state.entries[0].state.clone();
            let mut rules = make_rules(system);
            assert_eq!(
                check_with_rules(
                    system,
                    &mut rules,
                    fixture_lengths(),
                    forged_state,
                    &mut exec,
                    None
                )
                .expect("forged state is a verdict"),
                PlanCertificateOutcome::Rejected {
                    rule: PlanCertificateRule::Closure,
                    entry: 1,
                }
            );

            let mut cycle = two_entry_transport(system, initial.clone());
            cycle.entries[1].parent.as_mut().expect("child parent").0 = 1;
            let mut rules = make_rules(system);
            assert_eq!(
                check_with_rules(
                    system,
                    &mut rules,
                    fixture_lengths(),
                    cycle,
                    &mut exec,
                    None
                )
                .expect("cycle is a verdict"),
                PlanCertificateOutcome::Rejected {
                    rule: PlanCertificateRule::Closure,
                    entry: 0,
                }
            );

            let mut accumulated = two_entry_transport(system, initial.clone());
            accumulated.objective = CertificateObjective::StepSum;
            accumulated.entries[1].key.accumulated =
                Some(crate::certificate::exact_ops::whole(&999_i64.into(), &exec).unwrap());
            let mut rules = make_rules(system);
            assert_eq!(
                check_with_rules(
                    system,
                    &mut rules,
                    fixture_lengths(),
                    accumulated,
                    &mut exec,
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
            initial_value.entries[0].value =
                Some(crate::certificate::exact_ops::whole(&(-5_i64).into(), &exec).unwrap());
            initial_value.entries[1].value = None;
            let mut rules = make_rules(system);
            assert_eq!(
                check_with_rules(
                    system,
                    &mut rules,
                    fixture_lengths(),
                    initial_value,
                    &mut exec,
                    Some(&zero),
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
            let mut rules = make_rules(system);
            assert_eq!(
                check_with_rules(
                    system,
                    &mut rules,
                    fixture_lengths(),
                    policy_states,
                    &mut exec,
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
