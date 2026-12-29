// SPDX-License-Identifier: AGPL-3.0-or-later
//! Verification-plan execution between analysis and monitoring (FR-753).
//!
//! The coordinator preserves source ordering in its output, while running
//! prerequisites before dependents. It never selects a negotiated engine.

use fsl_semantics::check::capability_wire;
use std::collections::BTreeMap;
use std::num::NonZeroU64;

use filament_checked::model::capability::Capability;
use filament_exact::Cancel;
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded, InternalFault};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_foundation::diagnostic::{StageFailure, Staged};
use fsl_foundation::RequestIndex;
use fsl_package::verification_plan::{
    validate_verification_plan, VerificationPlan, VerificationPlanNode, VerificationPlanRefusal,
};
use fsl_package::CheckedPackage;
use fsl_replay::{TerminalRecord, TerminalValue};
use fsl_route::request::ExtentClassification;
use fsl_route::{CandidateOutcome, EvidenceKind, ItemEvidence, Registry};
use ix_trace_rs::implements;

use crate::analyze::document::Negotiate;
use crate::analyze::{
    AnalyzeLimits, AnalyzeRequest, ClaimItem, Engines, HybridItem, ItemForm, NegotiatedItem,
    ProbabilisticItem, ProbabilisticLimits, SourceProvision, SubjectBinding, TemporalItem,
};

mod input;
pub use input::{PackagePlanInput, PlanPackage, ResolvedPlan};

/// Request inputs, with a separate admitted snapshot binding for each step.
///
/// `bindings` also supplies the domain packages, documents and finite key
/// universes used by the existing analyze and simulation entry points.
/// Bounds retain absence: the coordinator never supplies a generation default.
pub struct PlanInputs<'a> {
    /// The caller's standard named backend, applied only to negotiated steps.
    pub backend: Option<fsl_foundation::BackendId>,
    /// Options of that explicitly named backend.
    pub backend_options: BTreeMap<String, String>,
    /// Per-step subject bindings, indexed by authored step name.
    pub bindings: BTreeMap<String, SubjectBinding<'a>>,
    /// Source bytes under the package's declared labels.
    pub provision: SourceProvision,
    /// The request's generation seed, absent when omitted.
    pub seed: Option<u64>,
    /// The request's model-based trace bound.
    pub max_trace_length: Option<u64>,
    /// The request's unbounded-value generation size.
    pub max_value_bits: Option<u64>,
    /// Which of a step's proofs settle `proved` (FSL FR-1052).
    pub certification: fsl_replay::CertificationPolicy,
}

/// A whole-plan preflight refusal; no step has executed.
#[derive(Debug, thiserror::Error)]
pub enum PlanRefusal {
    /// A local domain name has no declaration in its admitted declaring document.
    #[error("domain {package}::{name} at {pointer}: domain-declaration-not-retained")]
    UnavailableDomainDeclaration {
        /// Original domain node pointer relative to the selected plan document.
        pointer: String,
        /// Actual admitted declaring package.
        package: String,
        /// Requested local declaration spelling, without asserted alias authority.
        name: String,
    },
    /// The original package input stopped whole-plan preflight before dispatch.
    #[error("package {package} plan input preparation stopped: {failure}")]
    PackageInput {
        /// Actual admitted package owner.
        package: String,
        /// Original native or selection failure.
        failure: Box<fsl_eval::simulation::model::PendingPackageForm>,
    },
    /// A malformed selected reference in the admitted document.
    #[error("invalid plan member {pointer}: {reason}")]
    InvalidMember {
        /// Pointer relative to the selected document.
        pointer: String,
        /// The required fact the document did not name.
        reason: String,
    },
    /// The strict plan reader's refusal, including package identity mismatch.
    #[error(transparent)]
    Reader(#[from] VerificationPlanRefusal),
    /// None of the consuming models admits the supplied initial state.
    #[error("no consuming model admits initial: {0:?}")]
    Initial(fsl_semantics::model::observation::AdmissionFailure),
    /// An absent generation bound, naming the first consuming step.
    #[error("missing {member} consumed by step {step}")]
    MissingMember {
        /// The absent member.
        member: &'static str,
        /// First consumer in source order.
        step: String,
    },
    /// The simulation output owner refused a path, field or trace charge.
    #[error("plan simulation output admission failed: {0}")]
    OutputAdmission(fsl_foundation::budget::OutputAdmissionFailure),
    /// A bounded model-based preflight operation stopped.
    #[error("model-based plan preflight stopped: {0:?}")]
    Stopped(fsl_foundation::stop_record::StopRecord),
    /// The model-based preflight could not classify the requested value domain.
    #[error("model-based plan preflight refused: {0}")]
    ModelBasedTest(Box<fsl_eval::simulation::model::ModelBasedTestError>),
}

impl CatalogCoded for PlanRefusal {
    #[implements("FR-255-AC-68")]
    #[implements("FR-1039-AC-22", "FR-753-AC-11")]
    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        match self {
            Self::UnavailableDomainDeclaration {
                pointer,
                package,
                name,
            } => Some(BTreeMap::from([
                ("pointer", pointer.clone()),
                ("package", package.clone()),
                ("name", name.clone()),
            ])),
            Self::PackageInput { failure, .. } => failure.catalog_fields(),
            Self::InvalidMember { pointer, reason } => Some(BTreeMap::from([
                ("pointer", pointer.clone()),
                ("reason", reason.clone()),
            ])),
            Self::MissingMember { member, step } => Some(BTreeMap::from([
                ("member", (*member).to_owned()),
                ("step", step.clone()),
            ])),
            Self::Reader(VerificationPlanRefusal::PackageIdentityMismatch { expected, actual }) => {
                Some(BTreeMap::from([
                    ("expected", expected.clone()),
                    ("actual", actual.clone()),
                ]))
            }
            Self::Reader(VerificationPlanRefusal::InvalidDocument { .. }) => None,
            Self::OutputAdmission(failure) => failure.catalog_fields(),
            Self::Stopped(_) | Self::ModelBasedTest(_) => None,
            Self::Initial(failure) => match failure {
                fsl_semantics::model::observation::AdmissionFailure::Refused(record)
                | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => {
                    Some(record.fields.clone().into_iter().collect())
                }
                fsl_semantics::model::observation::AdmissionFailure::Fault(fault) => {
                    Some(BTreeMap::from([
                        ("stage", fault.stage().to_owned()),
                        ("invariant", fault.invariant().to_owned()),
                    ]))
                }
                fsl_semantics::model::observation::AdmissionFailure::Stopped(_)
                | fsl_semantics::model::observation::AdmissionFailure::Recorded(_) => None,
            },
        }
    }
    #[implements("FR-255-AC-68")]
    #[implements("FR-1039-AC-22", "FR-753-AC-11")]
    fn catalog_code(&self) -> CatalogCode {
        match self {
            Self::UnavailableDomainDeclaration { .. } => {
                CatalogCode::new("unknown_required_feature", "unsupported-feature")
            }
            Self::PackageInput { failure, .. } => failure.catalog_code(),
            Self::InvalidMember { .. } => {
                CatalogCode::new("invalid_runtime_input", "invalid-value")
            }
            Self::MissingMember { .. } => {
                CatalogCode::new("invalid_runtime_input", "missing-member")
            }
            Self::Reader(_) => CatalogCode::new("invalid_runtime_input", "invalid-value"),
            Self::OutputAdmission(failure) => failure.catalog_code(),
            Self::Stopped(stop) => stop_catalog(stop),
            Self::ModelBasedTest(failure) => failure.catalog_code(),
            Self::Initial(failure) => match failure {
                fsl_semantics::model::observation::AdmissionFailure::Refused(record)
                | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => {
                    record.catalog
                }
                fsl_semantics::model::observation::AdmissionFailure::Fault(fault) => {
                    fault.catalog_code()
                }
                fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => {
                    crate::provider::stop_catalog(stop)
                }
                fsl_semantics::model::observation::AdmissionFailure::Recorded(record) => {
                    stop_catalog(record)
                }
            },
        }
    }
}

fn stop_catalog(stop: &fsl_foundation::stop_record::StopRecord) -> CatalogCode {
    match stop.cause {
        fsl_foundation::stop_record::StopCause::Cancelled
        | fsl_foundation::stop_record::StopCause::Deadline => {
            CatalogCode::new("cancelled", "caller-cancelled")
        }
        fsl_foundation::stop_record::StopCause::ValueLimit
        | fsl_foundation::stop_record::StopCause::StorageLimit
        | fsl_foundation::stop_record::StopCause::SearchLimit
        | fsl_foundation::stop_record::StopCause::LiveFrames
        | fsl_foundation::stop_record::StopCause::InputLimit => {
            CatalogCode::new("resource_exhausted", "insufficient-next-charge")
        }
    }
}

/// A `measured` step's FSpec FR-409 decision, read from its FR-410 verdict.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlanDecision {
    /// The measurement met its acceptance bound.
    Accepted,
    /// The measurement missed it.
    Rejected,
    /// The measurement decided nothing.
    Undecided,
}

/// Closed FR-824 status: the FR-331 result vocabulary plus `blocked`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlanStatus {
    /// A proof.
    Proved,
    /// A counterexample.
    Refuted,
    /// Generated tests evaluated successfully.
    Tested,
    /// A statistical verdict, with the decision its record carries.
    Measured(PlanDecision),
    /// No conclusive result.
    Inconclusive,
    /// No supporting engine or capability.
    Unsupported,
    /// The item declined execution.
    Declined,
    /// A budget or cancellation stopped execution.
    Incomplete,
    /// An internal failure.
    Failed,
    /// An unsatisfied prerequisite prevented execution.
    Blocked,
}

impl PlanStatus {
    /// Whether a step requiring this one may run (FSpec FR-824 "Outcome
    /// document"): `proved`, `tested`, or `measured` with decision
    /// `accepted`.
    #[must_use]
    pub const fn satisfies_requires(self) -> bool {
        matches!(
            self,
            Self::Proved | Self::Tested | Self::Measured(PlanDecision::Accepted)
        )
    }
}

/// A step's native result, without converting simulation runs into a proof.
#[derive(Debug)]
pub enum PlanResult {
    /// Original tester input failure, consumed once by the request writer.
    /// Original package adapter failure, consumed once by the command writer.
    PackageRefused {
        /// The step's original source position.
        request_index: RequestIndex,
        /// The original native failure, consumed by the final output owner once.
        failure: Option<Box<crate::analyze::document::PackageRunError>>,
    },
    /// The negotiated item's FR-331 terminal record.
    Analysis(Box<TerminalRecord>),
    /// The simulation item's FR-181 runs.
    Simulation(serde_json::Value),
    /// The simulation's original native failure, retaining its point and request.
    NativeEvaluation(fsl_eval::simulation::model::ClauseOutcome),
    /// The simulation's original native failure retained by a shared finding.
    NativeEvaluationShared(std::sync::Arc<fsl_eval::simulation::model::ClauseOutcome>),
    /// The original native execution refusal; its canonical diagnostic remains available.
    AnalyzeRefused(crate::analyze::AnalyzeRefusal),
    /// The original runtime output conversion failed; no partial runs are published.
    ReferenceOutput(Box<fsl_replay::ReferenceOutputError>),
    /// The FR-752 entry's FR-190 record, whose `result` and `cause` carry
    /// the step's FR-331 settlement.
    ModelBasedTest(Box<fsl_eval::simulation::model::ModelBasedTestRecord>),
    /// A step that ran no engine: the FR-752 entry refused its request, or
    /// the step names no bound for a method with no unbounded extent.
    NotRun {
        /// The FR-805 catalog code.
        code: &'static str,
        /// The catalog cause.
        cause: &'static str,
        /// The request member at fault.
        member: &'static str,
        /// Original requires-bound domains, retained for the request writer.
        details: Option<fsl_eval::simulation::RequiresBound>,
    },
}

/// One node's five-member disposition. The step name is held by `PlanOutcome`.
#[derive(Debug)]
pub struct PlanDisposition {
    /// Closed FR-331 status or `blocked`.
    pub status: PlanStatus,
    /// Authored method.
    pub method: String,
    /// Produced evidence kind, never substituted for another kind.
    pub evidence: Option<String>,
    /// First unsatisfied prerequisite in source order.
    pub blocked_by: Option<String>,
    /// The step's native result; absent on a blocked step.
    pub result: Option<PlanResult>,
}

/// One disposition per node in source order; the coordinator renders nothing.
#[derive(Debug)]
pub struct PlanOutcome {
    /// The originating request owner after all step execution.
    pub output_admission: fsl_foundation::budget::OutputAdmission,
    /// Authored step names paired with their dispositions.
    pub dispositions: Vec<(String, PlanDisposition)>,
}

/// Run the selected plan, checking its identity before any request inputs.
///
/// # Errors
/// Returns a whole-plan `PlanRefusal` before any step runs. Internal engine
/// adapter failures remain stage failures.
#[implements("FR-753-AC-5", "FSpec-FR-331-AC-87")]
#[implements("FR-753-AC-9", "FR-753-AC-10", "FR-753-AC-11")]
pub fn execute_plan(
    plan: &ResolvedPlan<'_>,
    inputs: &PlanInputs<'_>,
    engines: &Engines,
    negotiate: &mut dyn Negotiate,
    limits: &AnalyzeLimits,
    cancel: &Cancel,
) -> Result<Staged<PlanOutcome>, StageFailure<PlanRefusal>> {
    let consumers = plan_consumers(plan, inputs, limits, cancel)?;
    if inputs.max_trace_length.is_none() {
        if let Some(step) = consumers.max_trace_length.first().cloned() {
            return Err(StageFailure::Refused(PlanRefusal::MissingMember {
                member: "max_trace_length",
                step,
            }));
        }
    }
    if inputs.max_value_bits.is_none() {
        if let Some(step) = consumers.max_value_bits.first().cloned() {
            return Err(StageFailure::Refused(PlanRefusal::MissingMember {
                member: "max_value_bits",
                step,
            }));
        }
    }
    let mut registry = Registry::new();
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .map_err(|_| plan_fault("engine-registration"))?;
    }
    let mut execution = Execution {
        plan,
        inputs,
        consumers: &consumers,
        engines,
        registry: &registry,
        negotiate,
        limits,
        cancel,
    };
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: limits.subject.emit.projected_nodes,
        },
    );
    let dispositions = settle_in_order(plan, &plan.order, |index| {
        execution.run_step(&plan.nodes[index], index, &mut output_owner)
    })?;
    Ok(Staged::new(PlanOutcome {
        dispositions,
        output_admission: output_owner,
    }))
}

/// FSpec FR-824 "Outcome document": settle each node in `order` (every
/// prerequisite before its dependents). A node whose `requires`
/// prerequisite is not satisfied is `blocked` by the first such prerequisite
/// in source order and is never handed to `run`, so it is not negotiated and
/// runs no engine; every other node is settled by `run`. The dispositions
/// come back in source order.
fn settle_in_order(
    plan: &VerificationPlan,
    order: &[usize],
    mut run: impl FnMut(usize) -> Result<PlanDisposition, StageFailure<PlanRefusal>>,
) -> Result<Vec<(String, PlanDisposition)>, StageFailure<PlanRefusal>> {
    let mut settled: BTreeMap<usize, PlanDisposition> = BTreeMap::new();
    for &index in order {
        let node = plan
            .nodes
            .get(index)
            .ok_or_else(|| plan_fault("plan-order"))?;
        let blocked = plan.nodes.iter().enumerate().find(|(at, prerequisite)| {
            plan.edges
                .iter()
                .any(|edge| edge.from == node.name && edge.to == prerequisite.name)
                && settled
                    .get(at)
                    .is_some_and(|step| !step.status.satisfies_requires())
        });
        let disposition = if let Some((_, prerequisite)) = blocked {
            PlanDisposition {
                status: PlanStatus::Blocked,
                method: node.method.name.clone(),
                evidence: None,
                blocked_by: Some(prerequisite.name.clone()),
                result: None,
            }
        } else {
            run(index)?
        };
        settled.insert(index, disposition);
    }
    settled
        .into_iter()
        .map(|(index, disposition)| {
            let node = plan
                .nodes
                .get(index)
                .ok_or_else(|| plan_fault("plan-order"))?;
            Ok((node.name.clone(), disposition))
        })
        .collect()
}

/// The steps, in source order, that consume each request input (FSpec
/// FR-824 "Request"); empty when no step consumes it.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PlanConsumers {
    /// Each `model_check`, `model_based_test`, `simulate` or
    /// `contract_check` step whose claim's subject is a state model.
    pub initial: Vec<String>,
    /// State-model tester steps that can consume a population universe.
    pub state_tester_universe: Vec<String>,
    /// Each `model_based_test` or `probabilistic_statistical` step.
    pub seed: Vec<String>,
    /// Each `model_based_test` step whose claim's subject is a state model.
    pub max_trace_length: Vec<String>,
    /// Each tester that requires the value bound.
    pub max_value_bits: Vec<String>,
    /// A tester whose generation domain is unsupported independently of the bound.
    pub allows_unused_value_bits: bool,
}

/// The steps of `plan` that consume each request input, admitting each
/// consuming step's `initial` snapshot for its model on the way.
///
/// The request reader (FR-1038) closes the member set with this before it
/// runs the plan, and [`execute_plan`] checks a direct caller's inputs with
/// it.
///
/// # Errors
///
/// [`PlanRefusal::Initial`] when a supplied `initial` is admitted by no
/// consuming step's model; a stage fault when a step names a claim the
/// package does not hold.
#[ix_trace_rs::string_edge]
#[implements("FR-1038-AC-2", "FR-1038-AC-4", "FR-753-AC-8")]
pub fn plan_consumers(
    plan: &ResolvedPlan<'_>,
    inputs: &PlanInputs<'_>,
    limits: &AnalyzeLimits,
    cancel: &Cancel,
) -> Result<PlanConsumers, StageFailure<PlanRefusal>> {
    let root = limits.route_root(cancel);
    let mut exec = root.exec();
    let input = plan.model_input();
    let mut consumers = PlanConsumers::default();
    let mut admitted_initial = false;
    let mut initial_failure = None;
    for node in &plan.nodes {
        let tester = node.method.name == "model_based_test";
        let (_, _, state_subject) = plan.selected(node);
        if tester || node.method.name == "probabilistic_statistical" {
            consumers.seed.push(node.name.clone());
        }
        if state_subject {
            consumers.initial.push(node.name.clone());
        }
        if tester && state_subject {
            consumers.state_tester_universe.push(node.name.clone());
            consumers.max_trace_length.push(node.name.clone());
        }
        let value_bits = match &plan.owner {
            PlanPackage::Source(package) => {
                tester
                    && node.bound.is_some()
                    && !state_subject
                    && value_clause_consumes_bits(package, plan.selected(node).1, &exec)?
            }
            PlanPackage::Package(_) => tester && !state_subject && plan.consumes_bits(node),
        };
        if value_bits {
            consumers.max_value_bits.push(node.name.clone());
        }
        let Some(binding) = inputs.bindings.get(&node.name) else {
            continue;
        };
        if !state_subject {
            continue;
        }
        use fsl_eval::simulation::model::{ModelBasedTestValueBits, ModelSystem};
        let bounded_tester = tester && node.bound.is_some();
        let simulation = crate::analyze::request::simulation(&input, binding, limits);
        let system = if bounded_tester {
            ModelSystem::for_model_based_test_in_model(simulation, &node.domain.package, &mut exec)
        } else {
            ModelSystem::over_model(simulation, &node.domain.package, &mut exec)
        };
        match system {
            Ok(system) => {
                admitted_initial |= !binding.initial.is_empty();
                if bounded_tester {
                    let bound = system
                        .model_based_test_value_bits(&exec)
                        .or_else(|failure| {
                            if value_bits_interrupted(&failure) {
                                Ok(ModelBasedTestValueBits::Unsupported)
                            } else {
                                Err(failure)
                            }
                        })
                        .map_err(|failure| match failure {
                            fsl_eval::simulation::model::ModelBasedTestError::Fault(fault) => {
                                StageFailure::Fault(fault)
                            }
                            fsl_eval::simulation::model::ModelBasedTestError::Stopped(stop) => {
                                StageFailure::Stopped(*stop)
                            }
                            failure => StageFailure::Refused(PlanRefusal::ModelBasedTest(
                                Box::new(failure),
                            )),
                        })?;
                    match bound {
                        ModelBasedTestValueBits::Required => {
                            consumers.max_value_bits.push(node.name.clone());
                        }
                        ModelBasedTestValueBits::Unsupported => {
                            consumers.allows_unused_value_bits = true;
                        }
                        ModelBasedTestValueBits::Unused => {}
                    }
                }
            }
            // An interrupted admission decides nothing about the snapshot:
            // the step it belongs to settles the stop.
            Err(cause) if admission_interrupted(&cause) => admitted_initial = true,
            Err(cause) if !binding.initial.is_empty() => {
                initial_failure.get_or_insert(cause);
            }
            Err(_) => {}
        }
    }
    if !admitted_initial {
        if let Some(cause) = initial_failure {
            return Err(StageFailure::Refused(PlanRefusal::Initial(cause)));
        }
    }
    Ok(consumers)
}

/// Whether reading a tester's value bits met a cancel or deadline: as its
/// own stop from the classification, or as the expansion's record from the
/// member domains read before it.
fn value_bits_interrupted(failure: &fsl_eval::simulation::model::ModelBasedTestError) -> bool {
    use fsl_eval::simulation::model::ModelBasedTestError;
    use fsl_eval::simulation::ExpansionFailure;
    match failure {
        ModelBasedTestError::Stopped(stop) => {
            matches!(**stop, filament_exact::Stop::Cancelled { .. })
        }
        ModelBasedTestError::Expansion(ExpansionFailure::Stopped(record)) => {
            fsl_foundation::stop_record::is_interruption(record)
        }
        _ => false,
    }
}

/// Whether an admission failure is a cancel or deadline interruption.
fn admission_interrupted(failure: &fsl_semantics::model::observation::AdmissionFailure) -> bool {
    use fsl_semantics::model::observation::AdmissionFailure;
    match failure {
        AdmissionFailure::Stopped(filament_exact::Stop::Cancelled { .. }) => true,
        AdmissionFailure::Recorded(record) => matches!(
            record.cause,
            fsl_foundation::stop_record::StopCause::Cancelled
                | fsl_foundation::stop_record::StopCause::Deadline
        ),
        _ => false,
    }
}

fn consumes_initial(
    package: &CheckedPackage,
    node: &VerificationPlanNode,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<bool, filament_exact::Stop> {
    let state_subject = claim(package, node, bounds, storage)?
        .and_then(|claim| {
            crate::claim_family::claim_family(
                package,
                fsl_route::request::ItemKind::Formula,
                &claim,
            )
        })
        .is_some_and(|family| {
            matches!(
                family,
                filament_checked::model::capability::DeclarationFamily::StateModel
                    | filament_checked::model::capability::DeclarationFamily::TemporalTrace
                    | filament_checked::model::capability::DeclarationFamily::RelationClaim
            )
        });
    let frame_subject = node.method.name == "model_based_test" && selected_frame(package, node);
    Ok(frame_subject
        || state_subject
            && matches!(
                node.method.name.as_str(),
                "model_check" | "model_based_test" | "simulate" | "contract_check"
            ))
}

#[implements("FSpec-FR-192-AC-14")]
fn selected_frame(package: &CheckedPackage, node: &VerificationPlanNode) -> bool {
    std::iter::once(package)
        .chain(package.dependencies().values().map(std::sync::Arc::as_ref))
        .flat_map(|candidate| candidate.checker_record().semantic_graph().nodes())
        .any(|selected| {
            node.claim
                .node
                .matches_structural(&fsl_package_base::wire_id::structural_id(&selected.key()))
                && selected.node_tag() == fsl_semantics::check::NodeTag::State
                && selected.semantic_form() == "frame"
        })
}

fn execution_order(plan: &VerificationPlan) -> Result<Vec<usize>, StageFailure<PlanRefusal>> {
    let mut order = Vec::new();
    while order.len() < plan.nodes.len() {
        let next = plan.nodes.iter().enumerate().find(|(index, node)| {
            !order.contains(index)
                && plan
                    .edges
                    .iter()
                    .filter(|edge| edge.from == node.name)
                    .all(|edge| order.iter().any(|at| plan.nodes[*at].name == edge.to))
        });
        let Some((index, _)) = next else {
            return Err(StageFailure::Refused(PlanRefusal::Reader(
                VerificationPlanRefusal::InvalidDocument {
                    reason: "requires cycle".into(),
                },
            )));
        };
        order.push(index);
    }
    Ok(order)
}

#[implements("FSpec-FR-192-AC-13", "FSpec-FR-192-AC-14")]
fn claim(
    package: &CheckedPackage,
    node: &VerificationPlanNode,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<OccurrenceKey>, filament_exact::Stop> {
    let Some(requested_role) = serde_json::to_value(&node.claim.occurrence.role)
        .ok()
        .and_then(|value| value.as_str().map(str::to_owned))
    else {
        return Ok(None);
    };
    for candidate in
        std::iter::once(package).chain(package.dependencies().values().map(std::sync::Arc::as_ref))
    {
        if let Some(found) = candidate
            .checker_record()
            .occurrences(bounds, storage)?
            .find_map(|(key, origin, _)| {
                let structural = fsl_package_base::wire_id::structural_id(&key);
                (node.claim.node.matches_structural(&structural)
                    && requested_role == origin.role().as_str()
                    && origin.ordinal() == node.claim.occurrence.ordinal)
                    .then(|| OccurrenceKey::new(key, origin))
            })
        {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

#[implements("FSpec-FR-192-AC-4")]
fn status(record: &TerminalRecord) -> PlanStatus {
    let mut value = record.value();
    loop {
        return match value {
            TerminalValue::Shared(original) => {
                value = original;
                continue;
            }
            TerminalValue::Proved { .. } | TerminalValue::ProofView(_) => {
                let (basis, _) = value
                    .proof_view()
                    .expect("the checked native proof carrier has a proof view");
                if matches!(basis, fsl_replay::ProofBasis::Checks { success_checks: 0 }) {
                    PlanStatus::Inconclusive
                } else {
                    PlanStatus::Proved
                }
            }
            TerminalValue::Refuted => PlanStatus::Refuted,
            TerminalValue::Tested => PlanStatus::Tested,
            TerminalValue::Computed(_) => PlanStatus::Inconclusive,
            TerminalValue::CheckedStationary { settlement, .. } => match settlement {
                fsl_replay::StationarySettlement::Proved { .. } => PlanStatus::Proved,
                fsl_replay::StationarySettlement::Refuted => PlanStatus::Refuted,
                fsl_replay::StationarySettlement::Rejected(_) => PlanStatus::Inconclusive,
                fsl_replay::StationarySettlement::Incomplete => PlanStatus::Incomplete,
            },
            TerminalValue::Measured(verdict) => PlanStatus::Measured(match verdict.decision {
                fsl_replay::statistical::Decision::Accepted => PlanDecision::Accepted,
                fsl_replay::statistical::Decision::Rejected => PlanDecision::Rejected,
                fsl_replay::statistical::Decision::Undecided(_) => PlanDecision::Undecided,
            }),
            TerminalValue::Declined { .. } => PlanStatus::Declined,
            TerminalValue::Unsupported(_) => PlanStatus::Unsupported,
            TerminalValue::Incomplete(_) | TerminalValue::IncompleteShared(_) => {
                PlanStatus::Incomplete
            }
            TerminalValue::Inconclusive(_) => PlanStatus::Inconclusive,
            TerminalValue::Failed
            | TerminalValue::SpillStorageFailed(_)
            | TerminalValue::ToolFailed(_) => PlanStatus::Failed,
        };
    }
}

/// FR-753 "Dispatch per method": a `model_based_test` step runs on
/// `fsl-eval`'s FR-752 entry, never negotiated. The step's `bound` is
/// `max_cases`; the request's `seed`, `max_trace_length` and
/// `max_value_bits` reach it only where the step consumes them (FSpec
/// FR-824), and a clause over a state model runs from the step's admitted
/// `initial` binding. The FR-190 record is the step's result.
#[implements("FR-752-AC-12", "FR-753-AC-6", "FR-752-AC-13", "FR-753-AC-7")]
#[implements("FR-752-AC-25", "FR-753-AC-10", "FR-753-AC-11")]
#[ix_trace_rs::string_edge]
fn model_based_test(
    plan: &ResolvedPlan<'_>,
    node: &VerificationPlanNode,
    request_index: RequestIndex,
    inputs: &PlanInputs<'_>,
    consumers: &PlanConsumers,
    limits: &AnalyzeLimits,
    cancel: &Cancel,
) -> Result<PlanDisposition, StageFailure<PlanRefusal>> {
    use fsl_eval::simulation::model::{
        run_model_based_test, run_model_based_test_in_model, ModelBasedTestEvidence,
        ModelBasedTestRequest, ModelBasedTestSubject, NativeAdmission,
    };
    let not_run = |code, cause, member| PlanDisposition {
        status: PlanStatus::Unsupported,
        method: node.method.name.clone(),
        evidence: None,
        blocked_by: None,
        result: Some(PlanResult::NotRun {
            code,
            cause,
            member,
            details: None,
        }),
    };
    // FSpec FR-192: a step with no `bound` asks for the method's unbounded
    // extent, and FR-190 has no run without `max_cases`.
    let Some(bound) = node.bound.as_deref() else {
        // FSpec FR-290 pairs `unsupported_projection` with `unbounded-extent`;
        // `requires-bound` is a negotiation outcome a language method never has.
        return Ok(not_run(
            "unsupported_projection",
            "unbounded-extent",
            "bound",
        ));
    };
    let max_cases = bound
        .parse::<u64>()
        .map_err(|_| plan_fault("invalid-method-bound"))?;
    let (_, clause, state_subject) = plan.selected(node);
    let consumes = |steps: &[String]| steps.contains(&node.name);
    let subject = if state_subject {
        let binding = inputs
            .bindings
            .get(&node.name)
            .ok_or_else(|| plan_fault("missing-step-binding"))?;
        Some(ModelBasedTestSubject {
            packages: binding.packages,
            snapshots: binding.snapshots,
            initial: binding.initial.clone(),
            universes: binding.universes.clone(),
        })
    } else {
        None
    };
    let profile = filament_semantic_value::selection::DefinitionRef::new(
        "agent-ix",
        "filament.simulation.sampler/v1",
    )
    .map_err(|_| plan_fault("sampler-identity"))?;
    let request = ModelBasedTestRequest {
        clause: Some(clause.clone()),
        profile,
        seed: inputs.seed.unwrap_or(0),
        max_cases,
        max_trace_length: state_subject.then_some(inputs.max_trace_length).flatten(),
        max_steps: limits.simulation.max_steps,
        max_value_bits: if consumes(&consumers.max_value_bits) {
            inputs.max_value_bits
        } else {
            None
        },
        subject,
        expansion: limits.subject.expansion,
        normalization: limits.subject.normalization,
        observation: limits.subject.observation,
        emit: limits.subject.emit,
        exploration: fsl_eval::simulation::ExplorationLimits {
            max_states: usize::try_from(limits.simulation.max_states).unwrap_or(usize::MAX),
            max_transitions: usize::try_from(limits.simulation.max_transitions)
                .unwrap_or(usize::MAX),
        },
        position_limit: limits.position_limit,
    };
    let root = limits.route_root(cancel);
    let mut exec = root.exec();
    let prepared = match &plan.owner {
        PlanPackage::Package(package) => {
            package
                .model
                .prepare_model_based_target(&request, exec.bounds(), exec.builder())
        }
        PlanPackage::Source(_) => Ok(()),
    };
    let result = prepared.and_then(|()| {
        if state_subject {
            run_model_based_test_in_model(
                plan.tester(),
                &request,
                &node.domain.package,
                &NativeAdmission,
                &mut exec,
            )
        } else {
            run_model_based_test(plan.tester(), &request, &NativeAdmission, &mut exec)
        }
    });
    let record = match result {
        Ok(record) => record,
        Err(fsl_eval::simulation::model::ModelBasedTestError::RequestRefused(refusal)) => {
            // The entry refused the request before any case ran: a refusal
            // as it is outside a plan, never an internal failure.
            let mut settled = not_run(refusal.code, refusal.cause, refusal.member);
            if let Some(PlanResult::NotRun { details, .. }) = settled.result.as_mut() {
                *details = refusal.details;
            }
            // A stop by cancellation or the run's deadline is incomplete.
            settled.status = if refusal.code == "cancelled" {
                PlanStatus::Incomplete
            } else {
                PlanStatus::Declined
            };
            return Ok(settled);
        }
        Err(failure) => {
            return Ok(package_disposition(
                node,
                request_index,
                crate::analyze::document::PackageRunError::ModelTestPreparation(Box::new(failure)),
            ))
        }
    };
    let (status, evidence) = match record.result {
        ModelBasedTestEvidence::Tested => (PlanStatus::Tested, Some("tested")),
        ModelBasedTestEvidence::Refuted => (PlanStatus::Refuted, Some("refutation")),
        ModelBasedTestEvidence::Inconclusive => (PlanStatus::Inconclusive, None),
        ModelBasedTestEvidence::Incomplete => (PlanStatus::Incomplete, None),
        ModelBasedTestEvidence::Failed => (PlanStatus::Failed, None),
        ModelBasedTestEvidence::Unsupported => (PlanStatus::Unsupported, None),
    };
    Ok(PlanDisposition {
        status,
        method: node.method.name.clone(),
        evidence: evidence.map(str::to_owned),
        blocked_by: None,
        result: Some(PlanResult::ModelBasedTest(Box::new(record))),
    })
}

/// The published model-domain position bound, the default of
/// [`AnalyzeLimits::position_limit`].
pub(crate) const MODEL_BASED_POSITIONS: u64 = 10_000;

struct Execution<'a> {
    plan: &'a ResolvedPlan<'a>,
    inputs: &'a PlanInputs<'a>,
    consumers: &'a PlanConsumers,
    engines: &'a Engines,
    registry: &'a Registry,
    negotiate: &'a mut dyn Negotiate,
    limits: &'a AnalyzeLimits,
    cancel: &'a Cancel,
}

impl Execution<'_> {
    #[ix_trace_rs::string_edge]
    #[implements("FR-753-AC-9", "FR-753-AC-10", "FR-753-AC-11")]
    #[implements("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
    fn run_step(
        &mut self,
        node: &VerificationPlanNode,
        index: usize,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<PlanDisposition, StageFailure<PlanRefusal>> {
        let (inputs, engines, registry, negotiate, limits, cancel) = (
            self.inputs,
            self.engines,
            self.registry,
            &mut *self.negotiate,
            self.limits,
            self.cancel,
        );
        if node.method.name == "model_based_test" {
            return model_based_test(
                self.plan,
                node,
                RequestIndex::new(index),
                inputs,
                self.consumers,
                limits,
                cancel,
            );
        }
        let binding = inputs
            .bindings
            .get(&node.name)
            .ok_or_else(|| plan_fault("missing-step-binding"))?;
        let bound = node
            .bound
            .as_deref()
            .map(str::parse::<u64>)
            .transpose()
            .map_err(|_| plan_fault("invalid-method-bound"))?;
        if node.method.name == "simulate" {
            return simulate(
                self.plan,
                node,
                index,
                binding,
                bound,
                limits,
                crate::analyze::ItemControl {
                    cancel,
                    output_owner,
                },
            );
        }
        let unsettled = |status, code, cause, member| PlanDisposition {
            status,
            method: node.method.name.clone(),
            evidence: None,
            blocked_by: None,
            result: Some(PlanResult::NotRun {
                code,
                cause,
                member,
                details: None,
            }),
        };
        if let PlanPackage::Package(package) = &self.plan.owner {
            let (declaring, declaration, callable) = self
                .plan
                .package_selection(node)
                .ok_or_else(|| plan_fault("package-plan-selection"))?;
            let record = crate::analyze::document::settle_plan_step(
                crate::analyze::document::PlanStep {
                    input: package.model,
                    bytes: package.bytes,
                    supply: package.supply,
                    binding,
                    node,
                    claim: self.plan.selected(node).0,
                    declaring,
                    declaration,
                    callable,
                    index: RequestIndex::new(index),
                    backend: inputs.backend.clone(),
                    backend_options: inputs.backend_options.clone(),
                    certification: inputs.certification,
                    seed: inputs.seed,
                    bound,
                },
                engines,
                registry,
                negotiate,
                *limits,
                cancel,
                output_owner,
            );
            return Ok(match record {
                Ok(Some(record)) => analysis_disposition(node, record),
                Ok(None) => unsettled(
                    PlanStatus::Unsupported,
                    "invalid_capability",
                    "inapplicable-kind",
                    "method",
                ),
                Err(failure) => package_disposition(node, RequestIndex::new(index), failure),
            });
        }
        let PlanPackage::Source(package) = &self.plan.owner else {
            return Err(plan_fault("source-plan-owner"));
        };
        let package = *package;
        let (kind, mut form, evidence) = match node.method.name.as_str() {
            "model_check" => (
                Capability::TemporalSatisfaction,
                Some(ItemForm::Temporal(TemporalItem {
                    max_depth: bound
                        .map(usize::try_from)
                        .transpose()
                        .map_err(|_| plan_fault("method-bound-overflow"))?,
                    ..TemporalItem::default()
                })),
                None,
            ),
            "contract_check" => (Capability::OperationContract, None, None),
            "value_check" => (Capability::ValueValidity, None, None),
            "probabilistic_exact" => (
                Capability::ProbabilisticSatisfaction,
                Some(ItemForm::Probabilistic(probabilistic(false, inputs.seed)?)),
                Some(EvidenceKind::Exact),
            ),
            "probabilistic_statistical" => (
                Capability::ProbabilisticSatisfaction,
                Some(ItemForm::Probabilistic(probabilistic(true, inputs.seed)?)),
                Some(EvidenceKind::Statistical),
            ),
            "hybrid_solver" => (
                Capability::TemporalSatisfaction,
                Some(ItemForm::Hybrid(HybridItem::default())),
                None,
            ),
            "schedulability" => (Capability::Schedulability, None, None),
            "replay" => (Capability::FiniteReplay, None, None),
            _ => return Err(plan_fault("unknown-plan-method")),
        };
        let key = self.plan.selected(node).0.clone();
        if let Some(ItemForm::Probabilistic(probability)) = &mut form {
            if probability.evidence == EvidenceKind::Statistical
                && package
                    .checked()
                    .probabilistic_model()
                    .claims()
                    .iter()
                    .any(|claim| {
                        claim.occurrence() == Some(&key)
                            && matches!(
                                claim.form(),
                                filament_checked::model::probabilistic::ProbForm::LongRunFraction { .. }
                            )
                    })
            {
                // FR-189 admits only the regenerative estimator for a
                // long-run fraction; a fixed-sample test cannot decide it.
                probability.method =
                    Some(fsl_replay::statistical::StatisticalMethod::Regenerative {
                        min_cycles: 1,
                    });
            }
        }
        let fairness = package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|clause| clause.identity() == key.node() && clause.claim() == key.origin())
            .map(|clause| clause.clause().fairness().to_vec())
            .unwrap_or_default();
        if let Some(ItemForm::Temporal(temporal)) = &mut form {
            temporal.fairness = fairness.clone();
        }
        let root = limits.route_root(cancel);
        let exec = root.exec();
        let item = ClaimItem::new(
            package,
            RequestIndex::new(index),
            key,
            kind,
            if bound.is_some() {
                ExtentClassification::Bounded
            } else {
                ExtentClassification::Unbounded {
                    finite_bound_available: false,
                }
            },
            exec.bounds(),
            exec.builder(),
        );
        // A method whose kind does not apply to the claim settles that step
        // `unsupported`; its siblings still run (FSpec FR-824).
        let Ok(mut item) = item else {
            return Ok(unsettled(
                PlanStatus::Unsupported,
                "invalid_capability",
                "inapplicable-kind",
                "method",
            ));
        };
        item.form = form;
        item.backend = inputs.backend.clone();
        item.options.backend_options = inputs.backend_options.clone();
        item.options.max_cases = bound.and_then(NonZeroU64::new);
        item.options.required = true;
        let mut candidates = if let Some(evidence) = evidence {
            registry.candidates_for_evidence(
                kind,
                &ItemEvidence::Kind(evidence),
                item.backend.as_ref(),
            )
        } else {
            registry.candidates_for_temporal_dynamics(
                kind,
                item.backend.as_ref(),
                &fairness
                    .iter()
                    .map(|constraint| constraint.kind())
                    .collect(),
                &Default::default(),
                node.method.name == "hybrid_solver",
            )
        };
        let induction = crate::analyze::document::induction::applies(package, &item);
        if induction {
            item.extent = ExtentClassification::Unbounded {
                finite_bound_available: false,
            };
            candidates.restrict_to_induction(|id| registry.descriptor(id));
        }
        if let CandidateOutcome::Candidates(set) = &candidates {
            item.candidates = set.candidates().to_vec();
        }
        let bounds = exec.bounds();
        let (disposition, diagnostic) = negotiate
            .negotiate(&item, &candidates, bounds, exec.builder(), bounds.cancel())
            .map_err(StageFailure::Stopped)?;
        let request = AnalyzeRequest {
            binding: binding.clone(),
            provision: inputs.provision.clone(),
            items: vec![NegotiatedItem {
                item,
                disposition,
                diagnostic,
            }],
            certification: inputs.certification,
            invocation: None,
        };
        let mut analysis = crate::analyze::RunInput::source(package);
        analysis.model = self.plan.model_input();
        let outcome = match crate::analyze::analyze_bound(
            analysis,
            &request.binding,
            &request.provision,
            &request.items,
            &BTreeMap::new(),
            crate::analyze::AnalyzeExecution {
                engines,
                limits,
                cancel,
                certification: inputs.certification,
                source_read: None,
                source_catalog: None,
                checkpoint: &|_| None,
            },
        ) {
            Ok(staged) => staged.into_value(),
            // The item's binding or provision did not admit: that step is
            // declined, and its siblings still run.
            Err(StageFailure::Refused(refusal)) => {
                if let Some(cause) = analyze_refusal_cause(&refusal) {
                    return Ok(unsettled(
                        PlanStatus::Declined,
                        "invalid_runtime_input",
                        cause,
                        "binding",
                    ));
                }
                use filament_semantic_value::catalog::Category;
                let category = refusal
                    .document_for(fsl_replay::Operation::Analyze)
                    .category();
                return Ok(PlanDisposition {
                    status: match category {
                        Category::Refusal => PlanStatus::Declined,
                        Category::Unsupported => PlanStatus::Unsupported,
                        Category::Incomplete => PlanStatus::Incomplete,
                        Category::InternalFailure => PlanStatus::Failed,
                        Category::Success
                        | Category::Violation
                        | Category::Undefined
                        | Category::Pending
                        | Category::Indeterminate
                        | Category::Inconclusive => PlanStatus::Inconclusive,
                    },
                    method: node.method.name.clone(),
                    evidence: None,
                    blocked_by: None,
                    result: Some(PlanResult::AnalyzeRefused(refusal)),
                });
            }
            Err(StageFailure::Stopped(stop)) => return Err(StageFailure::Stopped(stop)),
            Err(_) => return Err(plan_fault("analyze-adapter")),
        };
        let mut record = outcome
            .records
            .into_iter()
            .next()
            .ok_or_else(|| plan_fault("missing-step-record"))?;
        if record.diagnostic()
            == Some(fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code())
        {
            let mut detail = record.diagnostic_detail().cloned().unwrap_or_default();
            if induction {
                detail.extend(crate::analyze::Payload::Induction.detail());
            } else {
                detail.insert("kind".into(), capability_wire(kind).into());
            }
            detail.insert(
                "extent".into(),
                serde_json::Value::String(
                    if bound.is_some() && !induction {
                        "bounded"
                    } else {
                        "unbounded"
                    }
                    .into(),
                ),
            );
            record = record.with_diagnostic_detail(detail);
        }
        Ok(analysis_disposition(node, record))
    }
}

#[ix_trace_rs::string_edge]
fn analysis_disposition(node: &VerificationPlanNode, record: TerminalRecord) -> PlanDisposition {
    let status = status(&record);
    let evidence = match status {
        PlanStatus::Proved | PlanStatus::Refuted | PlanStatus::Measured(_)
            if node.method.name == "probabilistic_exact" =>
        {
            Some("exact")
        }
        PlanStatus::Proved | PlanStatus::Refuted if node.method.name == "hybrid_solver" => {
            Some("solver-result")
        }
        PlanStatus::Proved | PlanStatus::Refuted if node.method.name == "replay" => {
            Some("replay-disposition")
        }
        PlanStatus::Proved => Some(if node.method.name == "replay" {
            "replay-disposition"
        } else {
            "proof"
        }),
        PlanStatus::Refuted => Some("refutation"),
        PlanStatus::Measured(_) => Some("statistical"),
        _ => None,
    }
    .map(str::to_owned);
    PlanDisposition {
        status,
        method: node.method.name.clone(),
        evidence,
        blocked_by: None,
        result: Some(PlanResult::Analysis(Box::new(record))),
    }
}

#[implements("FR-753-AC-11")]
fn package_disposition(
    node: &VerificationPlanNode,
    request_index: RequestIndex,
    failure: crate::analyze::document::PackageRunError,
) -> PlanDisposition {
    use crate::analyze::document::{AnalyzeDocumentError, PackageRunError};
    use fsl_eval::simulation::model::PendingPackageForm;
    let (category, result) = match failure {
        PackageRunError::Document(original) => match original {
            AnalyzeDocumentError::Refused(refusal) => (
                refusal
                    .document_for(fsl_replay::Operation::Analyze)
                    .category(),
                PlanResult::AnalyzeRefused(*refusal),
            ),
            AnalyzeDocumentError::ReferenceOutput(error) => (
                fsl_foundation::Code::from_code(error.catalog_code().code()).map_or(
                    filament_semantic_value::catalog::Category::InternalFailure,
                    |code| code.category(),
                ),
                PlanResult::ReferenceOutput(error),
            ),
            original @ AnalyzeDocumentError::Stopped { .. } => (
                filament_semantic_value::catalog::Category::Incomplete,
                PlanResult::PackageRefused {
                    request_index,
                    failure: Some(Box::new(PackageRunError::from(original))),
                },
            ),
            original => (
                filament_semantic_value::catalog::Category::InternalFailure,
                PlanResult::PackageRefused {
                    request_index,
                    failure: Some(Box::new(PackageRunError::from(original))),
                },
            ),
        },
        failure => {
            use filament_semantic_value::catalog::Category;
            let category = match &failure {
                PackageRunError::ModelTestPreparation(original) => {
                    fsl_foundation::Code::from_code(original.catalog_code().code())
                        .map_or(Category::InternalFailure, |code| code.category())
                }
                PackageRunError::Input(PendingPackageForm::Preparation(original)) => {
                    original.catalog().0.category()
                }
                PackageRunError::ClauseBuild { refusal, .. } => match refusal.as_ref() {
                    fsl_semantics::source::PackageClauseRefusal::Profile(_) => {
                        Category::Unsupported
                    }
                    fsl_semantics::source::PackageClauseRefusal::Horizon(_)
                    | fsl_semantics::source::PackageClauseRefusal::Domains(
                        fsl_semantics::family::ClassifyFailure::Limit(_),
                    ) => Category::Incomplete,
                    _ => Category::InternalFailure,
                },
                PackageRunError::Pending(_)
                | PackageRunError::Input(PendingPackageForm::Form { .. }) => Category::Unsupported,
                PackageRunError::Input(PendingPackageForm::World(original)) if matches!(original.as_ref(), fsl_package::BareSelectionFailure::NativeJoin(native) if native.limit().is_some()) => {
                    Category::Incomplete
                }
                _ => Category::InternalFailure,
            };
            (
                category,
                PlanResult::PackageRefused {
                    request_index,
                    failure: Some(Box::new(failure)),
                },
            )
        }
    };
    use filament_semantic_value::catalog::Category;
    PlanDisposition {
        status: match category {
            Category::Refusal => PlanStatus::Declined,
            Category::Unsupported => PlanStatus::Unsupported,
            Category::Incomplete => PlanStatus::Incomplete,
            Category::InternalFailure => PlanStatus::Failed,
            _ => PlanStatus::Inconclusive,
        },
        method: node.method.name.clone(),
        evidence: None,
        blocked_by: None,
        result: Some(result),
    }
}

fn probabilistic(
    statistical: bool,
    seed: Option<u64>,
) -> Result<ProbabilisticItem, StageFailure<PlanRefusal>> {
    Ok(ProbabilisticItem {
        evidence: if statistical {
            EvidenceKind::Statistical
        } else {
            EvidenceKind::Exact
        },
        limits: if statistical {
            ProbabilisticLimits::Statistical(fsl_replay::statistical::StatisticalLimits::default())
        } else {
            ProbabilisticLimits::Exact(crate::exact_probabilistic::ExactProbLimits::default())
        },
        method: statistical.then_some(fsl_replay::statistical::StatisticalMethod::Okamoto),
        seed: statistical.then_some(seed.unwrap_or(0)),
        sampler: if statistical {
            Some(
                filament_semantic_value::selection::DefinitionRef::new(
                    "agent-ix",
                    "filament.simulation.sampler/v1",
                )
                .map_err(|_| plan_fault("sampler-identity"))?,
            )
        } else {
            None
        },
        max_witnesses: None,
        workers: None,
        symmetry: Vec::new(),
        timed_sampling: None,
    })
}

#[implements("FR-940-AC-61", "FR-277-AC-14")]
#[implements("FR-262-AC-14")]
fn simulate(
    plan: &ResolvedPlan<'_>,
    node: &VerificationPlanNode,
    index: usize,
    binding: &SubjectBinding<'_>,
    bound: Option<u64>,
    limits: &AnalyzeLimits,
    control: crate::analyze::ItemControl<'_>,
) -> Result<PlanDisposition, StageFailure<PlanRefusal>> {
    let crate::analyze::ItemControl {
        cancel,
        output_owner,
    } = control;
    let item = crate::analyze::SimulationItem {
        index: RequestIndex::new(index),
        subject: None,
        settings: crate::analyze::SimulationSelection {
            mode: crate::analyze::SimulationMode::Enumerate,
            seed: None,
            samples: None,
            max_steps: bound.and_then(NonZeroU64::new),
            max_states: None,
            max_state_key_bytes: None,
        },
    };
    use crate::analyze::simulation_item::SimulationFault;
    use filament_semantic_value::catalog::Category;
    let input = plan.model_input();
    let (runs, category) = match crate::analyze::simulation_item::simulate(
        &input,
        binding,
        limits,
        &item,
        cancel,
        output_owner,
        &mut None,
    ) {
        Ok(done) => done,
        // The subject did not admit: that step is declined, and its
        // siblings still run (FSpec FR-824).
        Err(SimulationFault::Binding(_)) => {
            return Ok(PlanDisposition {
                status: PlanStatus::Declined,
                method: node.method.name.clone(),
                evidence: None,
                blocked_by: None,
                result: Some(PlanResult::NotRun {
                    code: "invalid_runtime_input",
                    cause: "invalid-value",
                    member: "initial",
                    details: None,
                }),
            });
        }
        // The run's owner stopped this step's subject admission: the step is
        // unfinished, not declined, and keeps the stop it met.
        Err(SimulationFault::AdmissionStopped(error)) => {
            return Ok(package_disposition(
                node,
                RequestIndex::new(index),
                crate::analyze::document::PackageRunError::from(*error),
            ));
        }
        Err(SimulationFault::ReferenceOutput(error)) => {
            let code = error.catalog_code();
            let category = fsl_foundation::Code::from_code(code.code())
                .map_or(Category::InternalFailure, |code| code.category());
            return Ok(PlanDisposition {
                status: match category {
                    Category::Incomplete => PlanStatus::Incomplete,
                    Category::Unsupported => PlanStatus::Unsupported,
                    Category::InternalFailure => PlanStatus::Failed,
                    _ => PlanStatus::Declined,
                },
                method: node.method.name.clone(),
                evidence: None,
                blocked_by: None,
                result: Some(PlanResult::ReferenceOutput(error)),
            });
        }
        Err(SimulationFault::NativeConstruction(original)) => {
            return Ok(PlanDisposition {
                status: PlanStatus::Incomplete,
                method: node.method.name.clone(),
                evidence: None,
                blocked_by: None,
                result: Some(PlanResult::NativeEvaluation(original)),
            });
        }
        Err(SimulationFault::NativeConstructionShared(original)) => {
            return Ok(PlanDisposition {
                status: PlanStatus::Incomplete,
                method: node.method.name.clone(),
                evidence: None,
                blocked_by: None,
                result: Some(PlanResult::NativeEvaluationShared(original)),
            });
        }
        Err(SimulationFault::OutputAdmission(failure)) => {
            return Err(StageFailure::Refused(PlanRefusal::OutputAdmission(failure)));
        }
        Err(SimulationFault::CauseCodec(fsl_replay::CauseCodecError::OutputAdmission(failure))) => {
            return Err(StageFailure::Refused(PlanRefusal::OutputAdmission(failure)));
        }
        Err(
            SimulationFault::IncompleteProjection(_)
            | SimulationFault::IncompleteProjectionAllocation { .. }
            | SimulationFault::IncompleteProjectionCapacity { .. }
            | SimulationFault::CauseCodec(_)
            | SimulationFault::Fault,
        ) => {
            return Err(plan_fault("simulation-adapter"));
        }
    };
    // FR-634 simulation enumerates or samples states and never evaluates the
    // step's claim, so an exhausted run is no evidence for it: it settles
    // `inconclusive`, which satisfies no `requires` edge.
    Ok(PlanDisposition {
        status: match category {
            Category::Success => PlanStatus::Inconclusive,
            Category::Refusal => PlanStatus::Declined,
            Category::InternalFailure => PlanStatus::Failed,
            _ => PlanStatus::Incomplete,
        },
        method: node.method.name.clone(),
        evidence: Some("simulation-runs".into()),
        blocked_by: None,
        result: Some(PlanResult::Simulation(runs)),
    })
}

fn value_clause_consumes_bits(
    package: &CheckedPackage,
    clause: &filament_exact::NodeKey,
    exec: &EvalContext<'_>,
) -> Result<bool, StageFailure<PlanRefusal>> {
    for declaring in
        std::iter::once(package).chain(package.dependencies().values().map(std::sync::Arc::as_ref))
    {
        let graph = declaring.checker_record();
        for declared in graph
            .semantic_graph()
            .nodes()
            .filter_map(|node| node.declaration())
            .filter_map(|name| name.last())
        {
            let name = declared.as_str();
            if graph.function_identity(name).as_ref() == Some(clause) {
                let callable = graph
                    .checked()
                    .functions()
                    .callable(name)
                    .ok_or_else(|| plan_fault("value-clause-callable"))?;
                return types_consume_value_bits(
                    callable.parameters().iter().map(|(_, ty)| ty).collect(),
                    graph.scope().types(),
                    exec,
                );
            }
        }
    }
    Ok(false)
}

fn types_consume_value_bits(
    roots: Vec<&filament_exact::ValueType>,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    exec: &EvalContext<'_>,
) -> Result<bool, StageFailure<PlanRefusal>> {
    let roots = roots
        .into_iter()
        .map(|value_type| value_type.checked_copy(exec.bounds(), exec.builder()))
        .collect::<Result<Vec<_>, _>>()
        .map_err(StageFailure::Stopped)?;
    fsl_eval::simulation::model::model_based_test_types_need_value_bits(
        roots,
        types,
        exec.bounds(),
        exec.builder(),
    )
    .map_err(|failure| match failure {
        fsl_eval::simulation::model::ModelBasedTestError::Fault(fault) => {
            StageFailure::Fault(fault)
        }
        fsl_eval::simulation::model::ModelBasedTestError::Stopped(stop) => {
            StageFailure::Stopped(*stop)
        }
        failure => StageFailure::Refused(PlanRefusal::ModelBasedTest(Box::new(failure))),
    })
}

/// The legacy preflight cause; native execution refusals retain their typed source.
#[implements("FSpec-FR-520-AC-11")]
#[implements("FR-620-AC-22")]
#[implements("FR-237-AC-16")]
#[implements("FR-224-AC-9")]
fn analyze_refusal_cause(refusal: &crate::analyze::AnalyzeRefusal) -> Option<&'static str> {
    Some(match refusal {
        crate::analyze::AnalyzeRefusal::HybridProcessPreparation(original) => {
            original.catalog().1.unwrap_or("invalid-value")
        }
        crate::analyze::AnalyzeRefusal::HyperTerminalRetention(_)
        | crate::analyze::AnalyzeRefusal::ProtocolSelection { .. }
        | crate::analyze::AnalyzeRefusal::TaskReplay(_)
        | crate::analyze::AnalyzeRefusal::TaskCounterexampleWire(_)
        | crate::analyze::AnalyzeRefusal::ProviderOutputAdmission(_)
        | crate::analyze::AnalyzeRefusal::ContractOutputAdmission(_)
        | crate::analyze::AnalyzeRefusal::ContractInputStop(_)
        | crate::analyze::AnalyzeRefusal::ValueKernelStop(_)
        | crate::analyze::AnalyzeRefusal::RecordingStop(_)
        | crate::analyze::AnalyzeRefusal::ContractNativeStop(_)
        | crate::analyze::AnalyzeRefusal::ContractTerminalRetention { .. }
        | crate::analyze::AnalyzeRefusal::ReplayMaterialization(_)
        | crate::analyze::AnalyzeRefusal::ModelMetadataRetention { .. }
        | crate::analyze::AnalyzeRefusal::RefinementMetadataRetention { .. }
        | crate::analyze::AnalyzeRefusal::RefinementTerminalRetention(_)
        | crate::analyze::AnalyzeRefusal::ProtocolMetadataRetention { .. }
        | crate::analyze::AnalyzeRefusal::ModelTerminalRetention(_)
        | crate::analyze::AnalyzeRefusal::ProtocolTerminalRetention(_)
        | crate::analyze::AnalyzeRefusal::FiniteReplayRetention { .. }
        | crate::analyze::AnalyzeRefusal::FiniteReplaySourcePhase(_)
        | crate::analyze::AnalyzeRefusal::ClosedFormRetention { .. }
        | crate::analyze::AnalyzeRefusal::ClosedFormClaim(_)
        | crate::analyze::AnalyzeRefusal::ClosedFormRetentionInvariant { .. }
        | crate::analyze::AnalyzeRefusal::HybridCertificationPhase(_)
        | crate::analyze::AnalyzeRefusal::ProtocolCertificationPhase(_)
        | crate::analyze::AnalyzeRefusal::ProtocolComparison(_)
        | crate::analyze::AnalyzeRefusal::TaskProofRetention { .. }
        | crate::analyze::AnalyzeRefusal::ModelSettlement(_)
        | crate::analyze::AnalyzeRefusal::CertificateRetention { .. }
        | crate::analyze::AnalyzeRefusal::HybridCertificateRetention { .. }
        | crate::analyze::AnalyzeRefusal::HybridTerminalRetention { .. }
        | crate::analyze::AnalyzeRefusal::InterfaceMismatchRetention { .. }
        | crate::analyze::AnalyzeRefusal::InterfaceMismatchPackage { .. }
        | crate::analyze::AnalyzeRefusal::ComponentRefutation(_)
        | crate::analyze::AnalyzeRefusal::InterfaceMismatchLedger
        | crate::analyze::AnalyzeRefusal::StateGraphAdmission { .. }
        | crate::analyze::AnalyzeRefusal::GraphStopRetention { .. }
        | crate::analyze::AnalyzeRefusal::ZoneSourceKey { .. }
        | crate::analyze::AnalyzeRefusal::GraphValueRetention { .. }
        | crate::analyze::AnalyzeRefusal::ZoneValueRetention { .. }
        | crate::analyze::AnalyzeRefusal::CertificationRetention { .. }
        | crate::analyze::AnalyzeRefusal::NativeProtocolDiagnostic(_) => return None,
        crate::analyze::AnalyzeRefusal::EffectDecision(refusal) => refusal.cause().as_str(),
        crate::analyze::AnalyzeRefusal::Document(failure) => match failure {
            fsl_semantics::model::observation::AdmissionFailure::Refused(record)
            | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => {
                record.catalog.cause()
            }
            fsl_semantics::model::observation::AdmissionFailure::Fault(_) => {
                "established-invariant-broken"
            }
            fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => {
                crate::provider::stop_catalog(stop).cause()
            }
            fsl_semantics::model::observation::AdmissionFailure::Recorded(record) => {
                stop_catalog(record).cause()
            }
        },
        crate::analyze::AnalyzeRefusal::DiagnosticGrantRequired { .. }
        | crate::analyze::AnalyzeRefusal::Provision(_) => "missing-member",
        crate::analyze::AnalyzeRefusal::Binding(_) | crate::analyze::AnalyzeRefusal::Package(_) => {
            "invalid-value"
        }
        crate::analyze::AnalyzeRefusal::Emission(_) => "resource-exhausted",
        crate::analyze::AnalyzeRefusal::EngineConflict { .. }
        | crate::analyze::AnalyzeRefusal::UnsupportedSpill
        | crate::analyze::AnalyzeRefusal::CallerBound { .. }
        | crate::analyze::AnalyzeRefusal::InvocationInvalid
        | crate::analyze::AnalyzeRefusal::InvocationRequired
        | crate::analyze::AnalyzeRefusal::SourceObservationInvalid
        | crate::analyze::AnalyzeRefusal::SourceObservationRequired => "invalid-value",
    })
}

/// Builds the stable internal refusal used by the verification-plan adapter.
fn plan_fault(site: &'static str) -> StageFailure<PlanRefusal> {
    StageFailure::Fault(InternalFault::new("verification-plan", site))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::json;

    #[test]
    #[trace("FSpec-FR-192-AC-4")]
    fn proof_status_preserves_zero_success_through_shared_certification_views() {
        use fsl_replay::{Certification, ProofBasis};

        let route = crate::test_context::TestRoot::new();
        let exec = route.exec();

        // The shared proofs are authored inputs. The consuming cap preserves
        // their original basis while exposing the effective certification.
        for success_checks in [0, 1] {
            let expected = if success_checks == 0 {
                PlanStatus::Inconclusive
            } else {
                PlanStatus::Proved
            };
            let inline = TerminalRecord::proved(
                RequestIndex::new(0),
                fsl_foundation::BackendId::new("fixture"),
                success_checks,
            );
            assert_eq!(status(&inline), expected);
            assert_eq!(
                inline.value().certification(),
                Some(Certification::Certified)
            );

            let (shared, source) = inline
                .try_share_value(exec.bounds(), exec.builder())
                .expect("share the original proof");
            assert_eq!(status(&shared), expected);
            assert_eq!(
                shared.value().certification(),
                Some(Certification::Certified)
            );

            let capped = shared.cap_certification_from_bytes();
            let TerminalValue::ProofView(view) = capped.value() else {
                panic!("the certification ceiling must retain the original proof view");
            };
            assert!(std::ptr::eq(
                view.original_value(),
                source.as_ref().as_ref()
            ));
            assert!(std::ptr::eq(
                view.basis(),
                source.proof_view().expect("the original is a proof").0,
            ));
            assert!(matches!(
                view.original_value(),
                TerminalValue::Proved {
                    basis: ProofBasis::Checks { success_checks: actual },
                    certification: Certification::Certified,
                } if *actual == success_checks
            ));
            assert_eq!(view.certification(), Certification::Uncertified);
            assert_eq!(
                capped.value().certification(),
                Some(Certification::Uncertified)
            );
            assert_eq!(source.certification(), Some(Certification::Certified));
            assert_eq!(status(&capped), expected);
        }
    }

    /// A plan of `steps` (name, prerequisites) over one placeholder claim;
    /// the gate reads only names and `requires` edges.
    fn plan(steps: &[(&str, &[&str])]) -> VerificationPlan {
        let nodes: Vec<_> = steps
            .iter()
            .map(|(name, _)| {
                json!({
                    "name": name,
                    "claim": {
                        "node": {"package": "p", "path": ["c"], "ordinal": 0},
                        "occurrence": {"role": "claim", "ordinal": 0},
                    },
                    "method": {"name": "model_check", "kind": "temporal-satisfaction",
                        "extent": "unbounded", "evidence_kind": ["proof", "refutation"]},
                    "domain": {"package": "p", "node": "ix://p/M"},
                })
            })
            .collect();
        let edges: Vec<_> = steps
            .iter()
            .flat_map(|(name, requires)| {
                requires
                    .iter()
                    .map(move |to| json!({"from": name, "to": to, "type": "requires"}))
            })
            .collect();
        serde_json::from_value(json!({
            "format": "filament.verification-plan/v1", "package": "p",
            "plan": {"name": "P", "qualified_name": ["P"], "source_location": {
                "source": {"authority": "a", "identity": "u"}, "start": 0, "end": 1}},
            "profile": "v", "nodes": nodes, "edges": edges,
        }))
        .expect("plan document")
    }

    fn settled(status: PlanStatus) -> PlanDisposition {
        PlanDisposition {
            status,
            method: "model_check".to_owned(),
            evidence: None,
            blocked_by: None,
            result: None,
        }
    }

    /// Settle `plan` through the coordinator's gate, every handed node with
    /// `status(name)`; returns the dispositions and the handed names.
    fn gate(
        plan: &VerificationPlan,
        status: impl Fn(&str) -> PlanStatus,
    ) -> (Vec<(String, PlanDisposition)>, Vec<String>) {
        let order = execution_order(plan).expect("acyclic");
        let mut handed = Vec::new();
        let dispositions = settle_in_order(plan, &order, |index| {
            let name = plan.nodes[index].name.clone();
            let disposition = settled(status(&name));
            handed.push(name);
            Ok(disposition)
        })
        .expect("settles");
        (dispositions, handed)
    }

    #[test]
    #[trace("FSpec-TC-2045", "FSpec-FR-824-AC-4")]
    #[trace("TC-2103", "FR-753-AC-4")]
    fn a_step_requiring_a_later_step_waits_for_it_and_is_blocked_when_it_fails() {
        let plan = plan(&[("early", &["late"]), ("late", &[])]);
        let (dispositions, handed) = gate(&plan, |_| PlanStatus::Refuted);
        assert_eq!(
            handed,
            ["late"],
            "early is not handed on before late settles"
        );
        assert_eq!(dispositions[0].0, "early");
        assert_eq!(dispositions[0].1.status, PlanStatus::Blocked);
        assert_eq!(dispositions[0].1.blocked_by.as_deref(), Some("late"));
        assert_eq!(dispositions[1].1.status, PlanStatus::Refuted);
        let (dispositions, handed) = gate(&plan, |_| PlanStatus::Proved);
        assert_eq!(handed, ["late", "early"]);
        assert_eq!(dispositions[0].1.status, PlanStatus::Proved);
    }

    #[test]
    #[trace("FSpec-TC-2045", "FSpec-FR-824-AC-4")]
    #[trace("TC-2103", "FR-753-AC-4")]
    fn a_blocked_prerequisite_blocks_its_dependents_by_the_first_unsatisfied_one() {
        let plan = plan(&[("a", &[]), ("b", &["a"]), ("c", &["b", "a"])]);
        let (dispositions, handed) = gate(&plan, |_| PlanStatus::Inconclusive);
        assert_eq!(handed, ["a"]);
        assert_eq!(dispositions[1].1.blocked_by.as_deref(), Some("a"));
        assert_eq!(dispositions[2].1.blocked_by.as_deref(), Some("a"));
    }

    #[test]
    #[trace("FSpec-TC-2045", "FSpec-FR-824-AC-5")]
    fn a_measured_step_gates_its_dependent_by_its_decision() {
        let plan = plan(&[("s", &[]), ("t", &["s"])]);
        for (decision, dependent_runs) in [
            (PlanDecision::Accepted, true),
            (PlanDecision::Rejected, false),
            (PlanDecision::Undecided, false),
        ] {
            let (dispositions, handed) = gate(&plan, |name| match name {
                "s" => PlanStatus::Measured(decision),
                _ => PlanStatus::Proved,
            });
            assert_eq!(
                handed.contains(&"t".to_owned()),
                dependent_runs,
                "{decision:?}"
            );
            assert_eq!(
                dispositions[1].1.status,
                if dependent_runs {
                    PlanStatus::Proved
                } else {
                    PlanStatus::Blocked
                }
            );
        }
    }
}

#[cfg(test)]
mod clock_reference_tests {
    use super::types_consume_value_bits;
    use filament_exact::ValueType;
    use filament_semantic_value::declaration::TypeEnvironment;
    use ix_trace_rs::trace;

    /// FR-230-AC-71: a clock-place reference is an identity, not an unbounded
    /// numeric carrier, so it consumes no value bits.
    #[trace("FR-230-AC-71", "TC-3084")]
    #[test]
    fn a_clock_reference_consumes_no_value_bits() {
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let types = TypeEnvironment::bounded(
            [],
            [],
            filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
            exec.bounds(),
            exec.builder(),
        )
        .expect("an empty environment admits");
        let consumes = types_consume_value_bits(vec![&ValueType::ClockReference], &types, &exec);
        assert!(matches!(consumes, Ok(false)));
    }
}

#[cfg(test)]
mod value_bits_interruption_tests {
    use super::value_bits_interrupted;
    use filament_exact::{CancelCause, Stop};
    use fsl_eval::simulation::model::ModelBasedTestError;
    use fsl_eval::simulation::ExpansionFailure;
    use fsl_foundation::stop_record::StopRecord;
    use ix_trace_rs::trace;

    #[trace("FR-753-AC-4")]
    #[test]
    fn a_value_bits_interruption_is_read_from_either_stop_form() {
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            assert!(value_bits_interrupted(&ModelBasedTestError::Stopped(
                Box::new(Stop::Cancelled { cause })
            )));
            assert!(value_bits_interrupted(&ModelBasedTestError::Expansion(
                ExpansionFailure::Stopped(StopRecord::interruption(cause))
            )));
        }
        assert!(!value_bits_interrupted(&ModelBasedTestError::Expansion(
            ExpansionFailure::Stopped(StopRecord::search_limit("model_check.max_states", 1, 2))
        )));
    }
}
