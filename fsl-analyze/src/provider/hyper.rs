// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checked two-run product in the existing provider batch.

use super::temporal::{checked_projection, encoding_refusal, unsupported, TemporalProviderItem};
use super::{
    account_report, admitted_owner_result, apply_cross_check, scalar_smt_inconclusive_record,
    solver_unavailable_record, AnalyzeItem, BackendId, Capability, CheckedPackage, Engine,
    EngineReport, EvalContext, InternalFault, ProviderAnswer, ProviderReport, ProviderRequest,
    ProviderSelection, ProviderTarget, ProviderVerdict, Refusal, Registry, RequestIndex,
    ScalarQueryInconclusiveCause, Shared, SubjectBinding, TerminalRecord, ToolFailure,
};
use crate::analyze::{
    items, AnalyzeLimits, AnalyzeRefusal, ClaimItem, Engines, ItemForm, RunInput,
};
use filament_checked::model::hyper::{CheckedHyperClause, HyperForm};
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::Stop;
use fsl_engine_kernel::engine_kernel::instance_tuples::{parameter_instances, ParameterRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimulationRequest, ModelSystem, NoClaimInstances, SubjectRunLimits,
};
use fsl_foundation::budget::OutputAdmission;
use fsl_replay::{
    settle_hyper_smt, CheckedProductSubject, CrossCheckRun, HyperQueryRequest, HyperReplayRequest,
    HyperSettleRefusal, HyperSettlementRequest, HyperSmtOutcome, HyperSmtResult, MatchWitness,
    SmtEncodingRefusal, SmtMethod, SmtQueryKind, SolverStatus,
};
use fsl_replay_base::model_check::hyper_smt_outcome::HyperProductIdentity;
use fsl_route::request::{ExtentClassification, RequirementItem, RequirementItemParts};
use fsl_semantics::family::ClaimExtent;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;
use std::num::NonZeroU64;
use std::sync::Arc;

/// One HP-2 claim admitted for a linked solver.
pub struct HyperSmtSelection<'a> {
    projection: TemporalProviderItem<'a>,
    clause: &'a CheckedHyperClause,
    simulation: ModelSimulationRequest<'a>,
    limits: AnalyzeLimits,
    method: SmtMethod,
    depth: u64,
}

impl HyperSmtSelection<'_> {
    /// The query family selected by the clause profile.
    pub fn method(&self) -> SmtMethod {
        self.method
    }

    /// The original positive horizon of the selected query family.
    pub fn depth(&self) -> u64 {
        self.depth
    }

    /// Lend the existing FR-315 request for the admitted native instance.
    /// The callback borrows the exact alias subjects and invocation bounds.
    #[implements("FR-950-AC-6")]
    pub fn with_query<R>(
        &self,
        exec: &mut EvalContext<'_>,
        f: impl FnOnce(BoundHyperSmt<'_>, &mut EvalContext<'_>) -> R,
    ) -> Result<R, HyperSmtFailure> {
        let provisions = crate::model_check::alias_provisions(&self.simulation, self.clause);
        let mut subjects = Vec::new();
        let mut systems = Vec::new();
        let Some(ItemForm::Temporal(form)) = &self.projection.item.form else {
            return Err(HyperSmtFailure::Selection);
        };
        for (alias, provision) in self.clause.identity().aliases().iter().zip(&provisions) {
            let mut simulation = self.simulation.clone();
            if let Some(provision) = provision {
                simulation.snapshots = provision;
            }
            systems.push(
                ModelSystem::for_hyper_alias(simulation.clone(), self.clause, alias.as_str(), exec)
                    .map_err(|cause| HyperSmtFailure::Admission(Box::new(cause)))?,
            );
            let proof_bounds = form
                .proof_bounds
                .iter()
                .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
                .collect::<Result<_, _>>()
                .map_err(HyperSmtFailure::Stopped)?;
            subjects.push(ModelSubject {
                simulation,
                proof_bounds,
            });
        }
        let requests = self
            .clause
            .parameters()
            .iter()
            .map(|parameter| {
                let slot = self
                    .alias_slot(parameter.alias())
                    .ok_or(HyperSmtFailure::Selection)?;
                let system = systems.get(slot).ok_or(HyperSmtFailure::Selection)?;
                Ok(ParameterRequest {
                    name: parameter.name(),
                    object: parameter.object(),
                    system,
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let systems_ref: Vec<&ModelSystem<'_>> = systems.iter().collect();
        let instances = parameter_instances(&systems_ref, &requests, exec.bounds(), exec.builder())
            .map_err(HyperSmtFailure::Instances)?;
        let instance = instances
            .into_iter()
            .map(|choices| {
                let [binding] = choices.as_slice() else {
                    return Err(HyperSmtFailure::SeveralInstances);
                };
                Ok((binding.parameter.clone(), binding.instance.key.clone()))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let query = HyperQueryRequest {
            clause: self.clause,
            subjects: &subjects,
            instance: &instance,
            bounds: exec.bounds(),
            encoding: form.smt_encoding.unwrap_or_default(),
        };
        Ok(f(
            BoundHyperSmt {
                selected: self,
                query,
                systems: &systems,
                binding: Arc::new(()),
            },
            exec,
        ))
    }

    fn alias_slot(&self, alias: &str) -> Option<usize> {
        self.clause
            .identity()
            .aliases()
            .iter()
            .position(|name| name.as_str() == alias)
    }

    fn answered_by(&self, result: &HyperSmtResult) -> bool {
        match result {
            HyperSmtResult::Inductive { depth } | HyperSmtResult::InductionNotClosed { depth } => {
                self.method == SmtMethod::KInduction && self.depth == *depth
            }
            HyperSmtResult::BoundReached { depth } => {
                self.method == SmtMethod::SmtUnrolling && self.depth == *depth
            }
            HyperSmtResult::Unknown { depth, method } => {
                self.method == *method && self.depth == *depth
            }
            HyperSmtResult::Violated { method, .. }
            | HyperSmtResult::TimedOut { method }
            | HyperSmtResult::LimitStopped { method, .. }
            | HyperSmtResult::BackendFault { method }
            | HyperSmtResult::Cancelled { method, .. } => self.method == *method,
            HyperSmtResult::EncodingRefused { .. } => true,
        }
    }

    pub(super) fn projection(&self) -> &TemporalProviderItem<'_> {
        &self.projection
    }

    pub(super) fn routed(
        &self,
        package: &CheckedPackage,
        registry: &Registry,
    ) -> Option<RequirementItem> {
        let item = self.projection.item;
        let facts = package
            .checker_record()
            .hyper_clause_facts_of(self.clause)?;
        let metadata =
            fsl_semantics::source::hyper_clause_metadata(self.clause, facts, item.claim.node());
        let requirements = metadata.requirements().as_ref().ok()?;
        let unbounded = match requirements.extent() {
            ClaimExtent::Bounded => Vec::new(),
            ClaimExtent::Unbounded(domains) => domains
                .iter()
                .map(|(domain, kind)| (domain.clone(), kind))
                .collect(),
        };
        Some(RequirementItem::from_parts(
            RequirementItemParts {
                index: item.request_index,
                occurrence: item.claim.clone(),
                kind: requirements.kind(),
                hybrid_dynamics: requirements.hybrid_dynamics(),
                task_product: requirements.task_product(),
                extent: ExtentClassification::of(requirements.extent()),
                unbounded,
                proof_bounds: Vec::new(),
                subject_proof_bounds: Vec::new(),
                model_subject: requirements.model_subject(),
                result_bound: item.claim.node().clone(),
                conversion_context: None,
                path_condition: Vec::new(),
                unsupported: requirements.unsupported().cloned(),
                evidence: None,
                options: item.options.backend_options.clone(),
            },
            fsl_route::request::requirement_candidates(
                requirements,
                registry,
                item.backend.as_ref(),
            ),
        ))
    }
}

/// A lend of one exact FR-315 query request and its checked product binding.
pub struct BoundHyperSmt<'a> {
    selected: &'a HyperSmtSelection<'a>,
    query: HyperQueryRequest<'a>,
    systems: &'a [ModelSystem<'a>],
    binding: Arc<()>,
}

impl<'a> BoundHyperSmt<'a> {
    /// Use the same admitted request for every Base and Step attempt.
    pub fn query_request(&self) -> HyperQueryRequest<'a> {
        self.query
    }

    /// Encode the selected query using the original provider execution owner.
    #[implements("FR-950-AC-6")]
    pub fn encode_query(
        &self,
        role: SmtQueryKind,
        exec: &mut EvalContext<'_>,
    ) -> Result<HyperSmtQuery, SmtEncodingRefusal> {
        let query = fsl_replay::encode_hyper_query_in(self.query, role, exec)?;
        Ok(HyperSmtQuery {
            binding: Arc::clone(&self.binding),
            query,
        })
    }
}

/// The FR-315 product query as encoded for one native provider binding.
pub struct HyperSmtQuery {
    binding: Arc<()>,
    query: fsl_replay::HyperQuery,
}

impl HyperSmtQuery {
    /// The encoded role and horizon.
    pub fn kind(&self) -> SmtQueryKind {
        self.query.kind
    }

    /// The exact canonical bytes sent to the solver.
    pub fn query_bytes(&self) -> &[u8] {
        &self.query.script
    }

    /// The existing HP-2 identity of the encoded query.
    pub fn product(&self) -> &HyperProductIdentity {
        &self.query.product
    }
}

/// The bounded process evidence for one selected HP-2 query.
pub trait HyperSmtInvocationEvidence {
    /// The query encoded by the checked product’s owner.
    fn query(&self) -> &HyperSmtQuery;
    /// The opaque attempt identity from the shared process runner.
    fn attempt(&self) -> NonZeroU64;
    /// The exact bytes retained by that attempt.
    fn query_bytes(&self) -> &[u8];
    /// Its typed process status.
    fn status(&self) -> SolverStatus;
    /// Standard output retained after normal successful completion.
    fn stdout(&self) -> Option<&[u8]>;
}

/// Original product preparation, encoding or replay-data refusal.
#[derive(Debug)]
pub enum HyperSmtFailure {
    /// The request has more than one admissible native parameter tuple.
    SeveralInstances,
    /// The checked subject refused admission.
    Admission(Box<AdmissionFailure>),
    /// The native instance owner gave its existing empty or stopped outcome.
    Instances(NoClaimInstances),
    /// The route stopped while copying exact subject data.
    Stopped(Stop),
    /// The native FR-315 query encoder refused this shape.
    Encoding(SmtEncodingRefusal),
    /// The configured primary executable was unavailable.
    MissingTool,
    /// The execution host could not enforce the required memory ceiling.
    MemoryEnforcementUnavailable,
    /// SAT arrived without an admissible FR-183 counterexample.
    SatWithoutReplay,
    /// A physical or configured stop from the shared bounded process.
    Solver {
        /// The original process stop.
        status: SolverStatus,
        /// The existing independent comparison result.
        cross_check: CrossCheckRun,
    },
    /// The checked product binding was inconsistent.
    Selection,
}

#[derive(Debug)]
pub(super) enum ProductResult {
    Outcome {
        outcome: HyperSmtOutcome,
        witness: Option<MatchWitness>,
        cross_check: CrossCheckRun,
    },
    Failure(HyperSmtFailure),
}

#[derive(Debug)]
pub(super) struct Contribution {
    binding: Arc<()>,
    result: ProductResult,
}

impl ProviderRequest<'_> {
    /// Attach the selected HP-2 outcome for FSL's FR-182 settlement and replay.
    #[implements("FR-950-AC-6")]
    pub fn hyper_smt_answer(
        &self,
        index: RequestIndex,
        binding: &BoundHyperSmt<'_>,
        runs: &[&dyn HyperSmtInvocationEvidence],
        outcome: HyperSmtOutcome,
        witness: Option<MatchWitness>,
        cross_check: CrossCheckRun,
    ) -> Result<ProviderAnswer, super::TemporalSmtAnswerRefusal> {
        if !matches!(self.targets().get(index.get()), Some(ProviderTarget::Hyper(target))
            if Arc::ptr_eq(&target.projection.binding, &binding.selected.projection.binding)
                && target.answered_by(&outcome.result))
            || !authentic_runs(binding, runs, &outcome)
        {
            return Err(super::TemporalSmtAnswerRefusal::Association);
        }
        self.hyper_result(
            index,
            ProductResult::Outcome {
                outcome,
                witness,
                cross_check,
            },
        )
    }

    /// Keep an item-specific native preparation or outcome refusal.
    pub fn hyper_smt_failure(
        &self,
        index: RequestIndex,
        failure: HyperSmtFailure,
    ) -> Result<ProviderAnswer, super::TemporalSmtAnswerRefusal> {
        if matches!(
            &failure,
            HyperSmtFailure::Solver {
                status: SolverStatus::Sat | SolverStatus::Unsat,
                ..
            }
        ) {
            return Err(super::TemporalSmtAnswerRefusal::Association);
        }
        self.hyper_result(index, ProductResult::Failure(failure))
    }

    fn hyper_result(
        &self,
        index: RequestIndex,
        result: ProductResult,
    ) -> Result<ProviderAnswer, super::TemporalSmtAnswerRefusal> {
        let Some(ProviderTarget::Hyper(selected)) = self.targets().get(index.get()) else {
            return Err(super::TemporalSmtAnswerRefusal::Association);
        };
        let mut answer = ProviderAnswer::new(
            index,
            Capability::TemporalSatisfaction,
            ProviderVerdict::Unknown,
        )?;
        answer.hyper_smt = Some(Box::new(Contribution {
            binding: Arc::clone(&selected.projection.binding),
            result,
        }));
        Ok(answer)
    }

    pub(super) fn accepts_hyper_smt(&self, index: RequestIndex, answer: &ProviderAnswer) -> bool {
        match (self.targets().get(index.get()), answer.hyper_smt.as_deref()) {
            (Some(ProviderTarget::Hyper(selected)), Some(answer)) => {
                Arc::ptr_eq(&selected.projection.binding, &answer.binding)
            }
            (Some(ProviderTarget::Hyper(_)), None) | (_, Some(_)) => false,
            (_, None) => true,
        }
    }
}

fn authentic_runs(
    bound: &BoundHyperSmt<'_>,
    runs: &[&dyn HyperSmtInvocationEvidence],
    outcome: &HyperSmtOutcome,
) -> bool {
    let depth = bound.selected.depth;
    let roles: &[SmtQueryKind] = match bound.selected.method {
        SmtMethod::KInduction => &[
            SmtQueryKind::InductionBase { depth },
            SmtQueryKind::InductionStep { depth },
        ],
        SmtMethod::SmtUnrolling => &[SmtQueryKind::Unrolling { depth }],
    };
    if runs.len() > roles.len()
        || !roles.iter().zip(runs).all(|(role, run)| {
            let query = run.query();
            Arc::ptr_eq(&bound.binding, &query.binding)
                && query.kind() == *role
                && outcome.product.as_ref().ok() == Some(query.product())
                && query.query_bytes() == run.query_bytes()
                && super::completed_smt_response(run.status(), run.stdout())
        })
    {
        return false;
    }
    if let [first, second] = runs {
        if first.attempt() == second.attempt() {
            return false;
        }
    }
    match &outcome.result {
        HyperSmtResult::Inductive { .. } | HyperSmtResult::BoundReached { .. } => {
            runs.len() == roles.len() && runs.iter().all(|run| run.status() == SolverStatus::Unsat)
        }
        HyperSmtResult::InductionNotClosed { .. } => {
            matches!(runs, [base, step]
                if base.status() == SolverStatus::Unsat && step.status() == SolverStatus::Sat)
        }
        HyperSmtResult::Violated { .. } => {
            matches!(runs, [base] if base.status() == SolverStatus::Sat)
        }
        _ => true,
    }
}

#[implements("FR-950-AC-6")]
pub(crate) fn item<'a>(
    analysis: &RunInput<'a>,
    (item, backend): (&'a ClaimItem, &BackendId),
    binding: &SubjectBinding<'a>,
    engines: &Engines,
    (limits, shared): (&AnalyzeLimits, Option<Shared<'a>>),
) -> Option<AnalyzeItem<'a>> {
    let Some(ItemForm::Temporal(form)) = &item.form else {
        return None;
    };
    let clause = analysis
        .package
        .checked()
        .hyper_clauses()
        .iter()
        .find(|clause| clause.occurrence() == Some(&item.claim))?;
    if clause.form() != Some(HyperForm::Universal)
        || clause.quantifiers().len() != 2
        || form.abstract_subject.is_some()
        || form.protocol.is_some()
        || form.stutter_closure.is_some()
        || !form.reductions.is_empty()
    {
        return None;
    }
    let requested = form.max_depth.and_then(|depth| u64::try_from(depth).ok());
    let (method, depth) = match clause.profile() {
        TemporalProfile::InfiniteTrace => (SmtMethod::KInduction, requested.unwrap_or(1)),
        TemporalProfile::EventPositionFalseExtension => (SmtMethod::SmtUnrolling, requested?),
        _ => return None,
    };
    let projection = checked_projection(item, backend, binding, limits);
    let smt_run = projection.smt_run;
    let selection = HyperSmtSelection {
        projection,
        clause,
        simulation: ModelSimulationRequest {
            input: analysis
                .model
                .clone()
                .with_session_limits(limits.evaluation),
            packages: binding.packages,
            snapshots: binding.snapshots,
            initial: binding.initial.clone(),
            universes: binding.universes.clone(),
            limits: SubjectRunLimits {
                normalization: limits.subject.normalization,
                observation: limits.subject.observation,
                expansion: ExpansionLimits {
                    max_candidates: form.max_candidates,
                },
                emit: limits.subject.emit,
            },
        },
        limits: *limits,
        method,
        depth,
    };
    super::temporal::work(
        (analysis.package, item, backend),
        binding,
        engines,
        (limits, shared),
        smt_run,
        ProviderSelection::Hyper(Box::new(selection)),
    )
}

pub(super) fn finish(
    selected: &HyperSmtSelection<'_>,
    answer: Option<Result<ProviderAnswer, Refusal>>,
    engine: &Engine,
    exec: &EvalContext<'_>,
    output: &mut OutputAdmission,
) -> Result<EngineReport, AnalyzeRefusal> {
    let mut answer = match answer {
        Some(Ok(answer)) => answer,
        Some(Err(refusal)) => return Ok(EngineReport::Refused(refusal)),
        None => return Ok(EngineReport::Refused(fault())),
    };
    let Some(contribution) = answer.hyper_smt.take() else {
        let failure = match answer.verdict {
            ProviderVerdict::ToolFailed { cause } => cause,
            _ => ToolFailure::UnroutedItem,
        };
        return Ok(account_report(
            ProviderReport::Failed(failure),
            answer.accounting,
        ));
    };
    let mut checker = EvalContext::route_root_with_owner(exec.bounds(), exec.builder().clone());
    let index = selected.projection.item.request_index;
    let backend = engine.id();
    let report = match contribution.result {
        ProductResult::Outcome {
            outcome,
            witness,
            cross_check,
        } => {
            match selected.with_query(&mut checker, |bound, exec| {
                settle(
                    &bound,
                    &outcome,
                    witness.as_ref(),
                    cross_check,
                    output,
                    exec,
                )
            }) {
                Ok(report) => report?,
                Err(cause) => failure(index, backend, cause),
            }
        }
        ProductResult::Failure(cause) => failure(index, backend, cause),
    };
    Ok(report.with_accounting(Ok(answer.accounting)))
}

fn settle(
    bound: &BoundHyperSmt<'_>,
    outcome: &HyperSmtOutcome,
    witness: Option<&MatchWitness>,
    cross_check: CrossCheckRun,
    output: &mut OutputAdmission,
    exec: &mut EvalContext<'_>,
) -> Result<EngineReport, AnalyzeRefusal> {
    let selected = bound.selected;
    let Some(ItemForm::Temporal(form)) = &selected.projection.item.form else {
        return Ok(EngineReport::Refused(fault()));
    };
    let subjects = bound
        .query
        .subjects
        .iter()
        .map(|subject| {
            crate::analyze::checked_model_subject(subject, exec).map(|subject| {
                subject.map(|mut subject| {
                    subject.binding.universe_selectors = selected
                        .projection
                        .source
                        .universes
                        .iter()
                        .map(crate::analyze::document::DocumentSelection::reference)
                        .collect();
                    subject
                })
            })
        })
        .collect::<Result<Option<Vec<_>>, _>>();
    let subjects = match subjects {
        Ok(Some(subjects)) => subjects,
        Ok(None) => return Ok(EngineReport::Refused(fault())),
        Err(stop) => return Ok(EngineReport::Refused(items::kernel_stop_refusal(stop))),
    };
    let request = HyperSettlementRequest {
        limits: form.limits,
        requested: &form.requested_limits,
        replay: HyperReplayRequest {
            subject: CheckedProductSubject {
                subjects,
                claim: selected.projection.item.claim.clone(),
                position_limit: crate::plan::MODEL_BASED_POSITIONS,
            },
            instance: bound.query.instance.to_vec(),
            meter: selected.limits.value,
            max_witness_set: form.limits.max_witness_set,
            identity: form.limits.identity,
            max_states: u64::try_from(form.limits.limits.max_states).unwrap_or(u64::MAX),
            cancel: bound.query.bounds.cancel(),
        },
    };
    let record = match settle_hyper_smt(
        &request,
        outcome,
        witness,
        selected.limits.replay,
        output,
        exec,
    ) {
        Ok(record) => record,
        Err(HyperSettleRefusal::Settlement(error)) => {
            return items::model_settlement_refusal(*error).map(EngineReport::Refused);
        }
        Err(HyperSettleRefusal::CertificateRetention { rejection, failure }) => {
            return Err(AnalyzeRefusal::CertificateRetention {
                rejection: *rejection,
                failure,
            });
        }
        Err(refusal) => {
            let refusal = match refusal.allocation_requested() {
                Some(requested) => Refusal::Allocation {
                    requested,
                    location: None,
                },
                None => fault(),
            };
            return Ok(EngineReport::Refused(refusal));
        }
    };
    let reference = crate::analyze::reference_output::hyper(
        &record,
        selected.clause.occurrence(),
        bound.systems,
        |_, alias| selected.alias_slot(alias),
        exec,
    );
    Ok(match reference {
        Ok(wire) => EngineReport::Hyper(Box::new(record), wire).with_smt_cross_check(cross_check),
        Err(refusal) => EngineReport::Refused(*refusal),
    })
}

fn failure(index: RequestIndex, backend: &BackendId, cause: HyperSmtFailure) -> EngineReport {
    let refusal = match cause {
        HyperSmtFailure::MissingTool => {
            let record = solver_unavailable_record(index, backend.clone(), "solver-unavailable");
            return EngineReport::Provider(Box::new(admitted_owner_result(record, None)));
        }
        HyperSmtFailure::MemoryEnforcementUnavailable => {
            let record =
                solver_unavailable_record(index, backend.clone(), "memory-enforcement-unavailable");
            return EngineReport::Provider(Box::new(admitted_owner_result(record, None)));
        }
        HyperSmtFailure::SatWithoutReplay => {
            let record = TerminalRecord::inconclusive(
                index,
                backend.clone(),
                fsl_replay::InconclusiveCause::SolverInconclusive {
                    trace: None,
                    replay: None,
                },
            );
            return EngineReport::Provider(Box::new(admitted_owner_result(record, None)));
        }
        HyperSmtFailure::Solver {
            status,
            cross_check,
        } => {
            let record = scalar_smt_inconclusive_record(
                index,
                backend.clone(),
                ScalarQueryInconclusiveCause::Solver(status),
            );
            let record = apply_cross_check(record, cross_check);
            return EngineReport::Provider(Box::new(admitted_owner_result(record, None)));
        }
        HyperSmtFailure::SeveralInstances => unsupported("hyper-multiple-instances"),
        HyperSmtFailure::Admission(cause) => items::admission(&cause),
        HyperSmtFailure::Instances(cause) => match items::instance_stop(cause) {
            items::InstanceStop::Refused(refusal) => refusal,
            items::InstanceStop::Inconclusive(cause) => {
                return EngineReport::Provider(Box::new(admitted_owner_result(
                    TerminalRecord::inconclusive(index, backend.clone(), cause),
                    None,
                )))
            }
        },
        HyperSmtFailure::Stopped(stop) => items::kernel_stop_refusal(stop),
        HyperSmtFailure::Encoding(refusal) => encoding_refusal(refusal),
        HyperSmtFailure::Selection => fault(),
    };
    EngineReport::Refused(refusal)
}

fn fault() -> Refusal {
    Refusal::Failed(InternalFault::new("external-provider", "hyper-smt-evidence").catalog_code())
}
