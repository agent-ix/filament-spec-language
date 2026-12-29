// SPDX-License-Identifier: AGPL-3.0-or-later
//! The EN-1 item over an untimed refinement declaration (FR-630, FR-144),
//! built from bytes as [`super::ClauseSubject`] builds an authored clause's:
//! the checked package, the request's subject binding and the item's budgets
//! are everything it needs.
//!
//! The run is FR-142's safety half and FR-143's liveness half over the
//! explicit-state product ([`check_refinement`](crate::model_check::check_refinement)); FR-144's rows settle it.
//! A holding safety half settles `proved` only once FR-149's core checker
//! accepts its simulation certificate, and a violated half settles `refuted`
//! only once FR-145's replay reproduces its counterexample over the same
//! subjects.

use ix_trace_rs::implements;

use filament_checked::model::capability::Capability;
use filament_checked::model::capability::DeclarationFamily;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_engine_explicit::model_check::refinement_protocol::subject::{
    with_bound_systems, with_source_abstract_world,
};
use fsl_engine_kernel::model_check::refinement_kernel::subject::RefinementSystems;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{ExpansionLimits, ModelSimulationRequest, ModelSystem};
use fsl_foundation::RequestIndex;
use fsl_package::CheckedPackage;
use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};
use fsl_foundation::evidence::EvidenceMode;
use fsl_replay::{
    settle_refinement_native_safety_finding, settle_refinement_refusal,
    settle_refinement_with_evidence_mode, settle_refinement_without_finding,
    AbstractInitial, LivenessHalf, ModelCheckOutcome, RefinementReplayRequest, SafetyOutcome,
    RefinementTraceSettlement, SimulationCertificateRequest,
};
use fsl_replay_base::refinement::read::vocabulary::{RefinementMemberView, RefinementRead};
use fsl_semantics::check::AbstractSide;
use fsl_semantics::model::state::ModelState;
use serde_json::{json, Value};

use super::items::{model_refusal, model_settlement_refusal};
use super::{AnalyzeItem, AnalyzeLimits, EngineReport, SubjectBinding, TemporalItem};
use crate::model_check::manifest as en1;
use crate::model_check::refusal::ModelCheckRefusal;
use crate::model_check::RefinementCheckRequest;
use fsl_engine_explicit::model_check::check_refinement_projecting;

mod package;
pub use package::read_package_refinement;

/// The checked refinement whose requirement record `claim` keys, when the
/// package declares one.
pub(super) fn refinement_at<'p>(
    package: &'p CheckedPackage,
    claim: &OccurrenceKey,
) -> Option<fsl_replay::SourceRefinement<'p>> {
    let graph = package.checker_record();
    graph
        .checked()
        .refinements()
        .iter()
        .zip(graph.refinement_facts())
        .find(|(_, facts)| facts.requirement_occurrence() == Some(claim))
        .map(|(refinement, facts)| fsl_replay::SourceRefinement::new(refinement, facts))
}

/// The EN-1 refinement item at `claim` over the binding, with the item's
/// budgets, or `None` when the package has no such refinement or a selected
/// abstract protocol lacks its request binding.
#[implements("FR-1030-AC-13")]
pub(super) fn refinement_item<'a>(
    analysis: &super::RunInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    claim: &OccurrenceKey,
    index: RequestIndex,
    form: &'a TemporalItem,
    evidence_mode: EvidenceMode,
) -> Option<AnalyzeItem<'a>> {
    let (package, input) = (analysis.package, &analysis.model);
    let refinement = refinement_at(package, claim)?;
    if matches!(
        refinement.facts().abstract_side(),
        AbstractSide::Protocol { .. }
    ) && form.abstract_protocol_binding.is_none()
    {
        return None;
    }
    let concrete = ModelSimulationRequest {
        input: input.clone().with_session_limits(limits.evaluation),
        packages: binding.packages,
        snapshots: binding.snapshots,
        initial: binding.initial.clone(),
        universes: binding.universes.clone(),
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: limits.subject.normalization,
            observation: limits.subject.observation,
            expansion: ExpansionLimits {
                max_candidates: form.max_candidates,
            },
            emit: limits.subject.emit,
        },
    };
    // FR-630 "Request item": the item's `abstract_subject` names the
    // abstract initial snapshots; absent, they are the states the mapping
    // gives the concrete initial states. The declaring package holds the abstract
    // model's selection (ADR-020 RM-1).
    let abstract_initial = AbstractInitial::from(form.abstract_initial.clone());
    let binding = binding.clone();
    let form = form.clone();
    let output_claim = claim.clone();
    Some(
        AnalyzeItem::new_with_output_admission(
            index,
            Capability::TemporalSatisfaction,
            Some(DeclarationFamily::RelationClaim),
            fsl_route::Mode::Bounded,
            en1::BACKEND_ID,
            move |cancel, _engine, _claim, _diagnostic, output_owner| {
                run(
                    index,
                    RefinementTarget {
                        refinement: &refinement,
                        package,
                        claim: &output_claim,
                        binding: &binding,
                        evidence_mode,
                    },
                    &concrete,
                    abstract_initial,
                    &form,
                    &limits,
                    super::ItemControl {
                        cancel,
                        output_owner,
                    },
                )
            },
        )
        .claimed(claim.clone()),
    )
}

struct RefinementTarget<'a> {
    refinement: &'a dyn fsl_replay::RefinementRead,
    package: &'a dyn fsl_replay::RefinementWorld,
    claim: &'a OccurrenceKey,
    binding: &'a SubjectBinding<'a>,
    evidence_mode: EvidenceMode,
}

/// FR-142/FR-143's run of `refinement` and FR-144's settlement of it.
#[implements("FR-940-AC-61")]
#[implements("FR-145-AC-9")]
#[implements("FR-621-AC-37")]
#[implements("FR-630-AC-12", "FR-630-AC-14")]
#[implements("FR-1030-AC-13")]
#[implements("FR-136-AC-15", "FR-940-AC-81")]
#[implements("FR-255-AC-49")]
fn run(
    index: RequestIndex,
    target: RefinementTarget<'_>,
    concrete: &ModelSimulationRequest<'_>,
    abstract_initial: AbstractInitial,
    form: &TemporalItem,
    limits: &AnalyzeLimits,
    control: super::ItemControl<'_>,
) -> Result<EngineReport, super::AnalyzeRefusal> {
    let super::ItemControl {
        cancel,
        output_owner,
    } = control;
    let RefinementTarget {
        refinement,
        package,
        claim,
        binding,
        evidence_mode,
    } = target;
    let search = limits.effective_model_check_search();
    let retained = limits.engines.item_budget(cancel);
    let root = limits.route_root(cancel);
    let mut exec = root.exec();
    let mut accounting = ItemAccounting::new(index, AccountingSettlement::Result);
    super::accounting::update(&mut accounting, |core| {
        core.set_limit("max_candidates", concrete.limits.expansion.max_candidates)?;
        core.set_limit(
            "max_states",
            u64::try_from(form.limits.limits.max_states)
                .map_err(|_| fsl_replay::outcome::accounting::AccountingError::UnsafeCount)?,
        )?;
        core.set_limit(
            "max_transitions",
            u64::try_from(form.limits.limits.max_transitions)
                .map_err(|_| fsl_replay::outcome::accounting::AccountingError::UnsafeCount)?,
        )?;
        core.set_limit("max_automaton_states", form.limits.max_automaton_states)?;
        Ok(())
    });
    let report = (|| {
        let concrete_protocol_binding = if let Some(selected) = &form.protocol {
            let (Some(definition), Some(over)) = (
                concrete.input.protocol_definition(&selected.protocol),
                selected.over.as_ref(),
            ) else {
                return Ok(EngineReport::Refused(model_refusal(
                    ModelCheckRefusal::ConcreteProtocolMismatch,
                    &exec,
                )));
            };
            let Ok(memory) = fsl_eval::simulation::protocol::ResolvedMemory::resolve_definition(
                &definition,
                &selected.memory,
            ) else {
                return Ok(EngineReport::Refused(model_refusal(
                    ModelCheckRefusal::ConcreteProtocolMismatch,
                    &exec,
                )));
            };
            Some(fsl_replay::ProtocolBindingData {
                protocol: selected.protocol.clone(),
                roles: selected.roles.clone(),
                over: super::protocol_item::over_instance(binding, over),
                capacities: selected.capacities.clone(),
                memory,
            })
        } else {
            None
        };
        let proof_bounds = form
            .proof_bounds
            .iter()
            .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
            .collect::<Result<Vec<_>, _>>();
        let proof_bounds = match proof_bounds {
            Ok(proof_bounds) => proof_bounds,
            Err(stop) => return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(stop))),
        };
        let mut native_projection = None;
        let checked = check_refinement_projecting(
            RefinementCheckRequest {
                fingerprint: search.fingerprint,
                spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
                refinement,
                concrete: ModelSubject {
                    simulation: concrete.clone(),
                    proof_bounds,
                },
                abstract_package: package,
                abstract_initial: abstract_initial.clone(),
                concrete_protocol_binding: concrete_protocol_binding.clone(),
                abstract_protocol_binding: form.abstract_protocol_binding.clone(),
                max_depth: form.max_depth,
                limits: form.limits,
                retained: Some(&retained),
            },
            evidence_mode,
            |concrete, abstract_system, payload, mapped, exec| {
                native_projection = Some(
                    counterexample_steps(refinement, abstract_system, mapped, exec).map(|steps| {
                        let output = super::reference_output::refinement_for_systems(
                            concrete, abstract_system, payload, Some(&steps), Some(claim), exec,
                        );
                        (steps, output)
                    }),
                );
            },
            limits.engines.packing_workspace_bytes(),
            &mut accounting,
            &mut exec,
        );
        let outcome = match checked {
            Ok(outcome) => outcome,
            Err(ModelCheckRefusal::Fault(fault)) => {
                let record = settle_refinement_refusal(&fault, &form.limits).record;
                super::accounting::update(&mut accounting, |core| {
                    super::settlement::accounting::model_parameters(core, &record, output_owner, &exec)
                });
                return Ok(EngineReport::Refinement(Box::new(record), None, None, None));
            }
            Err(refusal) => return Ok(EngineReport::Refused(model_refusal(refusal, &exec))),
        };
        if let Some(projection) = native_projection {
            let (steps, output) = match projection {
                Ok(projected) => projected,
                Err(refusal) => {
                    return Ok(EngineReport::Refused(model_settlement_refusal(
                        fsl_replay::ModelCheckSettlementError::ReplayMaterialization(Box::new(refusal)),
                    )?));
                }
            };
            let Some(settled) = settle_refinement_native_safety_finding(outcome, &form.limits)
            else {
                return Ok(EngineReport::Refused(super::Refusal::Failed(super::items::BROKEN)));
            };
            super::accounting::update(&mut accounting, |core| {
                super::settlement::accounting::model_parameters(core, &settled.record, output_owner, &exec)
            });
            return Ok(match output {
                Ok(output) => EngineReport::Refinement(Box::new(settled.record), Some(steps), output, None),
                Err(cause) => EngineReport::Refused(*cause),
            });
        }
        let has_finding = matches!(&outcome.safety, SafetyOutcome::Violated { .. })
            || matches!(
                &outcome.liveness,
                Some(LivenessHalf::Checked(ModelCheckOutcome::Violated { .. }))
            );
        if !evidence_mode.is_checked() && !has_finding {
            let settled = match settle_refinement_without_finding(
                outcome, &form.limits, output_owner, &mut exec,
            ) {
                Ok(settled) => settled,
                Err(stop) => return Ok(EngineReport::Refused(model_settlement_refusal(stop)?)),
            };
            super::accounting::update(&mut accounting, |core| {
                super::settlement::accounting::model_parameters(core, &settled.record, output_owner, &exec)
            });
            return Ok(EngineReport::Refinement(Box::new(settled.record), None, None, None));
        }
        // The checker reads the concrete subject's model input from its package.
        let proof_bounds = form
            .proof_bounds
            .iter()
            .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
            .collect::<Result<Vec<_>, _>>();
        let proof_bounds = match proof_bounds {
            Ok(bounds) => bounds,
            Err(stop) => {
                return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(stop)))
            }
        };
        let Some(mut checked) = super::checked_subject(concrete, proof_bounds) else {
            return Ok(EngineReport::Refused(super::Refusal::Failed(
                super::items::BROKEN,
            )));
        };
        checked
            .binding
            .universe_selectors
            .clone_from(&binding.universe_selectors);
        let replay_request = RefinementReplayRequest {
            subject: SimulationCertificateRequest {
                concrete: checked,
                refinement: fsl_replay::RefinementRead::name(refinement).to_owned(),
                abstract_initial: abstract_initial.clone(),
                concrete_protocol_binding,
                abstract_protocol_binding: form.abstract_protocol_binding.clone(),
            },
            limits: form.limits,
            retained: Some(&retained),
        };
        // FR-630's per-position abstract image is currently provided by the
        // trace projection for both ordinary and independently checked findings.
        let mut steps = None;
        let mut output = Ok(None);
        let settled = match settle_refinement_with_evidence_mode(
            outcome, &replay_request, evidence_mode, output_owner, &mut exec,
        ) {
            Ok(settled) => settled,
            Err(stop) => return Ok(EngineReport::Refused(model_settlement_refusal(stop)?)),
        };
        if let (Some(payload), Some(replayed)) = (
            settled.record.counterexample(),
            settled.replay_settlement.as_ref(),
        ) {
            if let RefinementTraceSettlement::Reproduced { mapped, .. } =
                replayed.borrowed_settlement()
            {
                let visit =
                    |systems: RefinementSystems<'_>,
                     exec: &mut fsl_eval::context::EvalContext<'_>| {
                    steps = Some(counterexample_steps(refinement, &systems.abstract_system, mapped, exec)?);
                    output = super::reference_output::refinement(
                        &systems,
                        payload,
                        steps.as_ref(),
                        claim,
                        exec,
                    );
                    Ok::<_, fsl_replay::ReplayRefusal>(())
                };
                let reopened = with_source_abstract_world(refinement, concrete, package, |owner| {
                    with_bound_systems(
                        refinement,
                        concrete,
                        owner,
                        abstract_initial.clone(),
                        (
                            replay_request.subject.concrete_protocol_binding.as_ref(),
                            replay_request.subject.abstract_protocol_binding.as_ref(),
                        ),
                        (form.limits.limits.max_states, None),
                        &mut exec,
                        visit,
                    )
                    .map_err(|error| {
                        fsl_replay::ReplayRefusal::RefinementSubject(Box::new(error))
                    })?
                })
                .map_err(|error| fsl_replay::ReplayRefusal::RefinementSubject(Box::new(error)))
                .and_then(|result| result);
                if let Err(error) = reopened {
                    return Ok(EngineReport::Refused(model_settlement_refusal(
                        fsl_replay::ModelCheckSettlementError::ReplayMaterialization(Box::new(
                            error,
                        )),
                    )?));
                }
            }
        }
        super::accounting::update(&mut accounting, |core| {
            super::settlement::accounting::model_parameters(core, &settled.record, output_owner, &exec)
        });
        Ok(match output {
            Ok(output) => EngineReport::Refinement(
                Box::new(settled.record),
                steps,
                output,
                if evidence_mode.is_checked() { settled.replay_settlement } else { None },
            ),
            Err(cause) => EngineReport::Refused(*cause),
        })
    })();
    Ok(report?.with_accounting(accounting))
}

/// A reproduced refinement counterexample's members: `steps`, for each position, from
/// 0 to the failing one, the abstract state it maps to in FSpec FR-181's
/// typed canonical form, and `step_simulations`, the refinement's FR-146 step records by their
/// occurrence (role `generated`, ordinal 0 for `Initial`, row position + 1
/// for a `Step`).
#[implements("FR-630-AC-1")]
fn counterexample_steps(
    refinement: &dyn fsl_replay::RefinementRead,
    abstract_system: &ModelSystem<'_>,
    mapped: &[ModelState],
    exec: &fsl_eval::context::EvalContext<'_>,
) -> Result<Value, fsl_replay::ReplayRefusal> {
    let fault =
        |invariant| fsl_replay::ReplayRefusal::Fault(InternalFault::new("analyze", invariant));
    let positions = mapped
        .iter()
        .enumerate()
        .map(|(position, state)| {
            let (_, key) = abstract_system
                .state_key_of(state, exec)
                .map_err(|error| match error {
                    fsl_eval::simulation::StateKeyError::Stopped(stop) => {
                        super::clause_item::replay_stop(stop, exec)
                    }
                    _ => fault("a-mapped-state-encodes"),
                })?;
            let state: Value = serde_json::from_slice(key.as_bytes())
                .map_err(|_| fault("a-mapped-state-key-is-json"))?;
            Ok(json!({"position": position, "abstract_state": state}))
        })
        .collect::<Result<Vec<_>, fsl_replay::ReplayRefusal>>()?;
    let records: Vec<Value> = step_simulation_occurrences(refinement)
        .map(|(role, ordinal)| json!({"role": role, "ordinal": ordinal}))
        .collect();
    Ok(json!({"steps": positions, "step_simulations": records}))
}

#[implements("FR-630-AC-1")]
/// Return source occurrence roles and ordinals for the refinement's simulated steps.
fn step_simulation_occurrences(
    refinement: &dyn RefinementRead,
) -> Box<dyn Iterator<Item = (&str, u64)> + '_> {
    match refinement.member_view() {
        RefinementMemberView::Source(owner) => {
            Box::new(owner.facts().step_simulations().iter().map(|entry| {
                let origin = entry.occurrence().origin();
                (origin.role().as_str(), origin.ordinal())
            }))
        }
        RefinementMemberView::Package(owner) => {
            Box::new(owner.occurrences.iter().filter_map(|row| {
                (row.role == filament_contract_model::CheckedOccurrenceRole::Generated)
                    .then_some(("generated", row.ordinal))
            }))
        }
    }
}

/// A model refinement executed from its admitted byte rows and existing model input.
pub(super) struct PackageRefinementSubject<'a> {
    input: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
    refinement: fsl_replay::PackageRefinement<'a>,
    binding: SubjectBinding<'a>,
    limits: AnalyzeLimits,
    claim: OccurrenceKey,
    form: TemporalItem,
}

/// The request member by which an abstract protocol selection is misstated.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{}", self.path())]
pub(super) enum AbstractMember {
    /// Temporal.abstract_subject.identity.
    Identity,
    /// Temporal.abstract_subject.protocol.
    Protocol,
    /// Temporal.abstract_subject.protocol.roles.
    ProtocolRoles,
    /// Temporal.abstract_subject.protocol.over.
    ProtocolOver,
    /// Temporal.abstract_subject.protocol.capacities.
    ProtocolCapacities,
}

impl AbstractMember {
    /// The member's dotted path.
    #[must_use]
    pub(super) const fn path(self) -> &'static str {
        match self {
            Self::Identity => "temporal.abstract_subject.identity",
            Self::Protocol => "temporal.abstract_subject.protocol",
            Self::ProtocolRoles => "temporal.abstract_subject.protocol.roles",
            Self::ProtocolOver => "temporal.abstract_subject.protocol.over",
            Self::ProtocolCapacities => "temporal.abstract_subject.protocol.capacities",
        }
    }
}

impl<'a> PackageRefinementSubject<'a> {
    #[implements("FR-630-AC-12", "FR-630-AC-14")]
    #[implements("FR-630-AC-13")]
    pub(super) fn bind_abstract_protocol(
        &self,
        form: &mut TemporalItem,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(), AbstractMember> {
        use fsl_package::protocol_view::ProtocolRoleModel;
        use fsl_replay::RefinementRead;
        let model = self
            .refinement
            .selected_model_packages()
            .map(|(_, abstract_model)| abstract_model);
        if form
            .abstract_subject
            .as_ref()
            .is_some_and(|subject| Some(subject.library.as_str()) != model)
        {
            return Err(AbstractMember::Identity);
        }
        let Some(selection) = form.abstract_protocol_selection.as_ref() else {
            return if matches!(self.refinement.abstract_side(), AbstractSide::Model) {
                Ok(())
            } else {
                Err(AbstractMember::Protocol)
            };
        };
        let root = self.input.package();
        let (owner, node) = match self.refinement.protocol.ok_or(AbstractMember::Protocol)? {
            filament_contract_model::RefinementKey::Local(node) => (root, node),
            filament_contract_model::RefinementKey::External(key) => {
                let owner = root
                    .dependency_views()
                    .iter()
                    .find(|owner| owner.package().name() == key.package.as_ref())
                    .ok_or(AbstractMember::Identity)?;
                (owner, &key.node)
            }
        };
        let protocol = fsl_package::protocol_view::protocol_execution_view(owner.package(), node)
            .map_err(|_| AbstractMember::Protocol)?;
        if protocol.name != selection.protocol
            || protocol.roles.len() != selection.roles.len()
            || protocol.roles.iter().any(|role| {
                let Some(name) = role.path.last() else {
                    return true;
                };
                selection.roles.get(name).is_none_or(|selected| {
                    selected.kind != "model-binding"
                        || match role.model {
                            ProtocolRoleModel::WholeModel(identity) => {
                                selected.selection != identity
                            }
                            ProtocolRoleModel::Type(model) => {
                                owner
                                    .protocol_role_model(model, bounds, storage)
                                    .map_or(true, |identity| {
                                    identity.original().package() != selected.selection
                                    })
                            }
                        }
                })
            })
        {
            return Err(AbstractMember::ProtocolRoles);
        }
        selection
            .validate_quire_assignments()
            .map_err(|_| AbstractMember::ProtocolRoles)?;
        let over = selection
            .over
            .as_ref()
            .ok_or(AbstractMember::ProtocolOver)?;
        let capacities = selection
            .capacity_bindings()
            .map_err(|_| AbstractMember::ProtocolCapacities)?;
        form.abstract_protocol_binding = Some(fsl_replay::ProtocolBindingData {
            protocol: selection.protocol.clone(),
            roles: selection
                .roles
                .iter()
                .map(|(role, binding)| fsl_eval::model_subject::RoleBinding {
                    role: role.clone(),
                    model: binding.selection.clone(),
                })
                .collect(),
            memory: fsl_eval::simulation::protocol::ResolvedMemory::resolve_package(&protocol, &[])
                .map_err(|_| AbstractMember::Protocol)?,
            over: super::protocol_item::over_instance(
                &self.binding,
                &(
                    over.reference.population.to_string(),
                    over.reference.key.clone(),
                ),
            ),
            capacities,
        });
        Ok(())
    }

    pub(super) fn new(
        input: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
        declaration: &fsl_package::CheckedNodeId,
        binding: SubjectBinding<'a>,
        limits: AnalyzeLimits,
        claim: OccurrenceKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, fsl_replay::PackageRefinementRefusal> {
        use fsl_package::AnalysisView;
        let view = input
            .package()
            .refinement_with_fairness(declaration)
            .map_err(|refusal| fsl_replay::PackageRefinementRefusal::Unsupported(refusal.fact))?;
        let refinement = read_package_refinement(
            view,
            input.package(),
            input,
            fsl_replay::OpenArgumentRows::Refuse,
            bounds,
            storage,
        )?;
        Ok(Self {
            input,
            refinement,
            binding,
            limits,
            claim,
            form: TemporalItem::default(),
        })
    }

    pub(super) fn configured(mut self, form: TemporalItem) -> Self {
        self.form = form;
        self
    }

    #[implements("FR-1030-AC-13")]
    pub(super) fn item(self, index: RequestIndex, evidence_mode: EvidenceMode) -> AnalyzeItem<'a> {
        let claim = self.claim.clone();
        AnalyzeItem::new_with_output_admission(
            index,
            Capability::TemporalSatisfaction,
            Some(DeclarationFamily::RelationClaim),
            fsl_route::Mode::Bounded,
            en1::BACKEND_ID,
            move |cancel, _engine, _claim, _diagnostic, output_owner| {
                let concrete = ModelSimulationRequest {
                    input: self.input.input().with_session_limits(self.limits.evaluation),
                    packages: self.binding.packages,
                    snapshots: self.binding.snapshots,
                    initial: self.binding.initial.clone(),
                    universes: self.binding.universes.clone(),
                    limits: fsl_eval::simulation::model::SubjectRunLimits {
                        normalization: self.limits.subject.normalization,
                        observation: self.limits.subject.observation,
                        expansion: ExpansionLimits {
                            max_candidates: self.form.max_candidates,
                        },
                        emit: self.limits.subject.emit,
                    },
                };
                run(
                    index,
                    RefinementTarget {
                        refinement: &self.refinement,
                        package: self.input,
                        claim: &self.claim,
                        binding: &self.binding,
                        evidence_mode,
                    },
                    &concrete,
                    AbstractInitial::from(self.form.abstract_initial.clone()),
                    &self.form,
                    &self.limits,
                    super::ItemControl {
                        cancel,
                        output_owner,
                    },
                )
            },
        )
        .claimed(claim)
    }
}
