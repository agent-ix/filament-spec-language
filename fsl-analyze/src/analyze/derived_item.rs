// SPDX-License-Identifier: AGPL-3.0-or-later
//! The EN-1 item over a derived `deadlock-freedom` request item (FR-626,
//! FR-124, FSpec FR-368), built from bytes as [`super::ClauseSubject`] builds
//! an authored clause's: the checked package, the request's subject binding
//! and the item's budgets are everything it needs.
//!
//! The item decides that every reachable state either enables a step or
//! satisfies a `terminal` declaration of the unit, so it reads no `holds`
//! atom; its counterexample replays through `replay_model_trace` over the
//! same source, named by the subject's `model_root` anchor (FR-128).

use std::collections::BTreeSet;

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Bounds, Stop, StorageBudget};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters, ModelSubject};
use fsl_eval::simulation::model::{ExpansionLimits, ModelSimState, ModelSimulationRequest};
use fsl_eval::temporal::AtomReading;
use fsl_foundation::qualified_name::QualifiedNameError;
use fsl_foundation::RequestIndex;
use fsl_replay::{CertificateRequest, ModelCheckItem, QualifiedName};
use fsl_route::request::ItemKind;
use fsl_semantics::model::footprint::{FootprintDerivationError, SymbolicLocation};
use ix_trace_rs::implements;

use super::items::{joined_replay, run_model_item, ModelItem};
use super::{AnalyzeItem, AnalyzeLimits, SourceProvision, SubjectBinding, TemporalItem};
use crate::claim_family::claim_family;
use crate::model_check::manifest as en1;
use crate::model_check::ModelCheckRequest;

/// The synthetic function name retained for protocol/function replay routes;
/// model-derived deadlock replay uses `ModelSubjectTarget` directly.
const DERIVED_TARGET: &str = "derived_item";

/// The function target used by protocol replay, whose checked protocol item
/// is represented by its caller-selected function target, admitted under the
/// caller's bounds. `Ok(None)` when the name is not formed; a kernel stop while
/// admitting it is the `Err`, never an absent target.
///
/// # Errors
///
/// The kernel stop that ended the admission.
pub(crate) fn derived_target(
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<QualifiedName>, Stop> {
    match QualifiedName::unqualified(DERIVED_TARGET, bounds, storage) {
        Ok(name) => Ok(Some(name)),
        Err(QualifiedNameError::Invalid(_)) => Ok(None),
        Err(QualifiedNameError::Stopped(stop)) => Err(stop),
    }
}

/// The letters of a derived item: it has no `holds` atom and no activation,
/// so a read of either is a fault of the engine, never a reading.
pub(crate) struct NoLetters;

impl NoLetters {
    fn fault() -> AtomStop {
        AtomStop::Fault(InternalFault::new(
            "analyze",
            "a-derived-item-reads-no-atom",
        ))
    }
}

impl ModelLetters for NoLetters {
    fn atom(
        &self,
        _atom: FormulaNodeId,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _exec: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        Err(Self::fault())
    }

    fn activation(
        &self,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _exec: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        Err(Self::fault())
    }

    fn activation_reads(
        &self,
        _exec: &EvalContext<'_>,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError> {
        Ok(BTreeSet::new())
    }

    fn reads(
        &self,
        _atom: FormulaNodeId,
        _exec: &EvalContext<'_>,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError> {
        Ok(BTreeSet::new())
    }
}

/// The EN-1 item that decides the derived deadlock-freedom item anchored at
/// `claim` (the `model_root` occurrence of the subject's one selection) over
/// the binding, with the item's budgets. A derived item carries no `max_depth` (FSpec
/// FR-368-AC-20), so the search has no horizon.
pub(super) fn deadlock_item<'a>(
    analysis: &super::RunInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a SourceProvision,
    claim: &OccurrenceKey,
    index: RequestIndex,
    form: &TemporalItem,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    exec: &EvalContext<'_>,
) -> Result<Option<AnalyzeItem<'a>>, Stop> {
    let package = analysis.package;
    let Some(mut item) = deadlock_model_item(
        analysis,
        binding,
        limits,
        provision,
        claim,
        form,
        evidence_mode,
        exec,
    )? else {
        return Ok(None);
    };
    item.replay = joined_replay(item.replay, package.checked().terminal_keys());
    let family = claim_family(package, ItemKind::DeadlockFreedom, claim);
    Ok(Some(
        run_model_item(index, family, item).claimed(claim.clone()),
    ))
}

/// The source route's EN-1 run of the derived deadlock-freedom item anchored
/// at `claim`, its certificate check and its replay over the source
/// provision, which [`super::derived_model_item`] settles against the
/// request item; `None` when the derived replay target is not formed.
#[implements("FR-1051-AC-4")]
#[implements("FR-128-AC-20")]
#[implements("FR-1051-AC-4", "FR-071-AC-34")]
#[implements("FR-255-AC-49")]
pub fn deadlock_model_item<'a>(
    analysis: &super::RunInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a SourceProvision,
    claim: &OccurrenceKey,
    form: &TemporalItem,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    exec: &EvalContext<'_>,
) -> Result<Option<ModelItem<'a>>, Stop> {
    let (package, input) = (analysis.package, &analysis.model);
    let input = input.clone();
    let simulation = move |binding: &SubjectBinding<'a>| ModelSimulationRequest {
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
    let proof_bounds = form
        .proof_bounds
        .iter()
        .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
        .collect::<Result<Vec<_>, _>>()?;
    let (binding, form, claim) = (binding.clone(), form.clone(), claim.clone());
    let search = limits.effective_model_check_search();
    let request = ModelCheckRequest {
        native_execution_limits: limits.engines.native_execution_limits(),
        fingerprint: search.fingerprint,
        spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
        workers: 1,
        temporal_clock_selections: &[],
        subject: ModelSubject {
            simulation: simulation(&binding),
            proof_bounds,
        },
        item: ModelCheckItem::DeadlockFreedom,
        max_depth: None,
        limits: form.limits,
        reductions: form.reductions.clone(),
        smt_encoding: form.smt_encoding.unwrap_or_default(),
        smt_run: Default::default(),
    };
    let certificate = if evidence_mode.is_checked() {
        Some(CertificateRequest {
            temporal_clock_selections: &[],
            subject: match super::checked_model_subject(&request.subject, exec)? {
                Some(subject) => subject,
                None => return Ok(None),
            },
            package_provision: Ok(None),
            item: fsl_replay::CheckItem::DeadlockFreedom,
            smt_encoding: form.smt_encoding.unwrap_or_default(),
        })
    } else {
        None
    };
    let replay = evidence_mode.is_checked().then(|| super::clause_item::trace_replay_data(
        fsl_replay::TraceReplayRoute::Source {
            bytes: provision.wire_entries(),
            dependencies: crate::source_acquisition::dependency_wires(package),
            emission_selections: crate::source_acquisition::acquire_clock_selections(
                package, provision,
            ),
        },
        &binding,
        &limits,
        super::clause_item::ReplayShape {
            target: fsl_replay::RequestTargetWire::default(),
            members: Default::default(),
            node: claim.node().clone(),
            occurrence: claim.clone(),
            transcript: super::clause_item::CLAUSE_TRANSCRIPT,
        },
        en1::BACKEND_ID,
        None,
        None,
    ));
    Ok(Some(ModelItem {
        clocks: fsl_replay::SettlementClockSelection::RetainedNative,
        evidence_mode,
        request,
        stutter_closure: false,
        certificate,
        engines: limits.engines,
        value: limits.value,
        replay,
    }))
}

/// FR-850, FR-940: the derived deadlock-freedom item anchored at a model
/// subject's `model_root` occurrence on the package route. The model system
/// is built from the package route's model-check input
/// ([`fsl_eval::simulation::model::PackageModelInput::of`]), and a
/// counterexample replays from the package bytes and the handoff supply
/// ([`fsl_replay::replay_model_trace_from_package`]), never from a source
/// provision. [`super::derived_model_item`] joins its anchor and terminal
/// declarations against the admitted package's model selections.
pub struct PackageDeadlockSubject<'a, 'f> {
    input: fsl_eval::simulation::model::ModelCheckInput<'a>,
    owner: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
    claim: OccurrenceKey,
    binding: SubjectBinding<'a>,
    limits: AnalyzeLimits,
    form: &'f TemporalItem,
    proof_bounds: Vec<fsl_foundation::bound::ProofBound>,
    certificate_proof_bounds: Option<Vec<fsl_foundation::bound::ProofBound>>,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    package_bytes: &'a [u8],
    supply: fsl_replay::HandoffSupply<'a>,
}

impl<'a, 'f> PackageDeadlockSubject<'a, 'f> {
    /// The deadlock-freedom subject anchored at `claim` over `package`, the
    /// package route's model-check input, whose admitted bytes are
    /// `package_bytes` and whose handoff supply is `supply`, with the item's
    /// settings `form`.
    pub fn new(
        package: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
        package_bytes: &'a [u8],
        supply: fsl_replay::HandoffSupply<'a>,
        binding: SubjectBinding<'a>,
        limits: AnalyzeLimits,
        claim: &OccurrenceKey,
        form: &'f TemporalItem,
        exec: &EvalContext<'_>,
    ) -> Result<Self, Stop> {
        Self::new_with_invocation(
            super::PackageItemInputs {
                input: package,
                package_bytes,
                supply,
                binding,
                limits,
                invocation: None,
                source_observation: None,
            },
            claim,
            form,
            exec,
        )
    }

    /// The package route's deadlock-freedom subject from the original item inputs.
    pub fn new_with_invocation(
        inputs: super::PackageItemInputs<'a>,
        claim: &OccurrenceKey,
        form: &'f TemporalItem,
        exec: &EvalContext<'_>,
    ) -> Result<Self, Stop> {
        Self::new_with_invocation_and_evidence(
            inputs,
            claim,
            form,
            fsl_foundation::evidence::EvidenceMode::Checked,
            exec,
        )
    }

    /// The package route's deadlock-freedom subject under the request's
    /// evidence policy.
    pub fn new_with_invocation_and_evidence(
        inputs: super::PackageItemInputs<'a>,
        claim: &OccurrenceKey,
        form: &'f TemporalItem,
        evidence_mode: fsl_foundation::evidence::EvidenceMode,
        exec: &EvalContext<'_>,
    ) -> Result<Self, Stop> {
        let super::PackageItemInputs {
            input: package,
            package_bytes,
            supply,
            binding,
            limits,
            invocation: _invocation,
            source_observation: _,
        } = inputs;
        let copy_proof_bounds = || {
            form.proof_bounds
                .iter()
                .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
                .collect::<Result<Vec<_>, Stop>>()
        };
        let proof_bounds = copy_proof_bounds()?;
        let certificate_proof_bounds = evidence_mode.is_checked().then(copy_proof_bounds).transpose()?;
        Ok(Self {
            input: package.input(),
            owner: package,
            claim: claim.clone(),
            binding,
            limits,
            form,
            proof_bounds,
            certificate_proof_bounds,
            evidence_mode,
            package_bytes,
            supply,
        })
    }

    /// The EN-1 run, its certificate check and its bytes-only replay, which
    /// [`super::derived_model_item`] settles against the request item; no
    /// `max_depth`, since a derived item is an exhaustive search (FSpec
    /// FR-368-AC-20).
    #[implements("FR-1051-AC-4")]
    #[implements("FR-255-AC-49")]
    pub fn model_item(self) -> ModelItem<'a> {
        let request_simulation = self.simulation();
        let certificate = self.certificate_proof_bounds.map(|proof_bounds| {
            CertificateRequest {
                temporal_clock_selections: &[],
                subject: fsl_replay::CheckedSubject {
                    package: fsl_replay::SubjectPackage::Package(self.owner),
                    binding: self.binding.clone(),
                    limits: request_simulation.limits,
                    proof_bounds,
                    reference_budget: None,
                    expansions: Default::default(),
                },
                package_provision: Ok(None),
                item: fsl_replay::CheckItem::DeadlockFreedom,
                smt_encoding: self.form.smt_encoding.unwrap_or_default(),
            }
        });
        let subject = ModelSubject {
            simulation: request_simulation,
            proof_bounds: self.proof_bounds,
        };
        let search = self.limits.effective_model_check_search();
        let request = ModelCheckRequest {
            native_execution_limits: self.limits.engines.native_execution_limits(),
            fingerprint: search.fingerprint,
            spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
            workers: 1,
            temporal_clock_selections: &[],
            subject,
            item: ModelCheckItem::DeadlockFreedom,
            max_depth: None,
            limits: self.form.limits,
            reductions: self.form.reductions.clone(),
            smt_encoding: self.form.smt_encoding.unwrap_or_default(),
            smt_run: Default::default(),
        };
        ModelItem {
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            evidence_mode: self.evidence_mode,
            request,
            stutter_closure: false,
            certificate,
            engines: self.limits.engines,
            value: self.limits.value,
            replay: self.evidence_mode.is_checked().then(|| super::clause_item::trace_replay_data(
                fsl_replay::TraceReplayRoute::Package {
                    bytes: self.package_bytes,
                    supply: self.supply,
                },
                &self.binding,
                &self.limits,
                super::clause_item::ReplayShape {
                    target: fsl_replay::RequestTargetWire::default(),
                    members: Default::default(),
                    node: self.claim.node().clone(),
                    occurrence: self.claim.clone(),
                    transcript: super::clause_item::CLAUSE_TRANSCRIPT,
                },
                en1::BACKEND_ID,
                None,
                None,
            )),
        }
    }

    /// The `temporal-satisfaction` item that decides the derived
    /// deadlock-freedom item at `index` as the source route's does: its
    /// replay joined with the package's terminal declarations, keyed by
    /// their model's selection identity (FR-411).
    pub fn item(self, index: RequestIndex) -> AnalyzeItem<'a> {
        let claim = self.claim.clone();
        let keys = self.input.terminal_keys();
        let mut item = self.model_item();
        item.replay = joined_replay(item.replay, keys);
        run_model_item(
            index,
            crate::claim_family::kind_family(ItemKind::DeadlockFreedom),
            item,
        )
        .claimed(claim)
    }

    fn simulation(&self) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input: self
                .input
                .clone()
                .with_session_limits(self.limits.evaluation),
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
        }
    }
}
