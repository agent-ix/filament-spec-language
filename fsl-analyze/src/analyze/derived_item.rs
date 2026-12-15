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
use filament_exact::{Identifier, Meter};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters, ModelSubject};
use fsl_eval::simulation::model::{ExpansionLimits, ModelSimState, ModelSimulationRequest};
use fsl_eval::temporal::AtomReading;
use fsl_foundation::RequestIndex;
use fsl_replay::{
    CertificateRequest, ModelCheckItem, ModelTraceSubject, QualifiedName, ReplayRefusal,
    TemporalCounterexample,
};
use fsl_route::request::ItemKind;
use fsl_semantics::model::footprint::{FootprintRefusal, SymbolicLocation};
use ix_trace_rs::implements;

use super::clause_item::{request_and_envelope_model_subject, ReplayInputs, WireParts};
use super::items::{joined_replay, run_model_item, ModelItem};
use super::{AnalyzeItem, AnalyzeLimits, SourceProvision, SubjectBinding, TemporalItem};
use crate::claim_family::claim_family;
use crate::model_check::manifest as en1;
use crate::model_check::ModelCheckRequest;

/// The synthetic function name retained for protocol/function replay routes;
/// model-derived deadlock replay uses `ModelSubjectTarget` directly.
const DERIVED_TARGET: &str = "derived_item";

/// The function target used by protocol replay, whose checked protocol item
/// is represented by its caller-selected function target.
pub(crate) fn derived_target() -> Option<QualifiedName> {
    QualifiedName::new(vec![Identifier::new(DERIVED_TARGET).ok()?]).ok()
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
        _meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        Err(Self::fault())
    }

    fn activation(
        &self,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        Err(Self::fault())
    }

    fn activation_reads(&self) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        Ok(BTreeSet::new())
    }

    fn reads(&self, _atom: FormulaNodeId) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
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
) -> Option<AnalyzeItem<'a>> {
    let package = analysis.package;
    let mut item = deadlock_model_item(analysis, binding, limits, provision, claim, form)?;
    item.replay = joined_replay(item.replay, package.checked().terminal_keys());
    let family = claim_family(package, ItemKind::DeadlockFreedom, claim);
    Some(run_model_item(index, family, item).claimed(claim.clone()))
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
) -> Option<ModelItem<'a>> {
    let (package, input) = (analysis.package, &analysis.model);
    let input = input.clone();
    let simulation = move |binding: &SubjectBinding<'a>| ModelSimulationRequest {
        input: input.clone(),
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
            meter: limits.subject.meter,
            emit: limits.subject.emit,
        },
    };
    let subject = |binding: &SubjectBinding<'a>| ModelSubject {
        simulation: simulation(binding),
        proof_bounds: form.proof_bounds.clone(),
    };
    let (binding, form, claim) = (binding.clone(), form.clone(), claim.clone());
    let search = limits.effective_model_check_search();
    let request = ModelCheckRequest {
        fingerprint: search.fingerprint,
        spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
        workers: 1,
        temporal_clock_selections: &[],
        subject: subject(&binding),
        item: ModelCheckItem::DeadlockFreedom,
        max_depth: None,
        limits: form.limits,
        reductions: form.reductions.clone(),
        smt_encoding: form.smt_encoding.unwrap_or_default(),
        smt_run: Default::default(),
    };
    let certificate = CertificateRequest {
        temporal_clock_selections: &[],
        subject: super::checked_model_subject(&subject(&binding))?,
        package_provision: Ok(None),
        item: fsl_replay::CheckItem::DeadlockFreedom,
        smt_encoding: form.smt_encoding.unwrap_or_default(),
    };
    let replay = super::clause_item::trace_replay_data(
        fsl_replay::TraceReplayRoute::Source {
            bytes: provision.wire_entries(),
            dependencies: fsl_replay_engine::source_acquisition::dependency_wires(package),
            emission_selections: fsl_replay_engine::source_acquisition::acquire_clock_selections(package, provision),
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
    );
    Some(ModelItem {
        clocks: fsl_replay::SettlementClockSelection::RetainedNative,
        request,
        stutter_closure: false,
        certificate,
        engines: limits.engines,
        replay,
    })
}

/// FR-128's replay of a derived deadlock-freedom counterexample, in the
/// envelope that names the item by its anchor.
#[implements("FR-071-AC-34", "FR-128-AC-19")]
fn replay_derived(
    inputs: &ReplayInputs<'_, '_>,
    claim: &OccurrenceKey,
    payload: &TemporalCounterexample,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<fsl_replay::ModelTraceReplayResult, ReplayRefusal> {
    super::clause_item::poll_replay_cancel(inputs.cancel)?;
    let emission = crate::provider::emit_selected(
        inputs.package,
        &super::clause_item::clock_selections(inputs.package, inputs.provision),
        inputs.limits.subject.emit,
    )
    .map_err(|_| ReplayRefusal::Fault(InternalFault::new("analyze", "package-emission")))?;
    let package = super::clause_item::read_package(emission.package().bytes(), inputs.limits)?;
    let (wire, target, envelope) = request_and_envelope_model_subject(
        WireParts {
            package,
            dependencies: fsl_replay_engine::source_acquisition::dependency_wires(inputs.package),
            binding: inputs.binding,
            limits: inputs.limits,
            byte_provision: inputs.provision.wire_entries(),
            backend: inputs.backend,
            invocation: None,
            source_observation: None,
        },
        claim,
        payload,
        output_owner,
    )?;
    fsl_replay::replay_model_subject(
        wire,
        inputs.binding.packages,
        fsl_replay::ModelSubjectReplayEvidence {
            target,
            subject: &ModelTraceSubject {
                timed: inputs.timed.clone(),
                initial: inputs.binding.initial.clone(),
                universes: inputs.binding.universes.clone(),
                expansion: ExpansionLimits {
                    max_candidates: inputs.max_candidates,
                },
                stutter_closure: inputs.stutter_closure,
            },
            envelope: &envelope,
        },
        inputs.reference_budget.clone(),
        inputs.limits.replay,
        inputs.cancel,
    )
}

/// FR-850, FR-940: the derived deadlock-freedom item anchored at a model
/// subject's `model_root` occurrence on the package route. The model system
/// is built from the package route's model-check input
/// ([`fsl_eval::simulation::model::PackageModelInput::of`]), and a
/// counterexample replays from the package bytes and the handoff supply
/// ([`fsl_replay::replay_model_trace_from_package`]), never from a source
/// provision. [`super::derived_model_item`] joins its anchor and terminal
/// declarations against the admitted package's model selections.
pub struct PackageDeadlockSubject<'a> {
    input: fsl_eval::simulation::model::ModelCheckInput<'a>,
    owner: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
    claim: OccurrenceKey,
    binding: SubjectBinding<'a>,
    limits: AnalyzeLimits,
    form: TemporalItem,
    package_bytes: &'a [u8],
    supply: fsl_replay::HandoffSupply<'a>,
    invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
}

impl<'a> PackageDeadlockSubject<'a> {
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
        form: &TemporalItem,
    ) -> Self {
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
        )
    }

    /// The package route's deadlock-freedom subject with the caller-selected
    /// function invocation identity for counterexample replay.
    pub fn new_with_invocation(
        inputs: super::PackageItemInputs<'a>,
        claim: &OccurrenceKey,
        form: &TemporalItem,
    ) -> Self {
        let super::PackageItemInputs {
            input: package,
            package_bytes,
            supply,
            binding,
            limits,
            invocation,
            source_observation: _,
        } = inputs;
        Self {
            input: package.input(),
            owner: package,
            claim: claim.clone(),
            binding,
            limits,
            form: form.clone(),
            package_bytes,
            supply,
            invocation,
        }
    }

    /// The EN-1 run, its certificate check and its bytes-only replay, which
    /// [`super::derived_model_item`] settles against the request item; no
    /// `max_depth`, since a derived item is an exhaustive search (FSpec
    /// FR-368-AC-20).
    #[implements("FR-1051-AC-4")]
    #[implements("FR-255-AC-49")]
    pub fn model_item(self) -> ModelItem<'a> {
        let subject = || ModelSubject {
            simulation: self.simulation(),
            proof_bounds: self.form.proof_bounds.clone(),
        };
        let search = self.limits.effective_model_check_search();
        let request = ModelCheckRequest {
            fingerprint: search.fingerprint,
            spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
            workers: 1,
            temporal_clock_selections: &[],
            subject: subject(),
            item: ModelCheckItem::DeadlockFreedom,
            max_depth: None,
            limits: self.form.limits,
            reductions: self.form.reductions.clone(),
            smt_encoding: self.form.smt_encoding.unwrap_or_default(),
            smt_run: Default::default(),
        };
        let certificate = CertificateRequest {
            temporal_clock_selections: &[],
            subject: fsl_replay::CheckedSubject {
                package: fsl_replay::SubjectPackage::Package(self.owner),
                binding: self.binding.clone(),
                limits: self.simulation().limits,
                proof_bounds: self.form.proof_bounds.clone(),
                reference_budget: None,
            },
            package_provision: Ok(None),
            item: fsl_replay::CheckItem::DeadlockFreedom,
            smt_encoding: self.form.smt_encoding.unwrap_or_default(),
        };
        ModelItem {
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            request,
            stutter_closure: false,
            certificate,
            engines: self.limits.engines,
            replay: super::clause_item::trace_replay_data(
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
            ),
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
            input: self.input.clone(),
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
                meter: self.limits.subject.meter,
                emit: self.limits.subject.emit,
            },
        }
    }

    /// FR-128's replay of `payload` over the package bytes and the handoff
    /// supply, in the envelope that names the item by its anchor: the request
    /// carries the package and the subject's documents and no source
    /// provision.
    #[implements("FR-128-AC-20")]
    fn replay(
        &self,
        payload: &TemporalCounterexample,
        cancel: &filament_exact::Cancel,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<fsl_replay::ModelTraceReplayResult, ReplayRefusal> {
        super::clause_item::poll_replay_cancel(cancel)?;
        let package = super::clause_item::read_package(self.package_bytes, &self.limits)?;
        let (wire, target, envelope) = request_and_envelope_model_subject(
            WireParts {
                package,
                dependencies: Vec::new(),
                binding: &self.binding,
                limits: &self.limits,
                byte_provision: Vec::new(),
                backend: en1::BACKEND_ID,
                invocation: self.invocation.as_ref(),
                source_observation: None,
            },
            &self.claim,
            payload,
            output_owner,
        )?;
        fsl_replay::replay_model_subject_from_package(
            wire,
            self.binding.packages,
            target,
            self.supply,
            &fsl_replay::ModelTraceSubject {
                timed: None,
                initial: self.binding.initial.clone(),
                universes: self.binding.universes.clone(),
                expansion: ExpansionLimits {
                    max_candidates: self.form.max_candidates,
                },
                stutter_closure: false,
            },
            &envelope,
            super::clause_item::replay_budget(&self.owner.input()),
            self.limits.replay,
            cancel,
        )
    }
}
