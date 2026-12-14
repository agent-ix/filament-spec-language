// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-625 and FR-951: the EN-1 item over an `invariant` state clause in a
//! request that names a model subject, built from bytes as the derived
//! deadlock-freedom item is: the checked package, the request's subject
//! binding and the item's budgets are everything it needs.
//!
//! The item decides `always holds(I)`, `I` the invariant's body over every
//! object of a state whose type conforms to its context type. Its proof is
//! certified under the invariant key-context root, and its counterexample,
//! a finite prefix to the first state where `I` is false or undefined,
//! replays through `replay_model_trace` naming the invariant as its
//! `state_clause` target (FR-128).

use filament_checked::model::capability::DeclarationFamily;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{ExpansionLimits, ModelSimulationRequest};
use fsl_foundation::RequestIndex;
use fsl_replay::{
    CertificateRequest, ModelCheckItem, QualifiedName, ReplayTargetMembers, RequestTargetWire,
    TemporalCounterexample,
};
use ix_trace_rs::implements;

use super::clause_item::{replay_over, ReplayInputs, ReplayShape, CLAUSE_TRANSCRIPT};
use super::items::{run_model_item, ModelItem};
use super::{AnalyzeItem, AnalyzeLimits, SourceProvision, SubjectBinding, TemporalItem};
use crate::model_check::manifest as en1;
use crate::model_check::ModelCheckRequest;

/// The EN-1 item that decides the `invariant` state clause at `claim` (its
/// `state_clause` node and `claim` occurrence) over the binding, with the
/// budgets of `form`; `None` when `claim` names no checked invariant.
#[implements("FR-1051-AC-4")]
#[implements("FR-128-AC-20")]
pub(super) fn invariant_item<'a>(
    analysis: &super::RunInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a SourceProvision,
    claim: &OccurrenceKey,
    index: RequestIndex,
    form: &TemporalItem,
) -> Option<AnalyzeItem<'a>> {
    let (package, input) = (analysis.package, &analysis.model);
    let clause = package.checked().state_clauses().iter().find(|clause| {
        clause.is_invariant()
            && clause.identity() == claim.node()
            && clause.claim() == claim.origin()
    })?;
    let name =
        QualifiedName::new(vec![filament_exact::Identifier::new(clause.name()).ok()?]).ok()?;
    let reference_budget = super::clause_item::replay_budget(input);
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
    let item = ModelCheckItem::Invariant {
        clause: fsl_replay::InvariantClause::of(clause),
    };
    let request = ModelCheckRequest {
        fingerprint: limits.model_check_search.fingerprint,
        spill_memory_ceiling_bytes: limits.model_check_search.spill_memory_ceiling_bytes,
        workers: 1,
        temporal_clock_selections: &[],
        subject: subject(binding),
        item,
        max_depth: form.max_depth,
        limits: form.limits,
        reductions: form.reductions.clone(),
        smt_encoding: form.smt_encoding.unwrap_or_default(),
        smt_run: Default::default(),
    };
    let certificate = CertificateRequest {
        temporal_clock_selections: &[],
        subject: super::checked_model_subject(&subject(binding))?,
        package_provision: Ok(None),
        item: fsl_replay::CheckItem::Invariant {
            node: clause.identity(),
            claim: clause.claim(),
        },
        smt_encoding: form.smt_encoding.unwrap_or_default(),
    };
    let replay_binding = binding.clone();
    let max_candidates = form.max_candidates;
    let occurrence = claim.clone();
    let replay = super::clause_item::trace_replay_data(
        fsl_replay::TraceReplayRoute::Source {
            bytes: provision.wire_entries(),
            dependencies: super::request::dependency_wires(package),
            emission_selections: super::clause_item::acquire_clock_selections(package, provision),
        },
        binding,
        &limits,
        ReplayShape {
            target: RequestTargetWire::state_clause(name.clone()),
            members: ReplayTargetMembers::state_clause(name.clone()),
            node: occurrence.node().clone(),
            occurrence: occurrence.clone(),
            transcript: CLAUSE_TRANSCRIPT,
        },
        en1::BACKEND_ID,
        None,
        None,
    );
    Some(
        run_model_item(
            index,
            Some(DeclarationFamily::StateModel),
            ModelItem {
                clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                request,
                stutter_closure: false,
                certificate,
                engines: limits.engines,
                replay,
            },
        )
        .claimed(claim.clone()),
    )
}

/// FR-850, FR-940: the EN-1 item over an `invariant` state clause on the
/// package route. The clause is the one its `claim_names` row names
/// ([`fsl_eval::simulation::model::PackageModelInput::state_clause`]), the
/// model system is built from the package route's model-check input, and a
/// counterexample replays from the package bytes and the handoff supply
/// ([`fsl_replay::replay_model_trace_from_package`]), never from a source
/// provision.
pub struct PackageInvariantSubject<'a> {
    input: fsl_eval::simulation::model::ModelCheckInput<'a>,
    owner: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
    clause: &'a fsl_eval::simulation::model::StateClauseEntry,
    claim: OccurrenceKey,
    binding: SubjectBinding<'a>,
    limits: AnalyzeLimits,
    form: TemporalItem,
    package_bytes: &'a [u8],
    supply: fsl_replay::HandoffSupply<'a>,
}

/// What a package-route item reads beside its claim: the package route's
/// model-check input, its admitted bytes and handoff supply, the request's
/// binding and the shared limits.
pub struct PackageItemInputs<'a> {
    /// The package route's model-check input.
    pub input: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
    /// The admitted `checked-package.json` bytes.
    pub package_bytes: &'a [u8],
    /// The handoff's identity and equality file bytes.
    pub supply: fsl_replay::HandoffSupply<'a>,
    /// The request's subject binding.
    pub binding: SubjectBinding<'a>,
    /// The shared limits.
    pub limits: AnalyzeLimits,
    /// The caller-selected invocation identity, when this package request has one.
    pub invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
    /// The caller-selected source observation identity for function replay.
    pub source_observation: Option<fsl_semantics::model::observation::DocumentRef>,
}

impl<'a> PackageInvariantSubject<'a> {
    /// The invariant subject of the `invariant` state clause at `claim`, with
    /// the item's settings `form`; `None` when no `invariant` row names
    /// `claim`, as on the source route, so a `pre` or `post` clause that names
    /// EN-1 is never checked as an invariant.
    pub fn new(
        inputs: PackageItemInputs<'a>,
        claim: &OccurrenceKey,
        form: &TemporalItem,
    ) -> Option<Self> {
        let clause = inputs
            .input
            .state_clause(claim.node(), claim.origin())
            .filter(|clause| clause.invariant)?;
        Some(Self {
            input: inputs.input.input(),
            owner: inputs.input,
            clause,
            claim: claim.clone(),
            binding: inputs.binding,
            limits: inputs.limits,
            form: form.clone(),
            package_bytes: inputs.package_bytes,
            supply: inputs.supply,
        })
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

    /// The item that decides the invariant at `index` as the source route's
    /// `invariant_item` does.
    #[implements("FR-1051-AC-4")]
    pub fn item(self, index: RequestIndex) -> AnalyzeItem<'a> {
        let clause = fsl_replay::InvariantClause {
            name: &self.clause.name,
            node: &self.clause.identity,
            claim: &self.clause.claim,
        };
        let subject = || ModelSubject {
            simulation: self.simulation(),
            proof_bounds: self.form.proof_bounds.clone(),
        };
        let request = ModelCheckRequest {
            fingerprint: self.limits.model_check_search.fingerprint,
            spill_memory_ceiling_bytes: self.limits.model_check_search.spill_memory_ceiling_bytes,
            workers: 1,
            temporal_clock_selections: &[],
            subject: subject(),
            item: ModelCheckItem::Invariant { clause },
            max_depth: self.form.max_depth,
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
            item: fsl_replay::CheckItem::Invariant {
                node: &self.clause.identity,
                claim: &self.clause.claim,
            },
            smt_encoding: self.form.smt_encoding.unwrap_or_default(),
        };
        let claim = self.claim.clone();
        run_model_item(
            index,
            Some(DeclarationFamily::StateModel),
            ModelItem {
                clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                request,
                stutter_closure: false,
                certificate,
                engines: self.limits.engines,
                replay: self.settlement_replay_data(),
            },
        )
        .claimed(claim)
    }

    fn settlement_replay_data(
        &self,
    ) -> Result<fsl_replay::TraceReplayData<'a>, fsl_replay::ReplayRefusal> {
        let fault = || {
            fsl_replay::ReplayRefusal::Fault(filament_semantic_value::catalog::InternalFault::new(
                "analyze",
                "invariant-name",
            ))
        };
        let name = QualifiedName::new(vec![
            filament_exact::Identifier::new(&self.clause.name).map_err(|_| fault())?
        ])
        .map_err(|_| fault())?;
        super::clause_item::trace_replay_data(
            fsl_replay::TraceReplayRoute::Package {
                bytes: self.package_bytes,
                supply: self.supply,
            },
            &self.binding,
            &self.limits,
            ReplayShape {
                target: RequestTargetWire::state_clause(name.clone()),
                members: ReplayTargetMembers::state_clause(name),
                node: self.claim.node().clone(),
                occurrence: self.claim.clone(),
                transcript: CLAUSE_TRANSCRIPT,
            },
            en1::BACKEND_ID,
            None,
            None,
        )
    }

    /// FR-128's replay of `payload` over the package bytes and the handoff
    /// supply, naming the invariant as its `state_clause` target.
    #[implements("FR-128-AC-20")]
    fn replay(
        &self,
        payload: &TemporalCounterexample,
        cancel: &filament_exact::Cancel,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
        super::clause_item::poll_replay_cancel(cancel)?;
        let fault = |cause: &'static str| {
            fsl_replay::ReplayRefusal::Fault(filament_semantic_value::catalog::InternalFault::new(
                "analyze", cause,
            ))
        };
        let identifier = filament_exact::Identifier::new(&self.clause.name)
            .map_err(|_| fault("invariant-name"))?;
        let name = QualifiedName::new(vec![identifier]).map_err(|_| fault("invariant-name"))?;
        let package = super::clause_item::read_package(self.package_bytes, &self.limits)?;
        let (wire, envelope) = super::clause_item::request_and_envelope(
            super::clause_item::WireParts {
                package,
                dependencies: Vec::new(),
                binding: &self.binding,
                limits: &self.limits,
                byte_provision: Vec::new(),
                backend: en1::BACKEND_ID,
                invocation: None,
                source_observation: None,
            },
            ReplayShape {
                target: RequestTargetWire::state_clause(name.clone()),
                members: ReplayTargetMembers::state_clause(name),
                node: self.claim.node().clone(),
                occurrence: self.claim.clone(),
                transcript: CLAUSE_TRANSCRIPT,
            },
            payload,
            output_owner,
        )?;
        fsl_replay::replay_model_trace_from_package(
            wire,
            self.binding.packages,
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
