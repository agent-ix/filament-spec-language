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
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{ExpansionLimits, ModelSimulationRequest};
use fsl_foundation::RequestIndex;
use fsl_replay::{
    CertificateRequest, ModelCheckItem, QualifiedName, ReplayTargetMembers, RequestTargetWire,
};
use ix_trace_rs::implements;

use super::clause_item::{ReplayShape, CLAUSE_TRANSCRIPT};
use super::items::{run_model_item, run_model_item_with_finite_induction, ModelItem};
use super::{AnalyzeItem, AnalyzeLimits, SourceProvision, SubjectBinding, TemporalItem};
use crate::model_check::manifest as en1;
use crate::model_check::ModelCheckRequest;

/// The EN-1 item that decides the `invariant` state clause at `claim` (its
/// `state_clause` node and `claim` occurrence) over the binding, with the
/// budgets of `form`; `None` when `claim` names no checked invariant.
#[implements("FR-1051-AC-4")]
#[implements("FR-128-AC-20")]
#[implements("FR-255-AC-49")]
pub(super) fn invariant_item<'a>(
    analysis: &super::RunInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a SourceProvision,
    claim: &OccurrenceKey,
    index: RequestIndex,
    form: &TemporalItem,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    exec: &EvalContext<'_>,
) -> Result<Option<AnalyzeItem<'a>>, filament_exact::Stop> {
    let (package, input) = (analysis.package, &analysis.model);
    let Some(clause) = package.checked().state_clauses().iter().find(|clause| {
        clause.is_invariant()
            && clause.identity() == claim.node()
            && clause.claim() == claim.origin()
    }) else {
        return Ok(None);
    };
    let name = match filament_exact::Identifier::construct(
        clause.name().to_owned(),
        exec.bounds(),
        exec.builder(),
    ) {
        Ok(segment) => match QualifiedName::new(vec![segment]) {
            Ok(name) => name,
            Err(_) => return Ok(None),
        },
        Err(filament_exact::Stop::Semantic(filament_exact::SemanticStop::InvalidIdentifier)) => {
            return Ok(None)
        }
        Err(stop) => return Err(stop),
    };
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
    let subject = |binding: &SubjectBinding<'a>| -> Result<ModelSubject<'a>, filament_exact::Stop> {
        Ok(ModelSubject {
            simulation: simulation(binding),
            proof_bounds: copy_proof_bounds(form, exec)?,
        })
    };
    let item = ModelCheckItem::Invariant {
        clause: fsl_replay::InvariantClause::of(clause),
    };
    let search = limits.effective_model_check_search();
    let request = ModelCheckRequest {
        fingerprint: search.fingerprint,
        spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
        workers: 1,
        temporal_clock_selections: &[],
        subject: subject(binding)?,
        item,
        max_depth: form.max_depth,
        limits: form.limits,
        reductions: form.reductions.clone(),
        smt_encoding: form.smt_encoding.unwrap_or_default(),
        smt_run: Default::default(),
    };
    let prepare_replay = evidence_mode.is_checked() || search.fingerprint.is_some();
    let certificate = if prepare_replay {
        let Some(certificate_subject) =
            fsl_replay::checked_subject(&simulation(binding), copy_proof_bounds(form, exec)?)
        else {
            return Ok(None);
        };
        Some(CertificateRequest {
            temporal_clock_selections: &[],
            subject: certificate_subject,
            package_provision: Ok(None),
            item: fsl_replay::CheckItem::Invariant {
                node: clause.identity(),
                claim: clause.claim(),
            },
            smt_encoding: form.smt_encoding.unwrap_or_default(),
        })
    } else {
        None
    };
    let occurrence = claim.clone();
    let replay = prepare_replay.then(|| super::clause_item::trace_replay_data(
        fsl_replay::TraceReplayRoute::Source {
            bytes: provision.wire_entries(),
            dependencies: crate::source_acquisition::dependency_wires(package),
            emission_selections: crate::source_acquisition::acquire_clock_selections(
                package, provision,
            ),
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
    ));
    // Explicit exploration settings require the existing native search. Its
    // default ceilings do not preclude proving an ordinary invariant directly.
    let finite_induction = !evidence_mode.is_checked()
        && form.max_depth.is_none()
        && form.requested_limits.is_empty()
        && !form.max_candidates_requested
        && form.proof_bounds.is_empty()
        && form.reductions.is_empty()
        && form.seed.is_none()
        && form.witness_samples.is_none()
        && search.fingerprint.is_none()
        && search.spill_memory_ceiling_bytes.is_none()
        && [
            fsl_foundation::Setting::ModelCheckMaxStates,
            fsl_foundation::Setting::ModelCheckMaxTransitions,
            fsl_foundation::Setting::ModelCheckMaxAutomatonStates,
            fsl_foundation::Setting::ExpansionMaxCandidates,
            fsl_foundation::Setting::AnalysisRetainedBytes,
        ]
        .into_iter()
        .all(|setting| limits.engines.get(setting).is_none());
    Ok(Some(
        run_model_item_with_finite_induction(
            index,
            Some(DeclarationFamily::StateModel),
            ModelItem {
                clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                evidence_mode,
                request,
                stutter_closure: false,
                certificate,
                engines: limits.engines,
                value: limits.value,
                replay,
            },
            finite_induction,
        )
        .claimed(claim.clone()),
    ))
}

fn copy_proof_bounds(
    form: &TemporalItem,
    exec: &EvalContext<'_>,
) -> Result<Vec<fsl_foundation::bound::ProofBound>, filament_exact::Stop> {
    form.proof_bounds
        .iter()
        .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
        .collect()
}

/// FR-850, FR-940: the EN-1 item over an `invariant` state clause on the
/// package route. The clause is the one its `claim_names` row names
/// ([`fsl_eval::simulation::model::PackageModelInput::state_clause`]), the
/// model system is built from the package route's model-check input, and a
/// counterexample replays from the package bytes and the handoff supply
/// ([`fsl_replay::replay_model_trace_from_package`]), never from a source
/// provision.
pub struct PackageInvariantSubject<'a, 'f> {
    input: fsl_eval::simulation::model::ModelCheckInput<'a>,
    clause: &'a fsl_eval::simulation::model::StateClauseEntry,
    claim: OccurrenceKey,
    binding: SubjectBinding<'a>,
    limits: AnalyzeLimits,
    form: &'f TemporalItem,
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

impl<'a, 'f> PackageInvariantSubject<'a, 'f> {
    /// The invariant subject of the `invariant` state clause at `claim`, with
    /// the item's settings `form`; `None` when no `invariant` row names
    /// `claim`, as on the source route, so a `pre` or `post` clause that names
    /// EN-1 is never checked as an invariant.
    pub fn new(
        inputs: PackageItemInputs<'a>,
        claim: &OccurrenceKey,
        form: &'f TemporalItem,
    ) -> Option<Self> {
        let clause = inputs
            .input
            .state_clause(claim.node(), claim.origin())
            .filter(|clause| clause.invariant)?;
        Some(Self {
            input: inputs.input.input(),
            clause,
            claim: claim.clone(),
            binding: inputs.binding,
            limits: inputs.limits,
            form,
            package_bytes: inputs.package_bytes,
            supply: inputs.supply,
        })
    }

    fn simulation(&self) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input: self.input.clone().with_session_limits(self.limits.evaluation),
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

    /// The item that decides the invariant at `index` as the source route's
    /// `invariant_item` does.
    #[implements("FR-1051-AC-4")]
    #[implements("FR-255-AC-49")]
    pub fn item(
        self,
        index: RequestIndex,
        exec: &EvalContext<'_>,
    ) -> Result<Option<AnalyzeItem<'a>>, filament_exact::Stop> {
        self.item_with_evidence_mode(
            index,
            exec,
            fsl_foundation::evidence::EvidenceMode::Off,
        )
    }

    pub(crate) fn item_with_evidence_mode(
        self,
        index: RequestIndex,
        exec: &EvalContext<'_>,
        evidence_mode: fsl_foundation::evidence::EvidenceMode,
    ) -> Result<Option<AnalyzeItem<'a>>, filament_exact::Stop> {
        let clause = fsl_replay::InvariantClause {
            name: &self.clause.name,
            node: &self.clause.identity,
            claim: &self.clause.claim,
        };
        let subject = || -> Result<ModelSubject<'a>, filament_exact::Stop> {
            Ok(ModelSubject {
                simulation: self.simulation(),
                proof_bounds: copy_proof_bounds(self.form, exec)?,
            })
        };
        let search = self.limits.effective_model_check_search();
        let request = ModelCheckRequest {
            fingerprint: search.fingerprint,
            spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
            workers: 1,
            temporal_clock_selections: &[],
            subject: subject()?,
            item: ModelCheckItem::Invariant { clause },
            max_depth: self.form.max_depth,
            limits: self.form.limits,
            reductions: self.form.reductions.clone(),
            smt_encoding: self.form.smt_encoding.unwrap_or_default(),
            smt_run: Default::default(),
        };
        let prepare_replay = evidence_mode.is_checked() || search.fingerprint.is_some();
        let certificate = if prepare_replay {
            let Some(certificate_subject) =
                fsl_replay::checked_subject(&self.simulation(), copy_proof_bounds(self.form, exec)?)
            else {
                return Ok(None);
            };
            Some(CertificateRequest {
                temporal_clock_selections: &[],
                subject: certificate_subject,
                package_provision: Ok(None),
                item: fsl_replay::CheckItem::Invariant {
                    node: &self.clause.identity,
                    claim: &self.clause.claim,
                },
                smt_encoding: self.form.smt_encoding.unwrap_or_default(),
            })
        } else {
            None
        };
        let claim = self.claim.clone();
        Ok(Some(
            run_model_item(
                index,
                Some(DeclarationFamily::StateModel),
                ModelItem {
                    clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                    evidence_mode,
                    request,
                    stutter_closure: false,
                    certificate,
                    engines: self.limits.engines,
                    value: self.limits.value,
                    replay: prepare_replay.then(|| self.settlement_replay_data(exec)),
                },
            )
            .claimed(claim),
        ))
    }

    fn settlement_replay_data(
        &self,
        exec: &EvalContext<'_>,
    ) -> Result<fsl_replay::TraceReplayData<'a>, fsl_replay::ReplayRefusal> {
        let fault = || {
            fsl_replay::ReplayRefusal::Fault(filament_semantic_value::catalog::InternalFault::new(
                "analyze",
                "invariant-name",
            ))
        };
        let segment = filament_exact::Identifier::construct(
            self.clause.name.clone(),
            exec.bounds(),
            exec.builder(),
        )
        .map_err(fsl_replay::ReplayRefusal::ValueMaterialization)?;
        let name = QualifiedName::new(vec![segment]).map_err(|_| fault())?;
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
}
