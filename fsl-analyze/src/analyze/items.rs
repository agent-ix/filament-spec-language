// SPDX-License-Identifier: AGPL-3.0-or-later
//! The item adapters of the engines `analyze` runs: each builds the
//! [`AnalyzeItem`] whose work calls the engine and hands its result to the
//! engine's layer-6 settlement map, or classifies its refusal by FR-281's
//! "Engine refusals" table.

use filament_checked::model::capability::{Capability, DeclarationFamily};
use filament_checked::model::hyper::HyperForm;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_checked::model::terminal::{TerminalKeys, TerminalMismatch};
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{ClauseOutcome, ModelSystem, DEFAULT_MAX_CLOCKS};
use fsl_eval::simulation::protocol::{CapacityRefusal, ProtocolRefusal, ProtocolTransition};
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::RequestIndex;
use fsl_package::CheckedPackage;
use fsl_replay::statistical::{
    settle_statistical, settle_statistical_refusal, StatisticalOutcome, SubjectLimits,
};
use fsl_replay::{
    check_zone_certificate, settle_hyper_form, CertificateCheckLimits, CertificateRequest,
    DeclineCode, ModelTraceRefusal, ModelTraceReplayResult, ProofRefusalCause,
    RefinementTraceSettlement, ReplayRefusal, SubjectRefusal, TemporalCounterexample,
    TerminalValue, UnavailabilityCause, ZoneCertificateRequest,
};
use fsl_replay::{
    ClauseRootRefusal, ItemRefusal, ModelCheckItem, ModelCheckLimits, ProtocolCertificateRequest,
    SubjectIdentity, SubjectPackage, ZoneCertificateRefusal,
};
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_route::request::{DerivedLimit, DerivedLimits, ItemKind, RequestItem, RequirementItem};
use fsl_route::Mode;
use fsl_semantics::family::UnsupportedItem;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

use filament_exact::{Cancel, ObjectReference, ValueType};
use fsl_replay::settle::zone_check::{
    settle_timed_refinement, settle_zone_check, ZoneItem, ZoneSettleRefusal,
};

use super::{AnalyzeItem, AnalyzeRefusal, EngineBounds, EngineReport, Refusal};
use crate::claim_family::{claim_family, kind_family};
use crate::model_check::refusal::{HyperRefusal, LivenessRefusal, ModelCheckRefusal};
use crate::model_check::{
    check_model_retaining_system_with_accounting, check_model_with_stutter_closure_with_accounting,
    check_protocol_finalizing_with_accounting, manifest as en1, ModelCheckRequest,
    ProtocolCheckRequest, ProtocolFinalizer,
};
use crate::statistical::{
    check_statistical_with_references, manifest as en4, StatisticalOutputRefusal,
    StatisticalRequest,
};
use crate::zone_check::{
    check_timed_model, check_timed_refinement_retaining_systems, manifest as en6,
    TimedLivenessHalf, TimedRefinementRefusal, TimedRefinementRequest, TimedSafetyOutcome,
    ZoneCheckItem, ZoneCheckLimits, ZoneCheckRefusal, ZoneCheckRequest,
};

/// The FR-396/FR-399 negotiation seam for a routed hyper item. HP-4 calls
/// [`settle_hyper_form`] before an engine adapter is built, then becomes the
/// existing unsupported-requested-capability disposition. The route writer
/// supplies the matching typed cause and an empty candidate set; admitted
/// forms and mismatched request items return `None` for their ordinary path.
pub fn hyper_form_item(
    package: &CheckedPackage,
    item: &RequirementItem,
    form: &HyperForm,
) -> Option<AnalyzeItem<'static>> {
    if item.kind() != Capability::TemporalSatisfaction {
        return None;
    }
    let UnsupportedItem::HyperForm { reason } = item.unsupported()? else {
        return None;
    };
    let Some(TerminalValue::Unsupported(UnavailabilityCause::UnsupportedHyperForm {
        reason: settled_reason,
    })) = settle_hyper_form(form)
    else {
        return None;
    };
    (*reason == settled_reason).then(|| {
        AnalyzeItem::unadapted(
            item.index(),
            item.kind(),
            claim_family(package, ItemKind::Formula, item.occurrence()),
        )
    })
}

/// The family of an authored clause item (`ModelCheckItem::Clause`,
/// `ZoneCheckItem::Clause`): the item runs a checked `temporal`/
/// `temporal_clause` node, whose row of FSpec FR-290's table is
/// `temporal-trace`, whatever the subject it runs over. A caller that holds
/// the claim's occurrence replaces it with [`AnalyzeItem::at_claim`].
pub(super) const CLAUSE_FAMILY: Option<DeclarationFamily> = Some(DeclarationFamily::TemporalTrace);

/// `runtime_invariant`/`established-invariant-broken`: the diagnostic of a
/// refusal whose own type names no code.
pub(super) const BROKEN: CatalogCode =
    CatalogCode::new("runtime_invariant", "established-invariant-broken");
pub(super) const NOT_YET: CatalogCode =
    CatalogCode::new("unsupported_construct", "not-yet-implemented");
const EXPRESSION_FORM: CatalogCode = CatalogCode::new("unsupported_construct", "expression-form");
pub(super) const INVALID_VALUE: CatalogCode =
    CatalogCode::new("invalid_runtime_input", "invalid-value");

/// An EN-1 item (FR-281 Inputs): the run, the certificate request that
/// re-admits its subject for the closure checker, and the replay of a
/// counterexample (FR-128), which in production is `replay_model_trace` over
/// the same source.
pub struct ModelItem<'a> {
    /// The EN-1 run.
    pub request: ModelCheckRequest<'a>,
    /// Whether this temporal liveness item is checked over the abstract
    /// subject's stutter closure (FR-380).
    pub stutter_closure: bool,
    /// The closure checker's request over the same subject and item.
    pub certificate: CertificateRequest<'a>,
    /// Replays the run's counterexample.
    pub replay: Box<CounterexampleReplayFn<'a>>,
    /// The caller's engine settings: the run stores its states within their
    /// `analysis.retained_bytes` (FR-255).
    pub engines: EngineBounds,
}

/// The replay of an EN-1 counterexample (FR-128).
pub(crate) type CounterexampleReplayFn<'a> = dyn FnOnce(
        &TemporalCounterexample,
        &Cancel,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>
    + 'a;

/// The `temporal-satisfaction` item that runs `item` on EN-1 and settles it
/// by `settle_model_check` (FR-127). It is `Supported(EN-1)` until the
/// caller's negotiation says otherwise ([`AnalyzeItem::disposed`]).
///
/// # Errors
///
/// [`DerivedItemMismatch::DerivedRun`] when `item` runs a derived item
/// (deadlock or race freedom): a derived item settles only through
/// [`derived_model_item`] or [`derived_protocol_item`], which join its
/// verdict to the request item it answers (FR-411, FSpec FR-368).
pub fn model_item<'a>(
    index: RequestIndex,
    item: ModelItem<'a>,
) -> Result<AnalyzeItem<'a>, DerivedItemMismatch> {
    match item.request.item {
        ModelCheckItem::Clause { .. } => Ok(run_model_item(index, CLAUSE_FAMILY, item)),
        // FR-625, FR-951: an invariant runs on EN-1 as its `state-model`
        // family's `operation-contract` item.
        ModelCheckItem::Invariant { .. } => Ok(run_model_item(
            index,
            Some(DeclarationFamily::StateModel),
            item,
        )),
        ModelCheckItem::DeadlockFreedom | ModelCheckItem::RaceFreedom => {
            Err(DerivedItemMismatch::DerivedRun { index })
        }
        ModelCheckItem::LoopInvariant { .. } | ModelCheckItem::LoopTermination { .. } => {
            Err(DerivedItemMismatch::DerivedRun { index })
        }
    }
}

/// [`model_item`] with no check of what `item` runs: the derived adapters'
/// path once they have joined the run to its request item.
pub(super) fn run_model_item(
    index: RequestIndex,
    family: Option<DeclarationFamily>,
    mut item: ModelItem<'_>,
) -> AnalyzeItem<'_> {
    // FR-315, FR-338: the certificate request records the encoding limits of
    // the run. Its subject and item stay the caller's, which the core
    // checker judges (FR-281-AC-4).
    item.certificate.smt_encoding = item.request.smt_encoding;
    let kind = match item.request.item {
        ModelCheckItem::Invariant { .. } => Capability::OperationContract,
        ModelCheckItem::Clause { .. }
        | ModelCheckItem::DeadlockFreedom
        | ModelCheckItem::RaceFreedom
        | ModelCheckItem::LoopInvariant { .. }
        | ModelCheckItem::LoopTermination { .. } => Capability::TemporalSatisfaction,
    };
    AnalyzeItem::new_with_output_admission(
        index,
        kind,
        family,
        Mode::Bounded,
        en1::BACKEND_ID,
        move |cancel, _engine, claim, _diagnostic, owner| {
            settle_model_item_inner(index, item, owner, cancel, Some(claim))
        },
    )
}

/// The written binding of `clause`'s `over` parameter to `instance`
/// (FSpec FR-364's `over_binding`), over `system`.
#[implements("FR-125-AC-9")]
fn bound_over(
    system: &ModelSystem<'_>,
    clause: &CheckedTemporalClause,
    instance: &ModelInstance,
) -> Option<ObjectReference> {
    let ValueType::Reference(object_type) = &clause.over().1 else {
        return None;
    };
    system.written_reference(object_type.clone(), instance).ok()
}

/// The EN-1 run of `item` and its layer-6 settlement (FR-127).
#[implements("FR-621-AC-37")]
pub(super) fn settle_model_item(
    index: RequestIndex,
    item: ModelItem<'_>,
    owner: &mut OutputAdmission,
    cancel: &Cancel,
) -> Result<EngineReport, AnalyzeRefusal> {
    settle_model_item_inner(index, item, owner, cancel, None)
}

#[implements("FR-940-AC-61")]
#[implements("FR-621-AC-37")]
#[implements("FR-259-AC-6", "FR-259-AC-7")]
#[implements("FR-621-AC-40")]
#[implements("FSpec-FR-331-AC-87")]
fn settle_model_item_inner(
    index: RequestIndex,
    item: ModelItem<'_>,
    owner: &mut OutputAdmission,
    cancel: &Cancel,
    claim_context: Option<Option<&OccurrenceKey>>,
) -> Result<EngineReport, AnalyzeRefusal> {
    let ModelItem {
        request,
        stutter_closure,
        certificate,
        replay,
        engines,
    } = item;
    let retained = engines.item_budget(request.subject.simulation.meter, cancel);
    let limits = request.limits;
    let constraint = request
        .reductions
        .constraint
        .as_deref()
        .and_then(|name| request.subject.simulation.input.constraint_node(name));
    let mut accounting = fsl_replay::outcome::accounting::ItemAccounting::new(
        index,
        fsl_replay::outcome::accounting::AccountingSettlement::Result,
    );
    let method = request.reductions.constraint.as_ref().map_or_else(
        || fsl_replay::EXPLICIT_STATE.to_owned(),
        |constraint| format!("{} (constraint: {constraint})", fsl_replay::EXPLICIT_STATE),
    );
    let clause = match &request.item {
        ModelCheckItem::Clause { clause, .. } => Some(*clause),
        _ => None,
    };
    let checked = if claim_context.is_some() {
        check_model_retaining_system_with_accounting(
            request,
            cancel,
            stutter_closure,
            &retained,
            &mut accounting,
        )
        .map(|run| (run.outcome, run.system))
    } else {
        check_model_with_stutter_closure_with_accounting(
            request,
            cancel,
            stutter_closure,
            &retained,
            &mut accounting,
        )
        .map(|outcome| (outcome, None))
    };
    let report = (|| -> Result<EngineReport, AnalyzeRefusal> {
        Ok(match checked {
            Ok((outcome, system)) => {
                let allocation = super::document::effect_decision::ReplayAllocation::default();
                let replay = |payload: &TemporalCounterexample,
                              output_owner: &mut OutputAdmission| {
                    allocation.capture(replay(payload, cancel, output_owner))
                };
                let record = if stutter_closure {
                    fsl_replay::settle_model_check_over_stutter_closure(
                        outcome,
                        &limits,
                        &certificate,
                        owner,
                        cancel,
                        replay,
                    )
                } else {
                    fsl_replay::settle_model_check(
                        outcome,
                        &limits,
                        &certificate,
                        owner,
                        cancel,
                        replay,
                    )
                };
                if let Some(report) = allocation.report() {
                    return Ok(report);
                }
                let mut record = match record {
                    Ok(record) => record,
                    Err(stop) => return Ok(EngineReport::Refused(model_settlement_refusal(stop)?)),
                };
                if let Some(error) = record.canonical_refusal.take() {
                    return Ok(EngineReport::Refused(Refusal::Identity(error)));
                }
                record.method = method;
                super::accounting::update(&mut accounting, |core| {
                    super::settlement::accounting::model_parameters(core, &record, owner)?;
                    if let Some(constraint) = &constraint {
                        core.set_constraint(fsl_package_base::wire_id::structural_id(constraint))?;
                    }
                    Ok(())
                });
                if let Some(report) = allocation.report() {
                    return Ok(report);
                }
                let Some(claim) = claim_context else {
                    return Ok(EngineReport::Model(Box::new(record)));
                };
                let over = system.as_ref().and_then(|system| {
                    record
                        .counterexample
                        .as_ref()
                        .and_then(|found| found.over_binding.as_ref())
                        .zip(clause)
                        .and_then(|(instance, clause)| bound_over(system, clause, instance))
                });
                let output = match (system.as_ref(), record.counterexample.as_ref()) {
                    (Some(system), Some(found)) if system.input().reference_budget().is_some() => {
                        let wire = match fsl_replay::temporal_wire(found, over.as_ref(), claim) {
                            Ok(wire) => wire,
                            Err(error) => {
                                return Ok(EngineReport::Refused(counterexample_wire_refusal(
                                    error,
                                )))
                            }
                        };
                        match super::reference_output::with_system(system, cancel, |scope| {
                            scope.retain_output(&wire, fsl_replay::ReferenceOutputKind::Temporal)
                        }) {
                            Ok(output) => output,
                            Err(cause) => {
                                return Ok(EngineReport::Refused(Refusal::ReferenceOutput(
                                    Box::new(cause),
                                )))
                            }
                        }
                    }
                    _ => None,
                };
                EngineReport::Clause(Box::new(record), over, None, output)
            }
            Err(refusal) => EngineReport::Refused(model_refusal(refusal)),
        })
    })()?;
    Ok(report.with_accounting(accounting))
}

/// An EN-1 item over a protocol subject (FR-215): the run, the certificate
/// request that re-admits its subject for the protocol closure checker, and the replay of a counterexample
/// (FR-217), which in production is `replay_protocol_trace_with_temporal_selections` over the same
/// source.
pub struct ProtocolItem<'a> {
    /// The EN-1 run over the protocol subject.
    pub request: ProtocolCheckRequest<'a>,
    /// The protocol closure checker's request over the same subject and
    /// item.
    pub certificate: ProtocolCertificateRequest<'a>,
    /// Replays the run's counterexample.
    pub replay: Box<ProtocolReplayFn<'a>>,
    /// The caller's engine settings, as [`ModelItem::engines`].
    pub engines: EngineBounds,
}

/// The replay of an EN-1 counterexample over a protocol subject (FR-217).
pub type ProtocolReplayFn<'a> = dyn FnOnce(
        &TemporalCounterexample<ProtocolTransition>,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>
    + 'a;

/// The `temporal-satisfaction` item that runs `item` on EN-1 over its
/// protocol subject and settles it by `settle_protocol_check` (FR-215,
/// FR-217). It is `Supported(EN-1)` until the caller's negotiation says
/// otherwise ([`AnalyzeItem::disposed`]).
///
/// # Errors
///
/// [`DerivedItemMismatch::DerivedRun`] when `item` runs a derived item, as
/// [`model_item`] refuses it.
pub fn protocol_item<'a>(
    index: RequestIndex,
    item: ProtocolItem<'a>,
) -> Result<AnalyzeItem<'a>, DerivedItemMismatch> {
    match item.request.item {
        ModelCheckItem::Clause { .. } => Ok(run_protocol_item(index, CLAUSE_FAMILY, item)),
        ModelCheckItem::DeadlockFreedom
        | ModelCheckItem::RaceFreedom
        | ModelCheckItem::Invariant { .. }
        | ModelCheckItem::LoopInvariant { .. }
        | ModelCheckItem::LoopTermination { .. } => Err(DerivedItemMismatch::DerivedRun { index }),
    }
}

/// [`protocol_item`] with no check of what `item` runs.
#[implements("FSpec-FR-520-AC-11")]
pub(super) fn run_protocol_item(
    index: RequestIndex,
    family: Option<DeclarationFamily>,
    item: ProtocolItem<'_>,
) -> AnalyzeItem<'_> {
    let diagnostics = super::diagnostics::uses_ra(&item.request.subject.memory);
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::TemporalSatisfaction,
        family,
        Mode::Bounded,
        en1::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, owner| {
            settle_protocol_item(
                index,
                item,
                None,
                &fsl_route::reductions::Reductions::default(),
                owner,
                cancel,
            )
        },
    )
    .with_diagnostic_grant_requirement(diagnostics)
}

/// Run `item` on EN-1 over its protocol subject and settle it (FR-215,
/// FR-217).
#[implements("FR-159-AC-2", "FR-159-AC-3")]
#[implements("FR-1048-AC-5")]
#[implements("FR-621-AC-37")]
#[implements("FR-259-AC-7")]
#[implements("FR-226-AC-9")]
pub(super) fn settle_protocol_item(
    index: RequestIndex,
    item: ProtocolItem<'_>,
    constraint: Option<&str>,
    reductions: &fsl_route::reductions::Reductions,
    owner: &mut OutputAdmission,
    cancel: &Cancel,
) -> Result<EngineReport, AnalyzeRefusal> {
    let spill = item.request.spill_memory_ceiling_bytes;
    let constraint_node = constraint.or(item.request.constraint).and_then(|name| {
        item.request
            .subject
            .model
            .simulation
            .input
            .constraint_node(name)
    });
    let mut accounting = fsl_replay::outcome::accounting::ItemAccounting::new(
        index,
        fsl_replay::outcome::accounting::AccountingSettlement::Result,
    );
    let (request, retained, finish) = protocol_settlement_parts(item, cancel, true);
    let mut finalizer = ProtocolSettlement {
        finish: Some(finish),
        owner,
    };
    let report = check_protocol_finalizing_with_accounting(
        request,
        constraint,
        reductions,
        cancel,
        &retained,
        &mut finalizer,
        Some(&mut accounting),
    )?;
    if let EngineReport::Protocol(record, _) = &report {
        super::accounting::update(&mut accounting, |core| {
            super::settlement::accounting::model_parameters(core, record, owner)?;
            if let Some(constraint) = &constraint_node {
                core.set_constraint(fsl_package_base::wire_id::structural_id(constraint))?;
            }
            if let Some(bytes) = spill {
                core.set_spill_memory_ceiling(bytes)?;
            }
            Ok(())
        });
    }
    Ok(report.with_accounting(accounting))
}

/// One original protocol main-record recipe, with the old collector enabled
/// only for its unchanged legacy wrapper. The native owner uses the existing
/// pre-diagnostic sibling before any independently owned H work.
#[allow(
    clippy::type_complexity,
    reason = "Return the original request, budget and one-shot main settlement without an extra owning envelope"
)]
#[implements("FR-159-AC-2", "FR-159-AC-3", "FR-226-AC-9", "FR-226-AC-13")]
#[implements("FSpec-FR-331-AC-87")]
fn protocol_settlement_parts<'a, 'scope>(
    item: ProtocolItem<'a>,
    cancel: &'scope Cancel,
    legacy_diagnostics: bool,
) -> (
    ProtocolCheckRequest<'a>,
    fsl_foundation::budget::Budget,
    impl FnOnce(
            Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
            Option<ObjectReference>,
            &mut OutputAdmission,
        ) -> Result<EngineReport, AnalyzeRefusal>
        + 'scope
        + use<'a, 'scope>,
)
where
    'a: 'scope,
{
    let ProtocolItem {
        request,
        certificate,
        replay,
        engines,
    } = item;
    let retained = engines.item_budget(request.subject.model.simulation.meter, cancel);
    let limits = request.limits;
    let protocol = request.subject.protocol.clone();
    let input = &request.subject.model.simulation.input;
    let on_each = input
        .protocol_definition(&protocol)
        .is_some_and(|definition| input.protocol_activates_on_each(&definition));
    let max_live_instances =
        fsl_eval::simulation::protocol::live_instance_bound(request.max_live_instances);
    let roles: Vec<_> = request
        .subject
        .roles
        .iter()
        .map(|binding| (binding.role.clone(), binding.model.clone()))
        .collect();
    let capacities: Vec<_> = request
        .subject
        .capacities
        .iter()
        .map(|binding| (binding.name.clone(), binding.value))
        .collect();
    let finish = move |result: Result<
        fsl_replay::ModelCheckOutcome<ProtocolTransition>,
        ModelCheckRefusal,
    >,
                       native_over: Option<ObjectReference>,
                       owner: &mut OutputAdmission| {
        Ok(match result {
            Ok(outcome) => {
                let allocation = super::document::effect_decision::ReplayAllocation::default();
                let record = if legacy_diagnostics {
                    fsl_replay::settle_protocol_check(
                        outcome,
                        &limits,
                        &certificate,
                        owner,
                        cancel,
                        |payload, output_owner| allocation.capture(replay(payload, output_owner)),
                    )
                } else {
                    fsl_replay::settle_protocol_verdict_before_diagnostics(
                        outcome,
                        &limits,
                        &certificate,
                        owner,
                        cancel,
                        |payload, output_owner| allocation.capture(replay(payload, output_owner)),
                    )
                };
                if let Some(report) = allocation.report() {
                    return Ok(report);
                }
                let mut record = match record {
                    Ok(record) => record,
                    Err(stop) => return Ok(EngineReport::Refused(model_settlement_refusal(stop)?)),
                };
                if let Some(error) = record.canonical_refusal.take() {
                    return Ok(EngineReport::Refused(Refusal::Identity(error)));
                }
                let subject = record.counterexample.as_ref().and(native_over).map(|over| {
                    Box::new(fsl_replay::outcome::ProtocolWire {
                        protocol,
                        over,
                        roles,
                        capacities,
                        max_live_instances: on_each.then_some(max_live_instances),
                    })
                });
                EngineReport::Protocol(Box::new(record), subject)
            }
            Err(refusal) => EngineReport::Refused(model_refusal(refusal)),
        })
    };
    (request, retained, finish)
}

/// Move settlement inside the native system's lifetime. The callback consumes
/// the semantic result once; the system remains owned until settlement ends.
struct ProtocolSettlement<'output, F> {
    finish: Option<F>,
    owner: &'output mut OutputAdmission,
}

impl<F> ProtocolFinalizer for ProtocolSettlement<'_, F>
where
    F: FnOnce(
        Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        Option<ObjectReference>,
        &mut OutputAdmission,
    ) -> Result<EngineReport, AnalyzeRefusal>,
{
    type Output = Result<EngineReport, AnalyzeRefusal>;

    #[implements("FR-226-AC-13")]
    fn unprepared(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
    ) -> Self::Output {
        // Before successful construction, the native result is a refusal,
        // memory finding or typed stop, each of which carries no trace subject.
        self.finish.take().expect("protocol settlement runs once")(result, None, self.owner)
    }

    #[implements("FR-226-AC-13")]
    fn model_prepared(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        model: ModelSystem<'_>,
    ) -> Self::Output {
        let output = self.unprepared(result);
        drop(model);
        output
    }

    #[implements("FR-226-AC-13")]
    fn prepared<M: fsl_eval::simulation::protocol::MemoryModel>(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        system: fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    ) -> Self::Output {
        let over = system.selected_over_reference();
        let output =
            self.finish.take().expect("protocol settlement runs once")(result, over, self.owner);
        drop(system);
        output
    }
}

/// Run the original protocol checker/settler while retaining its independent
/// native diagnostic in the SAME generic terminal holder. The projected batch
/// API stays unchanged; this consuming boundary exposes no raw Serialize/Clone.
#[cfg(any(test, feature = "test-support"))]
#[must_use = "retain the actual native diagnostic, original main record and consuming output token"]
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub fn settle_protocol_item_retaining_native(
    item: ProtocolItem<'_>,
    constraint: Option<&str>,
    reductions: &fsl_route::reductions::Reductions,
    owner: &mut OutputAdmission,
    cancel: &Cancel,
    context: (
        RequestIndex,
        Capability,
        &super::Engine,
        Option<OccurrenceKey>,
    ),
    diagnostics: &fsl_eval::simulation::protocol::LoadBufferingDiagnostics<'_>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
) -> Result<super::diagnostics::NativeProtocolRecord, AnalyzeRefusal> {
    let applicable = super::diagnostics::uses_ra(&item.request.subject.memory);
    let session = fsl_eval::simulation::model::native_protocol_session_policy();
    let (request, retained, finish) = protocol_settlement_parts(item, cancel, false);
    let (index, kind, engine, claim) = context;
    let mut finalizer = NativeProtocolSettlement {
        finish: Some(finish),
        owner,
        backend: Some(engine.id().clone()),
        index,
        kind,
        engine,
        claim,
        cancel,
        diagnostics,
        identity,
        session,
        applicable,
    };
    crate::model_check::check_protocol_finalizing(
        request,
        constraint,
        reductions,
        cancel,
        &retained,
        &mut finalizer,
    )
}

#[cfg(any(test, feature = "test-support"))]
struct NativeProtocolSettlement<'run, 'owner, 'output, F> {
    finish: Option<F>,
    owner: &'output mut OutputAdmission,
    backend: Option<fsl_foundation::BackendId>,
    index: RequestIndex,
    kind: Capability,
    engine: &'run super::Engine,
    claim: Option<OccurrenceKey>,
    cancel: &'run Cancel,
    diagnostics: &'run fsl_eval::simulation::protocol::LoadBufferingDiagnostics<'owner>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    session: filament_eval::SessionLimits,
    applicable: bool,
}

#[cfg(any(test, feature = "test-support"))]
impl<F> NativeProtocolSettlement<'_, '_, '_, F>
where
    F: FnOnce(
        Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        Option<ObjectReference>,
        &mut OutputAdmission,
    ) -> Result<EngineReport, AnalyzeRefusal>,
{
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn main_record(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        over: Option<ObjectReference>,
    ) -> Result<super::AnalyzeRecord, AnalyzeRefusal> {
        let report = self
            .finish
            .take()
            .expect("native protocol main settlement runs once")(
            result, over, self.owner
        )?;
        super::settle_finished_report(
            self.index,
            self.kind,
            self.engine,
            report,
            self.cancel,
            self.claim.take(),
            self.applicable,
            self.backend
                .take()
                .expect("native main backend moves once before H"),
            self.owner,
        )
    }
}

#[cfg(any(test, feature = "test-support"))]
impl<F> ProtocolFinalizer for NativeProtocolSettlement<'_, '_, '_, F>
where
    F: FnOnce(
        Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        Option<ObjectReference>,
        &mut OutputAdmission,
    ) -> Result<EngineReport, AnalyzeRefusal>,
{
    type Output = Result<super::diagnostics::NativeProtocolRecord, AnalyzeRefusal>;

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn retains_diagnostic_preparation(&self) -> bool {
        true
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn unprepared(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
    ) -> Self::Output {
        let record = self.main_record(result, None)?;
        Ok(super::diagnostics::consume_unprepared_protocol(
            record,
            self.session,
            self.identity,
            self.diagnostics,
            self.applicable,
            self.owner,
        ))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn model_prepared(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        model: ModelSystem<'_>,
    ) -> Self::Output {
        let record = self.main_record(result, None)?;
        Ok(super::diagnostics::consume_model_prepared_protocol(
            record,
            model,
            self.identity,
            self.diagnostics,
            self.applicable,
            self.owner,
        ))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn construction_prepared(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        preparation: fsl_eval::simulation::protocol::ProtocolPreparation<'_>,
        max_live_instances: u64,
    ) -> Self::Output {
        let record = self.main_record(result, None)?;
        Ok(super::diagnostics::consume_protocol_preparation(
            record,
            preparation,
            max_live_instances,
            self.identity,
            self.diagnostics,
            self.applicable,
            self.owner,
        ))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn prepared<M: fsl_eval::simulation::protocol::MemoryModel>(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        system: fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    ) -> Self::Output {
        let over = system.selected_over_reference();
        let record = self.main_record(result, over)?;
        Ok(super::diagnostics::consume_protocol_system(
            record,
            system,
            self.identity,
            self.diagnostics,
            self.applicable,
            self.owner,
        ))
    }
}

/// The `probabilistic-satisfaction` item that runs `request` on EN-4 and
/// settles it by `check_statistical` and FR-192's map, the two calls the
/// FR-280 provider entry makes.
#[implements("FR-621-AC-40")]
pub fn statistical_item<'a>(
    index: RequestIndex,
    request: StatisticalRequest<'a>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new(
        index,
        Capability::ProbabilisticSatisfaction,
        Some(DeclarationFamily::Probabilistic),
        Mode::Unbounded,
        en4::BACKEND_ID,
        move |cancel| {
            let simulation = &request.subject.simulation;
            let expansion = simulation.expansion;
            let meter = simulation.meter;
            let sampling_limits = request.limits;
            let sampling_method = request.method;
            match check_statistical_with_references(request, cancel) {
                Ok((outcome, transition)) => {
                    let provenance = match &outcome {
                        StatisticalOutcome::Completed(verdict) => verdict.provenance.clone(),
                        StatisticalOutcome::Stopped { provenance, .. }
                        | StatisticalOutcome::Unsupported { provenance, .. } => provenance.clone(),
                    };
                    let settled = settle_statistical(
                        outcome,
                        SubjectLimits {
                            expansion,
                            meter: &meter,
                        },
                    );
                    let settlement = if settled.is_ok() {
                        fsl_replay::outcome::accounting::AccountingSettlement::Result
                    } else {
                        fsl_replay::outcome::accounting::AccountingSettlement::Disposition
                    };
                    let accounting = (|| {
                        use fsl_replay::outcome::accounting::ItemAccounting;
                        use fsl_replay::statistical::StatisticalMethod;
                        let mut accounting = ItemAccounting::new(index, settlement)?;
                        if settlement
                            == fsl_replay::outcome::accounting::AccountingSettlement::Result
                        {
                            accounting.set_sampling(provenance.seed, None)?;
                            accounting.set_limit("max_samples", sampling_limits.max_samples)?;
                            accounting.set_limit("max_draws", sampling_limits.max_draws)?;
                            if matches!(sampling_method, StatisticalMethod::Regenerative { .. }) {
                                accounting.set_limit(
                                    "max_cycle_steps",
                                    sampling_limits.max_cycle_steps,
                                )?;
                            }
                            if let Some(steps) = provenance.max_sample_steps {
                                accounting.set_limit("max_sample_steps", steps)?;
                            }
                        }
                        if let Ok(record) = &settled {
                            if let Some(fsl_replay::IncompleteCause::LimitReached {
                                limit,
                                value,
                                ..
                            }) = record.value.incomplete_cause()
                            {
                                super::accounting::reached(
                                    &mut accounting,
                                    Some(fsl_replay::ReachedLimit {
                                        limit: *limit,
                                        value: *value,
                                    }),
                                )?;
                            }
                        }
                        Ok(accounting)
                    })();
                    match settled {
                        Ok(record) => EngineReport::Statistical(Box::new(record), transition)
                            .with_accounting(accounting),
                        Err(original) => {
                            EngineReport::Refused(unsettled_statistical_refusal(original))
                                .with_accounting(accounting)
                        }
                    }
                }
                Err(StatisticalOutputRefusal::Statistical(
                    fsl_replay::statistical::StatisticalRefusal::OnEach(read),
                )) => super::exact::statistical_on_each(
                    *read,
                    SubjectLimits {
                        expansion,
                        meter: &meter,
                    },
                ),
                Err(StatisticalOutputRefusal::Statistical(refusal)) => statistical_refusal(refusal),
                Err(StatisticalOutputRefusal::Reference(refusal)) => {
                    EngineReport::Refused(Refusal::ReferenceOutput(Box::new(refusal)))
                }
                Err(StatisticalOutputRefusal::Wire(error)) => {
                    EngineReport::Refused(counterexample_wire_refusal(error))
                }
            }
        },
    )
}

/// Preserve the native counterexample writer's exact refused member or model set.
#[implements("FR-621-AC-40")]
fn counterexample_wire_refusal(error: fsl_replay::CounterexampleWireError) -> Refusal {
    let detail = match error {
        fsl_replay::CounterexampleWireError::Unspelled(member) => {
            serde_json::Map::from_iter([("member".to_owned(), member.into())])
        }
        fsl_replay::CounterexampleWireError::CrossModelState { models } => {
            serde_json::Map::from_iter([("models".to_owned(), models.into())])
        }
    };
    Refusal::failed_with_detail(BROKEN, detail)
}

/// An EN-6 item over a timed subject (FR-243): the zone search, the
/// checker's request that re-admits the subject for FR-245's certificate
/// check, and the replay of a
/// counterexample (FR-237), which in production is
/// `replay_timed_counterexample` over the same source.
pub struct TimedItem<'a, S> {
    /// The EN-6 run.
    pub request: ZoneCheckRequest<'a, 'a, 'a, S>,
    /// The checker's request over the same subject and item.
    pub certificate: ZoneCertificateRequest<'a>,
    /// The checker's budgets.
    pub certificate_limits: CertificateCheckLimits,
    /// Replays the run's counterexample.
    pub replay: Box<CounterexampleReplayFn<'a>>,
}

/// The `temporal-satisfaction` item that runs `item` on EN-6 and settles it
/// by `settle_zone_check` (FR-235), its certificate checked by FR-245's
/// `check_zone_certificate`. It is `Supported(EN-6)` until the caller's
/// negotiation says otherwise ([`AnalyzeItem::disposed`]).
///
/// # Errors
///
/// [`DerivedItemMismatch::DerivedRun`] when `item` runs a derived item
/// (deadlock or time-lock freedom): it settles only through
/// [`derived_zone_item`] (FR-411, FSpec FR-368).
pub fn zone_item<'a, S: Clone + Eq + 'a>(
    index: RequestIndex,
    item: TimedItem<'a, S>,
) -> Result<AnalyzeItem<'a>, DerivedItemMismatch> {
    match item.request.item {
        ZoneCheckItem::Clause { .. } => Ok(run_zone_item(index, CLAUSE_FAMILY, item)),
        ZoneCheckItem::DeadlockFreedom | ZoneCheckItem::TimeLockFreedom => {
            Err(DerivedItemMismatch::DerivedRun { index })
        }
    }
}

/// [`zone_item`] with no check of what `item` runs.
fn run_zone_item<'a, S: Clone + Eq + 'a>(
    index: RequestIndex,
    family: Option<DeclarationFamily>,
    item: TimedItem<'a, S>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::TemporalSatisfaction,
        family,
        Mode::Bounded,
        en6::BACKEND_ID,
        move |cancel, _engine, claim, _diagnostic, owner| {
            settle_zone_item_with_claim(index, item, owner, cancel, claim)
        },
    )
}

/// Attach the producer's byte provision before the independent zone
/// certificate checker runs. Package-route subjects already own admitted
/// bytes and need no source emission.
#[implements("FR-1051-AC-4")]
pub(super) fn zone_certificate_with_provision<'a>(
    mut request: ZoneCertificateRequest<'a>,
    cancel: &Cancel,
) -> Result<ZoneCertificateRequest<'a>, fsl_package::ImportViewRefusal> {
    if let SubjectPackage::Source { package, .. } = request.subject.package {
        request.package_provision = crate::provider::package_provision_for_analysis(
            package,
            &[],
            cancel,
            request.subject.limits.emit,
        )
        .map(Some);
    }
    Ok(request)
}

/// The EN-6 run of `item` and its settlement (FR-235): the zone search,
/// FR-245's certificate check and the replay of a counterexample.
#[implements("FR-940-AC-61")]
#[implements("FR-621-AC-37")]
#[implements("FR-621-AC-40")]
#[implements("FR-632-AC-1")]
#[implements("FSpec-FR-331-AC-87")]
pub(super) fn settle_zone_item_with_claim<S: Clone + Eq>(
    index: RequestIndex,
    item: TimedItem<'_, S>,
    owner: &mut OutputAdmission,
    cancel: &Cancel,
    claim: Option<&OccurrenceKey>,
) -> Result<EngineReport, AnalyzeRefusal> {
    let TimedItem {
        request,
        certificate,
        certificate_limits,
        replay,
    } = item;
    let obligation = request.obligation.clone();
    let mut accounting = fsl_replay::outcome::accounting::ItemAccounting::new(
        index,
        fsl_replay::outcome::accounting::AccountingSettlement::Result,
    );
    super::accounting::update(&mut accounting, |record| {
        crate::analyze::settlement::accounting::zone_limits(record, request.limits)
    });
    let checked = std::cell::Cell::new(false);
    let subject = request.subject;
    let clause = match &request.item {
        ZoneCheckItem::Clause { clause, .. } => Some(*clause),
        _ => None,
    };
    let report = (|| -> Result<EngineReport, AnalyzeRefusal> {
        Ok(match check_timed_model(request, cancel) {
            Ok(outcome) => {
                let allocation = super::document::effect_decision::ReplayAllocation::default();
                let record = match settle_zone_check(
                    ZoneItem::Outcome(&outcome),
                    owner,
                    cancel,
                    |proof| {
                        checked.set(true);
                        let certificate = match zone_certificate_with_provision(certificate, cancel)
                        {
                            Ok(certificate) => certificate,
                            Err(refusal) => {
                                return Err(ZoneCertificateRefusal::Provision(Box::new(refusal)))
                            }
                        };
                        check_zone_certificate(
                            certificate,
                            &obligation,
                            proof,
                            certificate_limits,
                            cancel,
                        )
                    },
                    |payload, output_owner| {
                        allocation.capture(replay(payload, cancel, output_owner))
                    },
                ) {
                    Ok(record) => record,
                    Err(refusal) => return Ok(EngineReport::Refused(zone_settle_refusal(refusal)?)),
                };
                if let Some(report) = allocation.report() {
                    return Ok(report);
                }
                let over = record
                    .counterexample
                    .as_ref()
                    .and_then(|found| found.over_binding.as_ref())
                    .zip(clause)
                    .and_then(|(instance, clause)| bound_over(subject.system(), clause, instance));
                let output = match record.counterexample.as_ref() {
                    Some(found) if subject.system().input().reference_budget().is_some() => {
                        // An initial terminal state has no preceding model
                        // step from which the counterexample writer can
                        // recover the stutter's post-state. Supply the exact
                        // initial model key retained by this subject so the
                        // terminal loop is serialized as a complete witness.
                        let initial_terminal = found.prefix.is_empty()
                            && found
                                .lasso
                                .as_ref()
                                .is_some_and(|lasso| lasso.terminal_stutter);
                        let initial_key = if initial_terminal {
                            let states = match subject.system().initial_states() {
                                Ok(states) => states,
                                Err(_) => {
                                    return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)))
                                }
                            };
                            let Some(initial) = states.get(found.initial_state) else {
                                return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                            };
                            let (_, key) = match subject.system().state_key_of(initial.state()) {
                                Ok(key) => key,
                                Err(_) => {
                                    return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)))
                                }
                            };
                            Some(key)
                        } else {
                            None
                        };
                        let serialized = match initial_key.as_ref() {
                            Some(initial) => fsl_replay::temporal_wire_from_initial(
                                found,
                                over.as_ref(),
                                claim,
                                initial,
                            ),
                            None => fsl_replay::temporal_wire(found, over.as_ref(), claim),
                        };
                        let wire = match serialized {
                            Ok(wire) => wire,
                            Err(error) => {
                                return Ok(EngineReport::Refused(counterexample_wire_refusal(
                                    error,
                                )))
                            }
                        };
                        match super::reference_output::with_system(
                            subject.system(),
                            cancel,
                            |scope| {
                                scope
                                    .retain_output(&wire, fsl_replay::ReferenceOutputKind::Temporal)
                            },
                        ) {
                            Ok(output) => output,
                            Err(cause) => {
                                return Ok(EngineReport::Refused(Refusal::ReferenceOutput(
                                    Box::new(cause),
                                )))
                            }
                        }
                    }
                    _ => None,
                };
                EngineReport::Zone(Box::new(record), over, output)
            }
            Err(refusal) => EngineReport::Refused(zone_refusal(refusal)?),
        })
    })()?;
    if checked.get() {
        super::accounting::update(&mut accounting, |record| {
            super::accounting::zone_checker(record, certificate_limits)
        });
    }
    Ok(report.with_accounting(accounting))
}

/// Why a derived item adapter built no item: the engine run is not the
/// derived request item's (FSpec FR-368).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum DerivedItemMismatch {
    /// The request item is not a derived item of a kind the engine decides.
    #[error("request item {index:?} is no derived item this engine decides")]
    NotDerived {
        /// The request item's index.
        index: RequestIndex,
    },
    /// The engine run or its certificate check decides another item than
    /// the request item's kind, or is over another subject, a protocol
    /// subject's resolved models included (FSpec FR-425), than the request
    /// item's obligation.
    #[error("the run decides another item than request item {index:?}'s {kind:?}")]
    OtherItem {
        /// The request item's index.
        index: RequestIndex,
        /// The request item's kind.
        kind: ItemKind,
    },
    /// The timed subject, or its certificate check, bounds the live clocks
    /// by another value than the request item's `max_clocks`: the caller's
    /// setting, or EN-6's published default when it has none (FSpec FR-368
    /// "Negotiation", FR-415).
    #[error("request item {index:?} bounds the live clocks by {expected}, the run by {run}")]
    ClockBound {
        /// The request item's index.
        index: RequestIndex,
        /// The request item's `max_clocks`.
        expected: u64,
        /// The bound the run or its check holds.
        run: u64,
    },
    /// A derived item's run handed to [`model_item`], [`protocol_item`] or
    /// [`zone_item`], which settle it with no join to its request item: a
    /// derived item settles only through its derived adapter (FR-411).
    #[error(
        "request item {index:?}'s run is a derived item's; it settles only through its derived adapter"
    )]
    DerivedRun {
        /// The request item's index.
        index: RequestIndex,
    },
    /// A run or certificate check is over a package that holds no
    /// `model_root` anchor equal to the derived request item's claim, the
    /// node of its obligation identity (FSpec FR-368, ADR-013 O-09): the
    /// run answers another subject's item.
    #[error(
        "stale_dependency/content-mismatch: no model_root of the run's package anchors request item {index:?} at {occurrence}"
    )]
    OtherAnchor {
        /// The request item's index.
        index: RequestIndex,
        /// The request item's anchor occurrence.
        occurrence: OccurrenceKey,
    },
    /// A model subject's deadlock-freedom run or its certificate check is
    /// over a package whose terminal declaration differs from the one the
    /// request item was written under (FR-411 "Deadlock-freedom verdict
    /// join"); no verdict is settled.
    #[error("stale_dependency/content-mismatch: request item {index:?}'s {mismatch}")]
    TerminalDeclaration {
        /// The request item's index.
        index: RequestIndex,
        /// The first model alias whose declaration differs, and the two
        /// terminal node keys.
        mismatch: TerminalMismatch,
    },
}

/// What the FR-411 "Deadlock-freedom verdict join" reads of the package a
/// derived item's run or certificate check is over.
#[derive(Clone)]
enum JoinPackage<'p> {
    /// The source route: the package's `CheckedGraph` (FR-531).
    Source(&'p CheckedPackage),
    /// The package route (FR-940): the model selections the admitted package
    /// records, and the terminal node keys its declarations carry, by the
    /// selection identity of their model.
    Package(
        &'p [filament_checked::model::domain_package::DomainPackageRef],
        TerminalKeys,
    ),
}

impl JoinPackage<'_> {
    /// Whether the package holds a `model_root` node whose `generated`
    /// occurrence 0 is `claim`.
    fn anchors(&self, claim: &OccurrenceKey) -> bool {
        match self {
            Self::Source(package) => package
                .checker_record()
                .model_roots()
                .any(|(_, root)| OccurrenceKey::generated(root) == *claim),
            Self::Package(selections, _) => selections
                .iter()
                .filter_map(|selection| fsl_semantics::check::model_root_key(selection).ok())
                .any(|root| OccurrenceKey::generated(root) == *claim),
        }
    }

    /// Each selected model's terminal node key.
    fn terminal_keys(&self) -> TerminalKeys {
        match self {
            Self::Source(package) => package.checked().terminal_keys(),
            Self::Package(_, keys) => keys.clone(),
        }
    }
}

/// The source package a derived item's run or check is over: a
/// package-route subject carries none to read `derived`'s anchor from.
fn source<'p>(
    package: Option<&'p CheckedPackage>,
    derived: &RequestItem,
) -> Result<&'p CheckedPackage, DerivedItemMismatch> {
    package.ok_or_else(|| DerivedItemMismatch::OtherAnchor {
        index: derived.index(),
        occurrence: derived.occurrence().clone(),
    })
}

/// The package a model subject's run or check reading `input` is over: the
/// source package on the source route, the admitted package's model
/// selections on the package route (FR-940).
fn joined<'p>(
    input: &fsl_eval::simulation::model::ModelCheckInput<'p>,
    derived: &RequestItem,
) -> Result<JoinPackage<'p>, DerivedItemMismatch> {
    match (input.source_package(), input.admitted_package()) {
        (Some(package), _) => Ok(JoinPackage::Source(package)),
        (None, Some(_)) => Ok(JoinPackage::Package(
            input.model_selections,
            input.terminal_keys(),
        )),
        (None, None) => Err(DerivedItemMismatch::OtherAnchor {
            index: derived.index(),
            occurrence: derived.occurrence().clone(),
        }),
    }
}

/// FSpec FR-368 "Claim and anchor": every package a run or a certificate
/// check of `derived` is over holds the `model_root` node `derived` is
/// anchored at, with its `generated` occurrence 0 (FR-411
/// "Deadlock-freedom verdict join": the node of the obligation identity).
fn join_anchor<'p>(
    derived: &RequestItem,
    packages: impl IntoIterator<Item = JoinPackage<'p>>,
) -> Result<(), DerivedItemMismatch> {
    let claim = derived.occurrence();
    for package in packages {
        if !package.anchors(claim) {
            return Err(DerivedItemMismatch::OtherAnchor {
                index: derived.index(),
                occurrence: claim.clone(),
            });
        }
    }
    Ok(())
}

/// FR-411 "Deadlock-freedom verdict join": the terminal node keys `derived`
/// was written under, compared with those of each package a run or a
/// certificate check of it is over.
fn join_terminals<'p>(
    derived: &RequestItem,
    packages: impl IntoIterator<Item = JoinPackage<'p>>,
) -> Result<TerminalKeys, DerivedItemMismatch> {
    let index = derived.index();
    let expected = derived
        .derived_terminals()
        .ok_or(DerivedItemMismatch::NotDerived { index })?;
    for package in packages {
        if let Some(mismatch) = expected.mismatch(&package.terminal_keys()) {
            return Err(DerivedItemMismatch::TerminalDeclaration { index, mismatch });
        }
    }
    Ok(expected.clone())
}

/// `replay`, refusing `stale_dependency`/`content-mismatch` when the
/// recompiled package it replayed over declares other terminal states than
/// `expected` (FR-411 "Deadlock-freedom verdict join"), so a refutation
/// found under one declaration never settles the item under another.
#[implements("FR-411-AC-8")]
pub(super) fn joined_replay<'a>(
    replay: Box<CounterexampleReplayFn<'a>>,
    expected: TerminalKeys,
) -> Box<CounterexampleReplayFn<'a>> {
    Box::new(move |payload, cancel, output_owner| {
        let replayed = replay(payload, cancel, output_owner)?;
        match expected.mismatch(&replayed.terminals) {
            None => Ok(replayed),
            Some(mismatch) => Err(ReplayRefusal::ModelTrace(Box::new(
                ModelTraceRefusal::TerminalDeclaration(mismatch),
            ))),
        }
    })
}

/// The run's limits under a derived item's caller settings (FSpec FR-368
/// "Negotiation of a derived or refinement item"): each limit the caller set
/// replaces `default`'s, the routed provider's published value, and every
/// other limit keeps it.
fn derived_limit(limits: &DerivedLimits, limit: DerivedLimit, default: u64) -> u64 {
    limits.get(limit).unwrap_or(default)
}

/// EN-1's explored-graph limits under a derived item's caller settings:
/// `max_states` and `max_transitions`, each over EN-1's default when unset.
fn derived_graph_limits(limits: &DerivedLimits) -> fsl_eval::simulation::ExplorationLimits {
    let defaults = ModelCheckLimits::default().limits;
    let widen = |value: usize| u64::try_from(value).unwrap_or(u64::MAX);
    let narrow = |value: u64| usize::try_from(value).unwrap_or(usize::MAX);
    let limit = |limit, default| narrow(derived_limit(limits, limit, widen(default)));
    fsl_eval::simulation::ExplorationLimits {
        max_states: limit(DerivedLimit::MaxStates, defaults.max_states),
        max_transitions: limit(DerivedLimit::MaxTransitions, defaults.max_transitions),
    }
}

/// The EN-1 item that runs the derived `deadlock-freedom` request item
/// `derived` (FR-124): [`model_item`] at the request item's index, with the
/// request item's caller-set `max_states` and `max_transitions` over EN-1's
/// defaults, and no `max_depth`, since a derived item is an exhaustive
/// search (FSpec FR-368-AC-20).
///
/// `obligation` is `derived`'s obligation identity, as the written request
/// gives it: the run and its certificate check must be over its subject.
///
/// # Errors
///
/// [`DerivedItemMismatch`] when `derived` is no `deadlock-freedom` item, or
/// `item` runs another item or is over another subject than `obligation`'s,
/// or its run or certificate check is over a package with another terminal
/// declaration than `derived` was written under (FR-411). A replay over
/// such a package refuses `stale_dependency`/`content-mismatch`, so the
/// item settles `inconclusive`, never `refuted`.
/// A run or check over a package that does not hold `derived`'s anchor
/// refuses [`DerivedItemMismatch::OtherAnchor`].
#[implements("FSpec-FR-368-AC-17", "FR-1051-AC-4")]
pub fn derived_model_item<'a>(
    derived: &RequestItem,
    obligation: &ItemObligation<SubjectIdentity>,
    mut item: ModelItem<'a>,
) -> Result<AnalyzeItem<'a>, DerivedItemMismatch> {
    let index = derived.index();
    let (Some(ItemKind::DeadlockFreedom), Some(limits)) =
        (derived.item_kind(), derived.derived_limits())
    else {
        return Err(DerivedItemMismatch::NotDerived { index });
    };
    // A subject other than the one the request was written over.
    let over = |subject: &fsl_eval::model_subject::ModelSubject<'_>| {
        SubjectIdentity::of(subject) == obligation.subject
    };
    let checked = crate::model_check::smt::certificate_model_subject(&item.certificate.subject);
    if !matches!(item.request.item, ModelCheckItem::DeadlockFreedom)
        || !matches!(
            item.certificate.item,
            fsl_replay::CheckItem::DeadlockFreedom
        )
        || obligation.kind != ObligationKind::DeadlockFreedom
        || !over(&item.request.subject)
        || !over(&checked)
    {
        return Err(DerivedItemMismatch::OtherItem {
            index,
            kind: ItemKind::DeadlockFreedom,
        });
    }
    let packages = [
        joined(&item.request.subject.simulation.input, derived)?,
        joined(&checked.simulation.input, derived)?,
    ];
    join_anchor(derived, packages.clone())?;
    let expected = join_terminals(derived, packages)?;
    item.replay = joined_replay(item.replay, expected);
    item.request.limits.limits = derived_graph_limits(limits);
    item.request.max_depth = None;
    let family = kind_family(ItemKind::DeadlockFreedom);
    Ok(run_model_item(index, family, item))
}

/// The EN-1 item that runs the derived `deadlock-freedom` (FSpec FR-429) or
/// `race-freedom` (FSpec FR-438) request item `derived` over a protocol
/// subject: [`protocol_item`] at the request item's index, with no
/// `max_depth`, since a derived item is an exhaustive search, and the
/// request item's caller-set limits over EN-1's defaults (FSpec FR-368
/// "Negotiation of a derived or refinement item"): `max_states` and
/// `max_transitions`, and `max_store_buffer`, `max_messages` and
/// `max_live_instances` for both the run and its certificate check, an
/// unset one keeping EN-1's default.
///
/// `obligation` is `derived`'s obligation identity, as the written request
/// gives it: its resolved models are part of the protocol subject (FSpec
/// FR-425), so the run and its certificate check must be over exactly
/// those models.
///
/// # Errors
///
/// [`DerivedItemMismatch`] when `derived` is no `deadlock-freedom` or
/// `race-freedom` item, or `item`'s run or its certificate check decides
/// another item or is over other resolved models than `obligation`'s.
#[implements("FSpec-FR-368-AC-17", "FR-1051-AC-4")]
pub fn derived_protocol_item<'a, S>(
    derived: &RequestItem,
    obligation: &ItemObligation<S>,
    mut item: ProtocolItem<'a>,
) -> Result<AnalyzeItem<'a>, DerivedItemMismatch> {
    let index = derived.index();
    let (Some(kind), Some(limits)) = (derived.item_kind(), derived.derived_limits()) else {
        return Err(DerivedItemMismatch::NotDerived { index });
    };
    let decides: fn(&ModelCheckItem<'_>) -> bool = match kind {
        ItemKind::DeadlockFreedom => |run| matches!(run, ModelCheckItem::DeadlockFreedom),
        ItemKind::RaceFreedom => |run| matches!(run, ModelCheckItem::RaceFreedom),
        ItemKind::LoopInvariant => |run| matches!(run, ModelCheckItem::LoopInvariant { .. }),
        ItemKind::LoopTermination => |run| matches!(run, ModelCheckItem::LoopTermination { .. }),
        ItemKind::Formula | ItemKind::TimeLockFreedom | ItemKind::Refinement => {
            return Err(DerivedItemMismatch::NotDerived { index });
        }
    };
    let models = match (&obligation.kind, kind) {
        (ObligationKind::ProtocolDeadlockFreedom { models, .. }, ItemKind::DeadlockFreedom)
        | (ObligationKind::RaceFreedom { models, .. }, ItemKind::RaceFreedom) => models,
        (ObligationKind::ProtocolLoopInvariant { models, repeat, .. }, ItemKind::LoopInvariant) => {
            if !matches!(item.request.item, ModelCheckItem::LoopInvariant { repeat: found } if found == *repeat)
                || !matches!(item.certificate.item, fsl_replay::OwnedCheckItem::LoopInvariant { repeat: found } if found == *repeat)
            {
                return Err(DerivedItemMismatch::OtherItem { index, kind });
            }
            models
        }
        (
            ObligationKind::ProtocolLoopTermination { models, repeat, .. },
            ItemKind::LoopTermination,
        ) => {
            if !matches!(item.request.item, ModelCheckItem::LoopTermination { repeat: found } if found == *repeat)
                || !matches!(item.certificate.item, fsl_replay::OwnedCheckItem::LoopTermination { repeat: found } if found == *repeat)
            {
                return Err(DerivedItemMismatch::OtherItem { index, kind });
            }
            models
        }
        _ => return Err(DerivedItemMismatch::OtherItem { index, kind }),
    };
    let over = |memory: &fsl_eval::simulation::protocol::ResolvedMemory| {
        memory.parallels().len() == models.len()
            && memory
                .parallels()
                .iter()
                .zip(models)
                .all(|(resolved, (parallel, model))| {
                    resolved.parallel == *parallel && resolved.model == *model
                })
    };
    let certificate_decides = matches!(
        (&item.certificate.item, kind),
        (
            fsl_replay::CheckItemData::DeadlockFreedom,
            ItemKind::DeadlockFreedom
        ) | (
            fsl_replay::CheckItemData::RaceFreedom,
            ItemKind::RaceFreedom
        ) | (
            fsl_replay::CheckItemData::LoopInvariant { .. },
            ItemKind::LoopInvariant
        ) | (
            fsl_replay::CheckItemData::LoopTermination { .. },
            ItemKind::LoopTermination
        )
    );
    if !decides(&item.request.item)
        || !certificate_decides
        || !over(&item.request.subject.memory)
        || !over(&item.certificate.subject.memory)
    {
        return Err(DerivedItemMismatch::OtherItem { index, kind });
    }
    item.request.limits.limits = derived_graph_limits(limits);
    item.request.max_depth = None;
    let max_store_buffer = limits.get(DerivedLimit::MaxStoreBuffer);
    let max_messages = limits.get(DerivedLimit::MaxMessages);
    let max_live_instances = limits.get(DerivedLimit::MaxLiveInstances);
    item.request.max_store_buffer = max_store_buffer;
    item.request.max_messages = max_messages;
    item.request.max_live_instances = max_live_instances;
    item.certificate.max_store_buffer = max_store_buffer;
    item.certificate.max_messages = max_messages;
    item.certificate.max_live_instances = max_live_instances;
    let family = claim_family(
        source(
            item.request.subject.model.simulation.source_package(),
            derived,
        )?,
        kind,
        derived.occurrence(),
    );
    Ok(run_protocol_item(index, family, item))
}

/// The EN-6 item that runs the derived `deadlock-freedom` or
/// `time-lock-freedom` request item `derived` over a timed subject
/// (FR-232, FR-243): [`zone_item`] at the request item's index, its run's
/// obligation the item's kind, with the request item's caller-set
/// `max_states` and `max_transitions` bounding the symbolic states and
/// edges over EN-6's defaults.
///
/// # Errors
///
/// [`DerivedItemMismatch`] when `derived` is no such item, `item` runs
/// another item, or `item`'s timed subject or certificate check bounds the
/// live clocks by another value than the item's `max_clocks`, or, for a
/// `deadlock-freedom` item, its run or its certificate check is over a
/// package with another terminal declaration than `derived` was written
/// under (FR-411);
/// its replay then refuses as [`derived_model_item`]'s does. A run or check
/// over a package that does not hold `derived`'s anchor refuses
/// [`DerivedItemMismatch::OtherAnchor`].
#[implements("FSpec-FR-368-AC-17", "FR-1051-AC-4")]
pub fn derived_zone_item<'a, S: Clone + Eq + 'a>(
    derived: &RequestItem,
    mut item: TimedItem<'a, S>,
) -> Result<AnalyzeItem<'a>, DerivedItemMismatch> {
    let index = derived.index();
    let (Some(kind), Some(limits)) = (derived.item_kind(), derived.derived_limits()) else {
        return Err(DerivedItemMismatch::NotDerived { index });
    };
    let runs = match kind {
        ItemKind::DeadlockFreedom => {
            matches!(item.request.item, ZoneCheckItem::DeadlockFreedom)
                && item.request.obligation.kind == ObligationKind::DeadlockFreedom
        }
        ItemKind::TimeLockFreedom => {
            matches!(item.request.item, ZoneCheckItem::TimeLockFreedom)
                && item.request.obligation.kind == ObligationKind::TimeLockFreedom
        }
        ItemKind::Formula
        | ItemKind::RaceFreedom
        | ItemKind::Refinement
        | ItemKind::LoopInvariant
        | ItemKind::LoopTermination => return Err(DerivedItemMismatch::NotDerived { index }),
    };
    if !runs {
        return Err(DerivedItemMismatch::OtherItem { index, kind });
    }
    // The run's own package as well as the check's: a symmetry-reduced
    // deadlock-freedom run settles `Proved{Reduced, Uncertified}` with no
    // certificate check (FR-160), so the run alone can decide the verdict.
    let packages = [
        JoinPackage::Source(source(
            item.request.subject.system().source_package(),
            derived,
        )?),
        JoinPackage::Source(source(
            match item.certificate.subject.package {
                fsl_replay::SubjectPackage::Source { package, .. } => Some(package),
                fsl_replay::SubjectPackage::Package(_) => None,
            },
            derived,
        )?),
    ];
    join_anchor(derived, packages.clone())?;
    if kind == ItemKind::DeadlockFreedom {
        let expected = join_terminals(derived, packages)?;
        item.replay = joined_replay(item.replay, expected);
    }
    // The clock bound is fixed when the timed subject is built, so the
    // adapter checks it rather than setting it.
    let expected = derived_limit(limits, DerivedLimit::MaxClocks, DEFAULT_MAX_CLOCKS.get());
    for run in [
        item.request.subject.max_clocks().get(),
        item.certificate.max_clocks.get(),
    ] {
        if run != expected {
            return Err(DerivedItemMismatch::ClockBound {
                index,
                expected,
                run,
            });
        }
    }
    let defaults = ZoneCheckLimits::default();
    item.request.limits.max_symbolic_states = derived_limit(
        limits,
        DerivedLimit::MaxStates,
        defaults.max_symbolic_states,
    );
    item.request.limits.max_symbolic_transitions = derived_limit(
        limits,
        DerivedLimit::MaxTransitions,
        defaults.max_symbolic_transitions,
    );
    let family = claim_family(
        source(item.request.subject.system().source_package(), derived)?,
        kind,
        derived.occurrence(),
    );
    Ok(run_zone_item(index, family, item))
}

/// An EN-6 timed refinement item (FSpec FR-430, FR-144): the safety half's
/// run, the checker's request that recompiles both subjects for FR-245's
/// check of the refinement form, and the replay of its counterexample
/// (FR-145 over FR-241's delays), which in production is
/// `replay_timed_refinement_trace` over the same subjects.
pub struct TimedRefinementItem<'a, S> {
    /// The EN-6 run.
    pub request: TimedRefinementRequest<'a, S>,
    /// The checker's request over the same refinement and subjects.
    pub certificate: ZoneCertificateRequest<'a>,
    /// The checker's budgets.
    pub certificate_limits: CertificateCheckLimits,
    /// Replays the run's counterexample.
    pub replay: Box<RefinementReplayFn<'a>>,
}

/// The replay of a timed refinement counterexample (FR-145).
pub type RefinementReplayFn<'a> = dyn FnOnce(
        &TemporalCounterexample,
        &Cancel,
        &mut OutputAdmission,
    ) -> Result<RefinementTraceSettlement, ReplayRefusal>
    + 'a;

/// The `temporal-satisfaction` refinement item over a `time dense`
/// concrete subject, run on EN-6 and settled by `settle_timed_refinement`.
/// A safety half that holds settles `proved` only when FR-245's
/// `check_zone_certificate` accepts its certificate (FR-144,
/// FR-430-AC-8); the item is then its liveness half's, when `F_A` is
/// non-empty.
#[implements("FR-940-AC-61")]
#[implements("FR-621-AC-37")]
#[implements("FSpec-FR-331-AC-87")]
pub fn timed_refinement_item<'a, S: Clone + Eq + 'a>(
    index: RequestIndex,
    item: TimedRefinementItem<'a, S>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::TemporalSatisfaction,
        Some(DeclarationFamily::RelationClaim),
        Mode::Bounded,
        en6::BACKEND_ID,
        move |cancel, _engine, claim, _diagnostic, owner| {
            let TimedRefinementItem {
                request,
                certificate,
                certificate_limits,
                replay,
            } = item;
            let obligation = request.obligation.clone();
            let mut accounting = fsl_replay::outcome::accounting::ItemAccounting::new(
                index,
                fsl_replay::outcome::accounting::AccountingSettlement::Result,
            );
            super::accounting::update(&mut accounting, |record| {
                crate::analyze::settlement::accounting::zone_limits(record, request.limits)
            });
            let checked = std::cell::Cell::new(false);
            let report = (|| -> Result<EngineReport, AnalyzeRefusal> {
                let mut run = match check_timed_refinement_retaining_systems(request, cancel) {
                    Ok(run) => run,
                    Err(refusal) => {
                        return Ok(EngineReport::Refused(timed_refinement_refusal(refusal)?))
                    }
                };
                if matches!(&run.outcome.safety, TimedSafetyOutcome::Holds { .. }) {
                    match run.outcome.liveness.take() {
                        Some(TimedLivenessHalf::Refused(refusal)) => {
                            return Ok(EngineReport::Refused(zone_refusal(refusal)?));
                        }
                        original => run.outcome.liveness = original,
                    }
                }
                let record = settle_timed_refinement(
                    &run.outcome,
                    owner,
                    cancel,
                    |proof| {
                        checked.set(true);
                        let certificate = match zone_certificate_with_provision(certificate, cancel)
                        {
                            Ok(certificate) => certificate,
                            Err(refusal) => {
                                return Err(ZoneCertificateRefusal::Provision(Box::new(refusal)))
                            }
                        };
                        check_zone_certificate(
                            certificate,
                            &obligation,
                            proof,
                            certificate_limits,
                            cancel,
                        )
                    },
                    |payload, output_owner| replay(payload, cancel, output_owner),
                );
                let record = match record {
                    Ok(record) => record,
                    Err(refusal) => return Ok(EngineReport::Refused(zone_settle_refusal(refusal)?)),
                };
                let output = match record.counterexample.as_ref() {
                    Some(found) => match super::reference_output::refinement_for_systems(
                        &run.concrete,
                        &run.abstract_system,
                        found,
                        None,
                        claim,
                        cancel,
                    ) {
                        Ok(output) => output,
                        Err(refusal) => return Ok(EngineReport::Refused(*refusal)),
                    },
                    None => None,
                };
                Ok(EngineReport::Zone(Box::new(record), None, output))
            })()?;
            if checked.get() {
                super::accounting::update(&mut accounting, |record| {
                    super::accounting::zone_checker(record, certificate_limits)
                });
            }
            Ok(report.with_accounting(accounting))
        },
    )
}

/// The FR-281 "Engine refusals" row of an EN-6 refusal.
#[implements("FSpec-FR-331-AC-87")]
pub(super) fn zone_settle_refusal(refusal: ZoneSettleRefusal) -> Result<Refusal, AnalyzeRefusal> {
    match refusal {
        ZoneSettleRefusal::ReplayMaterialization(original) => {
            Err(AnalyzeRefusal::ReplayMaterialization(original))
        }
        ZoneSettleRefusal::CertificateRetention { rejection, failure } => {
            Err(AnalyzeRefusal::CertificateRetention { rejection, failure })
        }
        ZoneSettleRefusal::Check(refusal) => zone_refusal(refusal),
    }
}

/// The FR-281 "Engine refusals" row of an EN-6 refusal.
#[implements("FSpec-FR-331-AC-87")]
pub(super) fn zone_refusal(refusal: ZoneCheckRefusal) -> Result<Refusal, AnalyzeRefusal> {
    Ok(match refusal {
        ZoneCheckRefusal::SourceKey { original, code } => {
            return Err(AnalyzeRefusal::ZoneSourceKey { original, code })
        }
        ZoneCheckRefusal::NativeConstruction(stop) => match stop.allocation_requested {
            Some(requested) => Refusal::Allocation {
                requested,
                location: None,
            },
            None => Refusal::Failed(stop.cause),
        },
        ZoneCheckRefusal::RequiresBound(_) => Refusal::RequiresBound,
        ZoneCheckRefusal::Symmetry(_) => symmetry(),
        // The forms EN-6 does not decide yet.
        ZoneCheckRefusal::UnsupportedForm
        | ZoneCheckRefusal::CarriedClocks
        | ZoneCheckRefusal::HiddenCandidateClockBlocks
        | ZoneCheckRefusal::TimedAbstractLivenessTickSource => Refusal::Unsupported(NOT_YET),
        // A request defect: an obligation that is not the item's.
        ZoneCheckRefusal::ObligationMismatch => Refusal::Failed(INVALID_VALUE),
        // Engine defects, and refusals whose types name no catalog code:
        // `failed` with the broken-invariant diagnostic.
        ZoneCheckRefusal::Extent(_)
        | ZoneCheckRefusal::Atom(_)
        | ZoneCheckRefusal::Automaton(_)
        | ZoneCheckRefusal::Stopped(_)
        | ZoneCheckRefusal::Fault(_) => Refusal::Failed(BROKEN),
    })
}

/// The FR-281 "Engine refusals" row of an EN-6 timed refinement refusal.
fn timed_refinement_refusal(refusal: TimedRefinementRefusal) -> Result<Refusal, AnalyzeRefusal> {
    Ok(match refusal {
        TimedRefinementRefusal::Zone(zone) => return zone_refusal(zone),
        TimedRefinementRefusal::Subject(SubjectRefusal::Admission(failure)) => admission(&failure),
        // The subjects EN-6 does not refine yet.
        TimedRefinementRefusal::Subject(
            SubjectRefusal::ProtocolSubject | SubjectRefusal::ProtocolAbstractSide,
        ) => Refusal::Unsupported(NOT_YET),
        // A request defect: a refinement with no model, a universe the
        // request does not give, or a concrete subject that is not timed.
        TimedRefinementRefusal::Subject(SubjectRefusal::NoModels | SubjectRefusal::NoUniverse)
        | TimedRefinementRefusal::Timed(_) => Refusal::Failed(INVALID_VALUE),
        // EN-6 opens its subjects from snapshots, which stop on no budget.
        TimedRefinementRefusal::Subject(
            SubjectRefusal::Stopped(_)
            | SubjectRefusal::InitialStateLimit(_)
            | SubjectRefusal::InitialEncoding
            | SubjectRefusal::InitialConstruction(_),
        ) => Refusal::Failed(BROKEN),
    })
}

/// The refusal of two records of one universe key with different types,
/// naming the key and both types (FR-125-AC-13, AC-23).
#[implements("FR-125-AC-13", "FR-125-AC-23")]
pub(crate) fn conflicting_identity(
    conflict: &fsl_eval::simulation::ConflictingIdentity,
) -> Refusal {
    admission(&conflict.admission_failure())
}

/// What a claim with no admitted instance does with its item (FR-125
/// "Instancing"): settle `inconclusive` with a cause, or refuse. The one
/// mapping of [`fsl_eval::simulation::model::NoClaimInstances`] to an item
/// outcome, in FR-125's order, for the routes that settle through this module;
/// the model-check, statistical, SMT and product-checker routes keep their own
/// matches over their own refusal types.
pub(crate) enum InstanceStop {
    /// The item settles `inconclusive` with this cause.
    Inconclusive(fsl_replay::InconclusiveCause),
    /// The item is refused.
    Refused(Refusal),
}

/// The outcome of a claim with no admitted instance.
#[implements("FR-125-AC-13", "FR-125-AC-23")]
pub(crate) fn instance_stop(
    failure: fsl_eval::simulation::model::NoClaimInstances,
) -> InstanceStop {
    use fsl_eval::simulation::model::NoClaimInstances;
    use fsl_eval::simulation::NotSimulated;
    match failure {
        NoClaimInstances::NoInitialState => {
            InstanceStop::Inconclusive(fsl_replay::InconclusiveCause::NoInitialState)
        }
        NoClaimInstances::NoInstance => {
            InstanceStop::Inconclusive(fsl_replay::InconclusiveCause::NoInstance)
        }
        NoClaimInstances::NotSimulated(
            NotSimulated::RequiresBound(_) | NotSimulated::UnboundCapacity(_),
        ) => InstanceStop::Refused(Refusal::RequiresBound),
        NoClaimInstances::NotSimulated(NotSimulated::ConflictingIdentity(conflict)) => {
            InstanceStop::Refused(conflicting_identity(&conflict))
        }
        NoClaimInstances::NotSimulated(_) => InstanceStop::Refused(Refusal::Failed(BROKEN)),
    }
}

pub(crate) fn admission(failure: &AdmissionFailure) -> Refusal {
    let declined = |cause, record: &fsl_semantics::model::observation::AdmissionRecord| {
        let decline = DeclineCode::Fsl(
            fsl_foundation::diagnostic::Code::from_code(record.catalog.code())
                .unwrap_or(fsl_foundation::diagnostic::Code::RuntimeInvariant),
        );
        if record.fields.is_empty() {
            Refusal::Declined(cause, decline, record.catalog)
        } else {
            let detail = record
                .fields
                .iter()
                .map(|(name, value)| ((*name).to_owned(), serde_json::json!(value)))
                .collect();
            Refusal::declined_with_detail(cause, decline, record.catalog, detail)
        }
    };
    match failure {
        AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record)
            if record.catalog == fsl_foundation::diagnostic::ALLOCATION_FAILED =>
        {
            super::document::effect_decision::allocation_refusal(record)
        }
        AdmissionFailure::Refused(record) => declined(ProofRefusalCause::InvalidInput, record),
        AdmissionFailure::Incomplete(record) => {
            declined(ProofRefusalCause::IncompleteInput, record)
        }
        AdmissionFailure::Fault(fault) => Refusal::Failed(fault.catalog_code()),
    }
}

/// Preserve the native snapshot refusal as an item-level diagnostic while
/// retaining the existing terminal refusal and its FR-272 detail.
#[implements("FSpec-FR-520-AC-15", "FSpec-FR-739-AC-3")]
#[cfg(test)]
pub(crate) fn selected_snapshot_admission(
    failure: &AdmissionFailure,
    document: &fsl_semantics::model::observation::DocumentRef,
    path: Option<&str>,
) -> Refusal {
    let fsl_semantics::model::observation::AdmissionFailure::Refused(record) = failure else {
        return admission(failure);
    };
    if record.fields.get("document") != Some(&document.identity) {
        return admission(failure);
    }
    let detail = record
        .fields
        .iter()
        .map(|(name, value)| ((*name).to_owned(), serde_json::json!(value)))
        .collect();
    let decline = DeclineCode::Fsl(
        fsl_foundation::diagnostic::Code::from_code(record.catalog.code())
            .unwrap_or(fsl_foundation::diagnostic::Code::RuntimeInvariant),
    );
    Refusal::DeclinedWithAdmissionDiagnostic(
        ProofRefusalCause::InvalidInput,
        decline,
        record.catalog,
        Box::new(detail),
        Box::new(fsl_replay::OutcomeDiagnostic::from_snapshot_admission(
            record,
            document,
            path,
            failure.to_string(),
        )),
    )
}

/// Preserve a package parameter's projection refusal and admitted locus.
pub(super) fn package_parameter_type_refusal(
    package: &str,
    node: &fsl_package::CheckedNodeId,
    failure: &fsl_package::BareSelectionFailure,
) -> Refusal {
    package_projection_refusal(package, "parameter-type", serde_json::json!(node), failure)
}

/// Preserve a selected package form's existing typed projection refusal.
pub(super) fn package_projection_refusal(
    package: &str,
    fact: &str,
    node: serde_json::Value,
    failure: &fsl_package::BareSelectionFailure,
) -> Refusal {
    let mut detail = serde_json::Map::new();
    detail.insert("fact".to_owned(), serde_json::json!(fact));
    detail.insert("node".to_owned(), node);
    match failure.clone().into_view(package) {
        Ok(view) => {
            let (code, cause) = view.catalog();
            detail.insert("package".to_owned(), serde_json::json!(view.package()));
            detail.insert("reason".to_owned(), serde_json::json!(view.reason().name()));
            let locus = match view.locus().key() {
                Some(key) => match fsl_foundation::node_wire::node_key_to_json(key) {
                    Ok(value) => value,
                    Err(_) => return Refusal::Failed(BROKEN),
                },
                None => serde_json::json!({"type": "package"}),
            };
            detail.insert("locus".to_owned(), locus);
            Refusal::unsupported_with_detail(CatalogCode::new(code, cause), detail)
        }
        Err(failure) => {
            detail.insert(
                "selection".to_owned(),
                serde_json::json!(format!("{failure:?}")),
            );
            Refusal::failed_with_detail(BROKEN, detail)
        }
    }
}

fn symmetry() -> Refusal {
    Refusal::Declined(
        ProofRefusalCause::InvalidInput,
        DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
        INVALID_VALUE,
    )
}

/// The FR-281 "Engine refusals" row of an EN-1 refusal: `unsupported` only
/// for a refusal whose own FR-272 code is `unsupported_construct` or
/// `unsupported_projection`, `failed` for every other one.
#[implements("FR-259-AC-6", "FR-259-AC-7")]
#[implements("FR-286-AC-43")]
pub(crate) fn model_refusal(refusal: ModelCheckRefusal) -> Refusal {
    match refusal {
        ModelCheckRefusal::AtomRefused(outcome @ ClauseOutcome::Allocation { .. }) => {
            native_evaluation(outcome)
        }
        original => model_refusal_borrowed(original),
    }
}

#[implements("FR-259-AC-6", "FR-259-AC-7")]
#[implements("FSpec-FR-785-AC-2")]
fn model_refusal_borrowed(refusal: ModelCheckRefusal) -> Refusal {
    use filament_semantic_value::model_transition::TransitionCause;
    use filament_semantic_value::semantic_node::IdentityRefusal;
    use fsl_eval::simulation::{model::ModelKeyError, EncodingRefusal};
    use fsl_replay::IncompleteCause;
    use fsl_semantics::model::object_environment::ReferenceOriginProjectionError as OriginError;

    let identity_limit = |bound, required| {
        Refusal::Identity(EncodingRefusal::Limit(
            fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::IdentityInputBytes,
                bound,
                u128::from(required),
            ),
        ))
    };
    let allocation = |requested| Refusal::Allocation {
        requested,
        location: None,
    };
    match refusal {
        ModelCheckRefusal::GraphStopRetention { original, failure } => {
            Refusal::GraphStopRetention { original, failure }
        }
        ModelCheckRefusal::RefinementSubject(ref refusal) => refinement_owner_refusal(refusal),
        ModelCheckRefusal::Protocol(ProtocolRefusal::InitialStop(ref stop)) => {
            native_construction(*stop)
        }
        ModelCheckRefusal::StateUnobservable(fsl_eval::simulation::ExpansionStop {
            allocation_requested: Some(ref requested),
            ..
        }) => Refusal::Allocation {
            requested: *requested,
            location: None,
        },
        ModelCheckRefusal::KeyConstruction(ModelKeyError::Encoding(ref error))
        | ModelCheckRefusal::Encoding(ref error)
        | ModelCheckRefusal::Key(fsl_eval::automaton::KeyRefusal::Canonical(ref error))
        | ModelCheckRefusal::Item(ItemRefusal::Translation(
            fsl_eval::automaton::TranslationRefusal::Key(
                fsl_eval::automaton::KeyRefusal::Canonical(ref error),
            ),
        )) => Refusal::Identity(error.clone()),
        ModelCheckRefusal::KeyConstruction(ModelKeyError::Cancelled(ref source)) => {
            Refusal::Incomplete(fsl_replay::IncompleteCause::Cancelled { source: *source })
        }
        ModelCheckRefusal::KeyConstruction(ModelKeyError::Denied | ModelKeyError::SizeOverflow) => {
            Refusal::Incomplete(fsl_replay::IncompleteCause::ResourceExhausted)
        }
        ModelCheckRefusal::KeyConstruction(ModelKeyError::Unsupported(_)) => {
            Refusal::Failed(INVALID_VALUE)
        }
        ModelCheckRefusal::KeyConstruction(ModelKeyError::Fault(ref fault)) => {
            Refusal::Failed(fault.catalog_code())
        }
        ModelCheckRefusal::KeyConstruction(ModelKeyError::Origins(ref error)) => match error {
            OriginError::Denied | OriginError::SizeOverflow => {
                Refusal::Incomplete(IncompleteCause::ResourceExhausted)
            }
            OriginError::Allocation { requested } => allocation(*requested),
            OriginError::Unavailable { .. } => {
                Refusal::Incomplete(IncompleteCause::UnresolvedDynamics)
            }
            OriginError::InvalidPrefix { .. } => Refusal::Failed(BROKEN),
        },
        ModelCheckRefusal::KeyConstruction(ModelKeyError::Transition(ref error)) => match error
            .cause()
        {
            TransitionCause::NotCanonicalJson => Refusal::Failed(CatalogCode::new(
                "invalid_model_transition",
                "noncanonical-text",
            )),
            TransitionCause::NullReceiver => Refusal::Failed(CatalogCode::new(
                "invalid_model_transition",
                "null-receiver",
            )),
            TransitionCause::InputBytes { bound, required } => identity_limit(*bound, *required),
            TransitionCause::Allocation { requested } => allocation(*requested),
        },
        ModelCheckRefusal::KeyConstruction(ModelKeyError::TransitionIdentity(ref error)) => {
            match error {
                IdentityRefusal::NonCanonical => Refusal::Failed(CatalogCode::new(
                    "invalid_model_transition",
                    "noncanonical-identity",
                )),
                IdentityRefusal::InputBytes { bound, required } => {
                    identity_limit(*bound, *required)
                }
                IdentityRefusal::Allocation { requested } => allocation(*requested),
            }
        }
        ModelCheckRefusal::Admission(ref failure) => {
            if let AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) =
                failure.as_ref()
            {
                if record.catalog == fsl_foundation::diagnostic::ALLOCATION_FAILED {
                    return super::document::effect_decision::allocation_refusal(record);
                }
            }
            admission(failure)
        }
        ModelCheckRefusal::RequiresBound(_) => Refusal::RequiresBound,
        ModelCheckRefusal::UnboundCapacity(capacities) => {
            Refusal::UnboundProtocolCapacities(capacities)
        }
        ModelCheckRefusal::Symmetry(_) => symmetry(),
        ModelCheckRefusal::UnknownConstraint { .. } => Refusal::Failed(INVALID_VALUE),
        ModelCheckRefusal::StepReadUnavailable { read } => {
            named_decline(INVALID_VALUE, "step_read", read)
        }
        ModelCheckRefusal::Fault(ref fault) => Refusal::Failed(fault.catalog_code()),
        ModelCheckRefusal::FamilyIncomplete(cause) => {
            Refusal::Incomplete(fsl_replay::IncompleteCause::FamilySemanticIncomplete(cause))
        }
        ModelCheckRefusal::SpillStorage(ref error) => {
            Refusal::SpillStorage(fsl_replay::SpillStorageFailure {
                store: error.store,
                operation: error.operation,
                category: error.category,
                segment: error.segment,
            })
        }
        // A refused `holds` evaluation settles as FR-203 and FR-192 settle
        // the same outcome: `failed` with the refusal's own code and cause,
        // and a broken invariant for a refusal that names none or an outcome
        // that is no refusal (QSL-1039).
        ModelCheckRefusal::AtomRefused(ClauseOutcome::KernelRefused(ref refusal)) => {
            match (refusal.code(), refusal.cause()) {
                (Some(code), Some(cause)) => Refusal::Failed(CatalogCode::new(code, cause)),
                _ => Refusal::Failed(BROKEN),
            }
        }
        ModelCheckRefusal::AtomRefused(ClauseOutcome::FamilyRefused(ref code)) => {
            Refusal::Failed(*code)
        }
        ModelCheckRefusal::AtomRefused(_) => Refusal::Failed(BROKEN),
        // An unobservable state settles by the stop's own cause, which is
        // the broken invariant for an internal failure.
        ModelCheckRefusal::StateUnobservable(ref stop) => Refusal::Failed(stop.cause),
        // The forms and subjects EN-1 does not decide yet: a liveness or
        // refinement form, a protocol refinement or abstract side, a liveness
        // clause over an `ra` `parallel`.
        ModelCheckRefusal::ProtocolRefinement
        | ModelCheckRefusal::FormNotDecided { form: Some(_) }
        | ModelCheckRefusal::ProtocolAbstractSide
        | ModelCheckRefusal::Hyper(HyperRefusal::FormNotDecided {
            form: Some(filament_checked::model::hyper::HyperForm::Other { .. }),
        }) => Refusal::Unsupported(NOT_YET),
        // Characterization only: FR-337-AC-12 requires CaptureRead to produce
        // no engine verdict. These assertions document the current mapping of
        // that refusal, an undefined hyper constraint and missing form data;
        // they do not claim those settlements are required by FR-281.
        ModelCheckRefusal::CaptureRead { .. }
        | ModelCheckRefusal::FormNotDecided { form: None }
        | ModelCheckRefusal::Hyper(
            HyperRefusal::ConstraintUndefined { .. } | HyperRefusal::FormNotDecided { form: None },
        ) => Refusal::Unsupported(NOT_YET),
        // A routing fault: hyper_route sends an HP-5 clause to
        // `check_single_existential` alone (so `check_hyper` never sees it), and
        // every other form check_hyper decides is refused only by a router fault; a refusal
        // naming either (or the defensive no-alias branch) is a router that
        // disagrees with the engine, the engine's own fault. HP-4 `Other` also
        // reaches `check_hyper`, but it is a form the spec defines that no engine
        // builds, so it stays the unbuilt arm above.
        ModelCheckRefusal::Hyper(
            HyperRefusal::FormNotDecided { .. } | HyperRefusal::NotSingleExistential { .. },
        ) => Refusal::Failed(BROKEN),
        // Clauses and operations the engine cannot read: unsupported forms.
        ModelCheckRefusal::Translation(_) | ModelCheckRefusal::Footprint(_) => {
            Refusal::Unsupported(EXPRESSION_FORM)
        }
        // A request defect: an operation or subject count the request names
        // wrongly, or the race-freedom item over a model subject.
        ModelCheckRefusal::RaceOverModel
        | ModelCheckRefusal::Workers
        | ModelCheckRefusal::SpillMemoryCeiling
        | ModelCheckRefusal::SearchOptionsUnsupported
        | ModelCheckRefusal::LoopProofOverModel
        | ModelCheckRefusal::InvariantOverProtocol
        | ModelCheckRefusal::Liveness(LivenessRefusal::UnknownOperation { .. })
        | ModelCheckRefusal::Hyper(
            HyperRefusal::UnknownOperation { .. } | HyperRefusal::SubjectCount { .. },
        ) => Refusal::Failed(INVALID_VALUE),
        // FR-1033 and FR-205: a refused capacity binding is invalid input,
        // naming the capacity rather than reporting an engine failure.
        ModelCheckRefusal::Protocol(ProtocolRefusal::Capacity(ref refusal)) => {
            let name = match refusal {
                CapacityRefusal::UnknownName { name }
                | CapacityRefusal::InvalidValue { name, .. }
                | CapacityRefusal::Duplicate { name }
                | CapacityRefusal::Missing { name } => name,
            };
            named_decline(
                CatalogCode::new(refusal.code().as_str(), refusal.cause()),
                "capacity",
                name.clone(),
            )
        }
        // FSL FR-1033: a protocol binding FR-205's subject builder refuses is
        // the request's own `invalid_runtime_input`, so the item settles
        // `declined` `invalid-input` with that code.
        ModelCheckRefusal::Protocol(ProtocolRefusal::UnknownProtocol { ref protocol }) => {
            named_decline(INVALID_VALUE, "protocol", protocol.clone())
        }
        ModelCheckRefusal::Protocol(
            ProtocolRefusal::OverBinding { .. } | ProtocolRefusal::RolePopulation { .. },
        ) => Refusal::Declined(
            ProofRefusalCause::InvalidInput,
            DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            INVALID_VALUE,
        ),
        ModelCheckRefusal::Protocol(ProtocolRefusal::RoleMapping { role }) => named_decline(
            CatalogCode::new("invalid_runtime_input", "wrong-role-mapping"),
            "role",
            role.clone(),
        ),
        ModelCheckRefusal::Protocol(ProtocolRefusal::PackageParameterType {
            package,
            node,
            ref failure,
        }) => package_parameter_type_refusal(&package, &node, failure),
        ModelCheckRefusal::Protocol(ProtocolRefusal::PackageNodeFootprint {
            package,
            node,
            ref failure,
        }) => package_projection_refusal(
            &package,
            "protocol-node-footprint",
            serde_json::json!(node),
            failure,
        ),
        // The clause-root read reached a caller limit (`i2.*`): the refusal
        // keeps the limit's own code and names its setting, bound and the
        // count reached (FR-255 Behavior 1), not the broken-invariant code.
        ModelCheckRefusal::Item(ItemRefusal::ClauseRoot(ClauseRootRefusal::Limit(limit))) => {
            let detail = limit
                .catalog_fields()
                .unwrap_or_default()
                .into_iter()
                .map(|(name, value)| (name.to_owned(), serde_json::json!(value)))
                .collect();
            Refusal::failed_with_detail(limit.catalog_code(), detail)
        }
        // Engine defects, and refusals whose types name no catalog code
        // (a spec point for STD-444's follow-up): `failed` with the
        // broken-invariant diagnostic.
        ModelCheckRefusal::Liveness(LivenessRefusal::Automaton(_))
        | ModelCheckRefusal::Hyper(HyperRefusal::Automaton(_) | HyperRefusal::NoPartnerPath)
        | ModelCheckRefusal::Extent(_)
        | ModelCheckRefusal::Protocol(_)
        | ModelCheckRefusal::Key(_)
        | ModelCheckRefusal::Item(_) => Refusal::Failed(BROKEN),
    }
}

/// Classify the original dependency-input refusal after its native owner has
/// attached the diagnostic from the same cumulative ledger that refused it.
#[implements("FR-630-AC-13")]
fn refinement_owner_refusal(refusal: &fsl_replay::ProtocolSystemsRefusal) -> Refusal {
    use fsl_eval::simulation::model::PendingPackageForm;
    use fsl_replay::ProtocolSystemsRefusal;
    match refusal {
        ProtocolSystemsRefusal::Package(package) => match package.as_ref() {
            PendingPackageForm::World(fsl_package::BareSelectionFailure::NativeJoin(failure))
            | PendingPackageForm::Reward(fsl_package::BareSelectionFailure::NativeJoin(failure)) => {
                match failure.limit() {
                    Some(limit) => {
                        let detail = limit
                            .catalog_fields()
                            .unwrap_or_default()
                            .into_iter()
                            .map(|(name, value)| (name.to_owned(), serde_json::json!(value)))
                            .collect();
                        Refusal::failed_with_detail(limit.catalog_code(), detail)
                    }
                    None => Refusal::Failed(BROKEN),
                }
            }
            PendingPackageForm::Model(failure) => {
                if let AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) =
                    failure
                {
                    if record.catalog == fsl_foundation::diagnostic::ALLOCATION_FAILED {
                        return super::document::effect_decision::allocation_refusal(record);
                    }
                }
                admission(failure)
            }
            PendingPackageForm::World(failure) | PendingPackageForm::Reward(failure) => {
                match failure.clone().into_view("") {
                    Ok(view) => {
                        let (code, cause) = view.catalog();
                        Refusal::Unsupported(CatalogCode::new(code, cause))
                    }
                    Err(fsl_package::SlotSelectionFailure::Fault(fault)) => {
                        Refusal::Failed(fault.catalog_code())
                    }
                    Err(_) => Refusal::Failed(INVALID_VALUE),
                }
            }
            PendingPackageForm::Operations(refusal) => Refusal::Failed(
                refusal
                    .errors()
                    .first()
                    .map(|error| error.cause.catalog_code())
                    .unwrap_or(BROKEN),
            ),
            PendingPackageForm::Form { .. }
            | PendingPackageForm::MultipleTimedPreconditions { .. }
            | PendingPackageForm::MultipleTimedPostconditions { .. }
            | PendingPackageForm::Probabilistic(_) => Refusal::Unsupported(NOT_YET),
            PendingPackageForm::SourceModel(_) | PendingPackageForm::ProbabilisticNodes(_) => {
                Refusal::Failed(BROKEN)
            }
        },
        ProtocolSystemsRefusal::BudgetUnavailable => Refusal::Failed(BROKEN),
        // The checker forwards these through their existing ModelCheckRefusal
        // variants; wrapping them as an owner-construction failure is a fault.
        ProtocolSystemsRefusal::Subject(_)
        | ProtocolSystemsRefusal::Protocol(_)
        | ProtocolSystemsRefusal::Capacity(_)
        | ProtocolSystemsRefusal::UnboundCapacity(_) => Refusal::Failed(BROKEN),
    }
}

/// An EN-4 refusal: FR-192's map settles most; the rest are the "Engine
/// refusals" rows.
pub(super) fn statistical_refusal(
    refusal: fsl_replay::statistical::StatisticalRefusal,
) -> EngineReport {
    use fsl_replay::statistical::StatisticalRefusal as R;
    EngineReport::Refused(match refusal {
        R::NativeConstruction(stop) => unsettled_statistical_refusal(
            fsl_replay::statistical::UnsettledRefusal::NativeConstruction(stop),
        ),
        R::Admission(failure) => admission(&failure),
        R::Symmetry(_) => symmetry(),
        R::Workers => named_decline(INVALID_VALUE, "workers", "0".to_owned()),
        R::RequiresBound(_) => Refusal::RequiresBound,
        R::NotStatistical { .. } => Refusal::NotStatistical,
        R::PredicateRefused(outcome) if matches!(&outcome, ClauseOutcome::Allocation { .. }) => {
            unsettled_statistical_refusal(
                fsl_replay::statistical::UnsettledRefusal::PredicateRefused(outcome),
            )
        }
        R::PredicateShared(outcome)
            if matches!(outcome.as_ref(), ClauseOutcome::Allocation { .. }) =>
        {
            unsettled_statistical_refusal(
                fsl_replay::statistical::UnsettledRefusal::PredicateShared(outcome),
            )
        }
        // FR-192's map settles the rest, a refused predicate by FR-192-AC-7's
        // rows (its own code, or `incomplete`/`limit-reached`).
        settled => match settle_statistical_refusal(settled) {
            Ok(record) => return EngineReport::Statistical(Box::new(record), Default::default()),
            Err(original) => unsettled_statistical_refusal(original),
        },
    })
}

/// Preserve physical allocation sources, including their original native location.
#[implements("FR-286-AC-43")]
fn unsettled_statistical_refusal(original: fsl_replay::statistical::UnsettledRefusal) -> Refusal {
    if original.allocation().is_some() {
        return Refusal::NativeStatistical(original);
    }
    match original {
        fsl_replay::statistical::UnsettledRefusal::NativeConstruction(stop) => {
            Refusal::Failed(stop.cause)
        }
        _ => Refusal::Failed(BROKEN),
    }
}

/// FSL FR-1033-AC-5: a protocol binding the request's own input does not admit
/// settles `declined` `invalid-input`, its diagnostic naming the `member`
/// `name` it refused.
fn named_decline(code: CatalogCode, member: &str, name: String) -> Refusal {
    let mut detail = serde_json::Map::new();
    detail.insert(member.to_owned(), serde_json::json!(name));
    Refusal::declined_with_detail(
        ProofRefusalCause::InvalidInput,
        DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
        code,
        detail,
    )
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use fsl_foundation::Code;
    use fsl_replay::statistical::StatisticalRefusal;
    use fsl_replay::{IncompleteCause, TerminalValue};
    use fsl_semantics::model::observation::AdmissionRecord;
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::*;

    #[test]
    #[trace("FR-630-AC-13")]
    fn refinement_dependency_native_denial_keeps_original_stage_budget() {
        use filament_contract_model::{
            NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
        };
        let mut budget = NativeJoinBudget::new(3, 7);
        let denied = budget.accounted_charge(
            NativeJoinChargeKind::Work,
            4,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "refinement_abstract_owner",
            },
        );
        assert!(
            denied.is_err(),
            "the actual original owner's allowance is exhausted"
        );
        let failure = fsl_package_base::NativeJoinFailure::UnitDefinitions {
            setting: fsl_foundation::Setting::I2WorkUnits,
        }
        .with_budget(&budget);
        let refusal = model_refusal(ModelCheckRefusal::RefinementSubject(Box::new(
            fsl_replay::ProtocolSystemsRefusal::Package(Box::new(
                fsl_eval::simulation::model::PendingPackageForm::World(
                    fsl_package::BareSelectionFailure::NativeJoin(failure),
                ),
            )),
        )));
        let Refusal::FailedWithDetail(code, detail) = refusal else {
            panic!("the native stage limit must retain its own diagnostic");
        };
        assert_eq!(
            code,
            CatalogCode::new("stage_limit_exceeded", "work-budget-exceeded")
        );
        assert_eq!(detail["setting"], "i2.work_units");
        assert_eq!(detail["bound"], "3");
        assert_eq!(detail["actual"], "4");
        assert!(
            matches!(model_refusal(ModelCheckRefusal::RefinementSubject(Box::new(
            fsl_replay::ProtocolSystemsRefusal::BudgetUnavailable,
        ))), Refusal::Failed(code) if code == BROKEN),
            "missing or poisoned authority invents no replacement budget limit"
        );
    }

    #[test]
    #[trace("FR-621-AC-40")]
    fn temporal_conversion_refusal_retains_the_actual_unspelled_member() {
        let mut found: fsl_replay::TemporalCounterexample = fsl_replay::TemporalCounterexample {
            initial_state: 0,
            prefix: Vec::new(),
            over_binding: None,
            fairness: Vec::new(),
            kind: fsl_replay::CounterexampleKind::Formula,
            lasso: Some(fsl_replay::Lasso {
                entry: 0,
                terminal_stutter: true,
                terminal_stutter_delay: None,
            }),
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        };
        let error = fsl_replay::temporal_wire(&found, None, None)
            .expect_err("an initial terminal stutter has no retained terminal state");
        let Refusal::FailedWithDetail(code, detail) = counterexample_wire_refusal(error) else {
            panic!("the original conversion fault retains its detail");
        };
        assert_eq!(code, BROKEN);
        assert_eq!(
            detail.as_ref(),
            &serde_json::Map::from_iter([(
                "member".to_owned(),
                serde_json::json!("initial terminal stutter")
            )])
        );
        found.lasso = None;
        let wire = fsl_replay::temporal_wire(&found, None, None)
            .expect("the finite empty prefix has its ordinary spelling");
        assert_eq!(wire["kind"], "formula");
        assert_eq!(wire["prefix"], serde_json::json!([]));
        assert_eq!(wire["loop"], serde_json::json!([]));
    }

    fn record(code: Code, cause: &'static str) -> AdmissionRecord {
        AdmissionRecord {
            catalog: CatalogCode::new(code.as_str(), cause),
            fields: BTreeMap::new(),
            path: Vec::new(),
            kernel: None,
        }
    }

    /// FR-255-AC-24: a clause-root read that reached a caller `i2.*` limit
    /// keeps that limit (`stage_limit_exceeded`, setting, bound, count), and
    /// does not become the broken-invariant failure.
    #[trace("TC-3242", "FR-255-AC-1")]
    #[test]
    fn a_clause_root_limit_refusal_keeps_its_setting_bound_and_actual() {
        let limit = fsl_foundation::diagnostic::LimitExceeded::new(
            fsl_foundation::Setting::I2InputBytes,
            1_000,
            1_001,
        );
        let refusal = model_refusal(ModelCheckRefusal::Item(ItemRefusal::ClauseRoot(
            ClauseRootRefusal::Limit(limit),
        )));
        let Refusal::FailedWithDetail(code, detail) = refusal else {
            panic!("a failed refusal carrying the limit");
        };
        assert_eq!(code.code(), "stage_limit_exceeded");
        assert_ne!(code, BROKEN);
        assert_eq!(detail["setting"], "i2.input_bytes");
        assert_eq!(detail["bound"], "1000");
        assert_eq!(detail["actual"], "1001");
    }

    fn code(refusal: &Refusal) -> Option<String> {
        match refusal {
            Refusal::ReplayMaterialization(original) => original
                .cause()
                .map(|cause| format!("{}/{cause}", original.code().as_str())),
            Refusal::ReferenceOutput(cause) => Some(cause.catalog_code().to_string()),
            Refusal::Recording(cause) => Some(
                cause
                    .native_join()
                    .and_then(|native| native.limit())
                    .map_or_else(
                        || cause.code(),
                        filament_semantic_value::catalog::CatalogCoded::catalog_code,
                    )
                    .to_string(),
            ),
            Refusal::Declined(_, _, code)
            | Refusal::DeclinedWithDetail(_, _, code, _)
            | Refusal::DeclinedWithAdmissionDiagnostic(_, _, code, _, _)
            | Refusal::DeclinedWithOutcomeDiagnostic(_, _, code, _)
            | Refusal::Unsupported(code)
            | Refusal::InvalidRequest(code)
            | Refusal::UnsupportedWithDetail(code, _)
            | Refusal::FailedWithDetail(code, _)
            | Refusal::Failed(code) => Some(code.to_string()),
            Refusal::RequiresBound
            | Refusal::OperationContractRequiresBound { .. }
            | Refusal::RequiresFiniteHyperBound { .. }
            | Refusal::NotStatistical
            | Refusal::InvalidOptionValue { .. }
            | Refusal::NotEmitted
            | Refusal::UnsupportedConstruct(_)
            | Refusal::Incomplete(_)
            | Refusal::SpillStorage(_)
            | Refusal::Allocation { .. }
            | Refusal::NativeStatistical(_)
            | Refusal::NativeExactBuild(_)
            | Refusal::NativeProduct(_)
            | Refusal::GraphStopRetention { .. }
            | Refusal::NativeGraphConstruction { .. }
            | Refusal::NativeGraphAllocation { .. }
            | Refusal::UnboundProtocolCapacities(_)
            | Refusal::Identity(_) => None,
        }
    }

    /// FR-281-AC-11: a refused admission is `declined` `invalid-input` and an
    /// incomplete one `incomplete-input`, each carrying the record's full
    /// code and cause, and an admission fault is `failed`.
    #[trace("TC-763", "FR-281-AC-11")]
    #[test]
    fn admission_declines_with_the_records_full_diagnostic() {
        let refused = AdmissionFailure::Refused(Box::new(record(
            Code::InvalidRuntimeInput,
            "wrong-role-mapping",
        )));
        let Refusal::Declined(cause, decline, diagnostic) = admission(&refused) else {
            panic!("expected declined");
        };
        assert_eq!(cause, ProofRefusalCause::InvalidInput);
        assert_eq!(decline, DeclineCode::Fsl(Code::InvalidRuntimeInput));
        assert_eq!(
            diagnostic.to_string(),
            "invalid_runtime_input/wrong-role-mapping"
        );

        let incomplete = AdmissionFailure::Incomplete(Box::new(record(
            Code::UnavailableObservation,
            "missing-required-artifact",
        )));
        let Refusal::Declined(cause, _, diagnostic) = admission(&incomplete) else {
            panic!("expected declined");
        };
        assert_eq!(cause, ProofRefusalCause::IncompleteInput);
        assert_eq!(
            diagnostic.to_string(),
            "unavailable_observation/missing-required-artifact"
        );
    }

    /// The existing item diagnostic retains the selected snapshot identity,
    /// the admission's population-relative pointer and its original message.
    #[trace("FSpec-FR-520-AC-15", "FSpec-FR-739-AC-3", "FR-663-AC-5")]
    #[test]
    fn selected_snapshot_admission_keeps_its_document_locus() {
        let document = fsl_semantics::model::observation::DocumentRef {
            authority: "test-authority".into(),
            identity: "snapshot-1".into(),
        };
        let mut admission = record(Code::InvalidRuntimeInput, "invalid-value");
        admission.fields = BTreeMap::from([
            ("document", document.identity.clone()),
            ("population", "workers".into()),
            ("object", "worker-1".into()),
            ("member", "enabled".into()),
            ("path", "/populations/0/objects/0/fields/enabled".into()),
        ]);
        let failure = AdmissionFailure::Refused(Box::new(admission));

        let Refusal::DeclinedWithAdmissionDiagnostic(_, _, _, detail, diagnostic) =
            selected_snapshot_admission(&failure, &document, None)
        else {
            panic!("selected document refusal retains its item diagnostic");
        };
        let wire = serde_json::to_value(diagnostic).expect("diagnostic serializes");
        assert_eq!(wire["code"], "invalid_runtime_input");
        assert_eq!(wire["cause"], "invalid-value");
        assert_eq!(wire["message"], failure.to_string());
        assert_eq!(wire["locus"]["kind"], "document");
        assert_eq!(wire["locus"]["document"]["authority"], "test-authority");
        assert_eq!(wire["locus"]["document"]["identity"], "snapshot-1");
        assert_eq!(wire["locus"]["path"], serde_json::Value::Null);
        assert_eq!(
            wire["locus"]["pointer"],
            "/populations/0/objects/0/fields/enabled"
        );
        assert_eq!(
            wire["locus"]["object"],
            json!({"population": "workers", "key": "worker-1"})
        );
        assert_eq!(wire["locus"]["member"], "enabled");
        assert_eq!(
            detail["path"],
            json!("/populations/0/objects/0/fields/enabled")
        );

        let Refusal::DeclinedWithAdmissionDiagnostic(_, _, _, _, diagnostic) =
            selected_snapshot_admission(&failure, &document, Some("/caller/snapshot.json"))
        else {
            panic!("selected document refusal retains its item diagnostic");
        };
        let wire = serde_json::to_value(diagnostic).expect("diagnostic serializes");
        assert_eq!(wire["locus"]["path"], "/caller/snapshot.json");
    }

    /// FR-1000-AC-4/10: subject-binding admission fields reach the outcome's
    /// structured diagnostic details.
    #[trace("TC-2957", "FR-1000-AC-4", "FR-1000-AC-10")]
    #[test]
    fn admission_preserves_reference_literal_type_and_key_details() {
        let mut admission_record = record(Code::IllTyped, "operator-ineligible");
        admission_record.fields.insert("type", "Counter".to_owned());
        admission_record.fields.insert("key", "62".to_owned());
        let failure = AdmissionFailure::Refused(Box::new(admission_record));
        let Refusal::DeclinedWithDetail(_, _, diagnostic, details) = admission(&failure) else {
            panic!("expected the admission fields to be retained");
        };
        assert_eq!(diagnostic.to_string(), "ill_typed/operator-ineligible");
        assert_eq!(details["type"], "Counter");
        assert_eq!(details["key"], "62");
    }

    /// FR-281-AC-11: a malformed symmetry declaration is `declined`,
    /// `invalid-input`, `invalid_runtime_input`/`invalid-value`.
    #[trace("TC-763", "FR-281-AC-11")]
    #[test]
    fn symmetry_declines_invalid_value() {
        let Refusal::Declined(cause, decline, diagnostic) = symmetry() else {
            panic!("expected declined");
        };
        assert_eq!(cause, ProofRefusalCause::InvalidInput);
        assert_eq!(decline, DeclineCode::Fsl(Code::InvalidRuntimeInput));
        assert_eq!(diagnostic, INVALID_VALUE);
    }

    /// QSL-1039: a refused `holds` atom settles `failed` with the refusal's
    /// own code and cause as FR-203 and FR-192 settle the same outcome, a
    /// refusal naming none and a non-refusal settle the broken invariant,
    /// and an unobservable state settles by its stop's own cause.
    #[trace("TC-763")]
    #[test]
    fn a_refused_holds_atom_and_an_unobservable_state_settle_failed_with_their_own_code() {
        use filament_exact::{BoundViolation, CardinalityBound, CollectionKind, Refusal as Kernel};

        let failed = |refusal: ModelCheckRefusal| match model_refusal(refusal) {
            Refusal::Failed(code) => code,
            _ => panic!("expected failed"),
        };
        let above = Kernel::CardinalityOutOfBound {
            violation: BoundViolation::AboveMaximum,
            kind: CollectionKind::Set,
            bound: CardinalityBound::new(0, 1).expect("a bound"),
            count: 2,
        };
        assert_eq!(
            failed(ModelCheckRefusal::AtomRefused(
                ClauseOutcome::KernelRefused(above)
            )),
            CatalogCode::new("cardinality_out_of_bound", "above-maximum")
        );
        let family = CatalogCode::new("integer_out_of_domain", "outside-domain");
        assert_eq!(
            failed(ModelCheckRefusal::AtomRefused(
                ClauseOutcome::FamilyRefused(family)
            )),
            family
        );
        assert_eq!(
            failed(ModelCheckRefusal::AtomRefused(ClauseOutcome::NotBoolean)),
            BROKEN
        );
        let exhausted = CatalogCode::new("resource_exhausted", "insufficient-next-charge");
        assert_eq!(
            failed(ModelCheckRefusal::StateUnobservable(
                fsl_eval::simulation::ExpansionStop {
                    allocation_requested: None,
                    cause: exhausted,
                    limit: None
                }
            )),
            exhausted
        );
        assert_eq!(
            failed(ModelCheckRefusal::StateUnobservable(
                fsl_eval::simulation::ExpansionStop {
                    allocation_requested: None,
                    cause: BROKEN,
                    limit: None
                }
            )),
            BROKEN
        );
    }

    /// FR-281's table: only a refusal whose own code is `unsupported_*` is
    /// `unsupported`; liveness and hyper request or engine defects are
    /// `failed`.
    #[trace("TC-763", "FR-281-AC-11")]
    #[test]
    fn model_refusals_are_unsupported_only_for_unsupported_codes() {
        let unsupported = |refusal: ModelCheckRefusal| match model_refusal(refusal) {
            Refusal::Unsupported(code) => Some(code.to_string()),
            _ => None,
        };
        let failed = |refusal: ModelCheckRefusal| match model_refusal(refusal) {
            Refusal::Failed(code) => Some(code.to_string()),
            _ => None,
        };
        let not_yet = Some("unsupported_construct/not-yet-implemented".to_owned());
        let broken = Some("runtime_invariant/established-invariant-broken".to_owned());
        // QSL-2850: a routing fault is the engine's own (`failed`), never a form
        // the spec defines and no engine builds.
        for fault in [
            ModelCheckRefusal::Hyper(HyperRefusal::FormNotDecided {
                form: Some(filament_checked::model::hyper::HyperForm::StepRelation),
            }),
            ModelCheckRefusal::Hyper(HyperRefusal::NotSingleExistential { form: None }),
        ] {
            let shown = format!("{fault:?}");
            assert_eq!(failed(fault), broken, "{shown}");
        }
        // The forms the spec defines and EN-1 does not build stay unbuilt.
        for unbuilt in [
            ModelCheckRefusal::ProtocolRefinement,
            ModelCheckRefusal::ProtocolAbstractSide,
            ModelCheckRefusal::FormNotDecided {
                form: Some(filament_semantic_value::fairness::PropertyForm::Liveness),
            },
            ModelCheckRefusal::Hyper(HyperRefusal::FormNotDecided {
                form: Some(filament_checked::model::hyper::HyperForm::Other {
                    reason:
                        filament_checked::model::hyper::HyperUnsupported::ExistentialBeforeUniversal,
                }),
            }),
        ] {
            let shown = format!("{unbuilt:?}");
            assert_eq!(unsupported(unbuilt), not_yet, "{shown}");
        }
        // Open question (FR-337 standing decision QSL-1092; FR-174 states no
        // verdict): the current outcome is pinned, not decided.
        assert_eq!(
            unsupported(ModelCheckRefusal::CaptureRead {
                clause: "c".to_owned(),
                capture: "x".to_owned()
            }),
            not_yet
        );
        assert_eq!(
            unsupported(ModelCheckRefusal::Hyper(
                HyperRefusal::ConstraintUndefined {
                    cause: fsl_eval::temporal::UndefinedCause::Kernel(
                        filament_exact::Undefined::DivisionByZero
                    )
                }
            )),
            not_yet
        );
        assert_eq!(
            unsupported(ModelCheckRefusal::FormNotDecided { form: None }),
            not_yet
        );
        assert_eq!(
            unsupported(ModelCheckRefusal::Hyper(HyperRefusal::FormNotDecided {
                form: None
            })),
            not_yet
        );
        assert_eq!(
            failed(ModelCheckRefusal::Liveness(
                LivenessRefusal::UnknownOperation {
                    name: "op".to_owned()
                }
            )),
            Some("invalid_runtime_input/invalid-value".to_owned())
        );
        assert_eq!(
            failed(ModelCheckRefusal::Hyper(HyperRefusal::SubjectCount {
                expected: 2,
                found: 1
            })),
            Some("invalid_runtime_input/invalid-value".to_owned())
        );
        assert_eq!(
            failed(ModelCheckRefusal::Hyper(HyperRefusal::UnknownOperation {
                name: "op".to_owned()
            })),
            Some("invalid_runtime_input/invalid-value".to_owned())
        );
        assert_eq!(
            failed(ModelCheckRefusal::Hyper(HyperRefusal::NoPartnerPath)),
            Some("runtime_invariant/established-invariant-broken".to_owned())
        );
        assert_eq!(
            failed(ModelCheckRefusal::UnknownConstraint {
                name: "c".to_owned()
            }),
            Some("invalid_runtime_input/invalid-value".to_owned())
        );
        assert!(matches!(
            model_refusal(ModelCheckRefusal::Admission(Box::new(
                AdmissionFailure::Refused(Box::new(record(
                    Code::InvalidRuntimeInput,
                    "wrong-role-mapping",
                )))
            ))),
            Refusal::Declined(..)
        ));
    }

    /// FR-281's table for EN-4: a refused predicate is not intercepted, so
    /// `analyze` settles it as FR-192-AC-7's rows do (a family refusal by its
    /// own code, an exhausted meter `incomplete`/`limit-reached`, anything else
    /// broken), equal to the provider entry's record (FR-280); `NotStatistical`
    /// is a disposition; the rest settle through FR-192's map.
    #[trace("TC-763", "FR-281-AC-11")]
    #[test]
    fn statistical_refusals_follow_the_table() {
        use filament_exact::{ChargePoint, Incomplete, Integer, LimitKind};

        let settled = |source: &dyn Fn() -> StatisticalRefusal| match statistical_refusal(source())
        {
            EngineReport::Statistical(record, _) => {
                let expected = settle_statistical_refusal(source()).expect("a terminal record");
                assert_eq!(record.diagnostic, expected.diagnostic);
                match (&record.value, &expected.value) {
                    (TerminalValue::Failed, TerminalValue::Failed) => {}
                    (
                        TerminalValue::Incomplete(IncompleteCause::LimitReached {
                            limit: fsl_replay::ModelCheckLimit::EvaluationMeter { counter },
                            value,
                            required,
                        }),
                        TerminalValue::Incomplete(IncompleteCause::LimitReached {
                            limit:
                                fsl_replay::ModelCheckLimit::EvaluationMeter {
                                    counter: expected_counter,
                                },
                            value: expected_value,
                            required: expected_required,
                        }),
                    ) => {
                        assert_eq!(counter, expected_counter);
                        assert_eq!(value, expected_value);
                        assert_eq!(required, expected_required);
                    }
                    other => panic!("the original refusal table differs: {other:?}"),
                }
                *record
            }
            _ => panic!("expected the map's record"),
        };
        let outside = CatalogCode::new("integer_out_of_domain", "outside-domain");
        let family = settled(&|| {
            StatisticalRefusal::PredicateRefused(ClauseOutcome::FamilyRefused(outside))
        });
        assert!(matches!(family.value.native_value(), TerminalValue::Failed));
        assert_eq!(family.diagnostic, Some(outside));

        let exhausted = settled(&|| {
            StatisticalRefusal::PredicateRefused(ClauseOutcome::Incomplete(Incomplete {
                limit_kind: LimitKind::WorkUnits,
                limit: 9,
                consumed: 9,
                next_charge: Integer::from(1_i64),
                charge_point: ChargePoint::TextInputBytes,
            }))
        });
        assert!(matches!(
            exhausted.value,
            TerminalValue::Incomplete(IncompleteCause::LimitReached { value: 9, .. })
        ));

        let broken = settled(&|| StatisticalRefusal::PredicateRefused(ClauseOutcome::NotBoolean));
        assert!(matches!(broken.value.native_value(), TerminalValue::Failed));
        assert_eq!(broken.diagnostic, Some(BROKEN));

        let class = |refusal: StatisticalRefusal| match statistical_refusal(refusal) {
            EngineReport::Refused(refusal) => code(&refusal),
            _ => None,
        };
        assert_eq!(
            class(StatisticalRefusal::Admission(Box::new(
                AdmissionFailure::Refused(Box::new(record(
                    Code::InvalidRuntimeInput,
                    "wrong-role-mapping",
                )))
            ))),
            Some("invalid_runtime_input/wrong-role-mapping".to_owned())
        );
    }
    #[trace("FR-192-AC-7", "FSpec-FR-331-AC-74")]
    #[test]
    fn allocation_predicate_refusals_keep_the_original_owned_and_shared_source() {
        use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
        use std::sync::Arc;

        let owned_location = ExpressionLocation::at(ExpressionOwner::Expression, &[4, 1]);
        let owned_chain = owned_location.chain_address();
        let owned = statistical_refusal(StatisticalRefusal::PredicateRefused(
            ClauseOutcome::Allocation {
                requested: 41,
                location: Some(owned_location),
            },
        ));
        let EngineReport::Refused(Refusal::NativeStatistical(original)) = owned else {
            panic!("an owned allocation predicate must retain its original refusal");
        };
        let (requested, location) = original.allocation().expect("allocation metadata");
        assert_eq!(requested, 41);
        let location = location.expect("original expression location");
        assert_eq!(location.chain_address(), owned_chain);
        assert_eq!(location.origin, ExpressionOwner::Expression);
        assert_eq!(location.depth(), 2);
        assert_eq!(location.last_index(), Some(1));
        assert!(matches!(
            original,
            fsl_replay::statistical::UnsettledRefusal::PredicateRefused(
                ClauseOutcome::Allocation { .. }
            )
        ));

        let source = Arc::new(ClauseOutcome::Allocation {
            requested: 43,
            location: Some(ExpressionLocation::at(ExpressionOwner::Expression, &[7, 2])),
        });
        let shared = statistical_refusal(StatisticalRefusal::PredicateShared(Arc::clone(&source)));
        let EngineReport::Refused(Refusal::NativeStatistical(original)) = shared else {
            panic!("a shared allocation predicate must retain its original refusal");
        };
        let (requested, location) = original.allocation().expect("allocation metadata");
        assert_eq!(requested, 43);
        assert_eq!(location.unwrap().last_index(), Some(2));
        let fsl_replay::statistical::UnsettledRefusal::PredicateShared(actual) = original else {
            panic!("the shared source variant must remain intact");
        };
        assert!(Arc::ptr_eq(&actual, &source));
    }

    #[trace("FR-259-AC-7", "FR-259-AC-8")]
    #[test]
    fn identity_resource_refusals_survive_every_translation_wrapper() {
        use fsl_eval::automaton::{KeyRefusal, TranslationRefusal};
        use fsl_eval::simulation::EncodingRefusal;
        for error in [
            EncodingRefusal::Limit(fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::IdentityInputBytes,
                1000,
                1001,
            )),
            EncodingRefusal::Allocation { requested: 4096 },
        ] {
            for refusal in [
                ModelCheckRefusal::Encoding(error.clone()),
                ModelCheckRefusal::Key(KeyRefusal::Canonical(error.clone())),
                ModelCheckRefusal::Item(ItemRefusal::Translation(TranslationRefusal::Key(
                    KeyRefusal::Canonical(error.clone()),
                ))),
            ] {
                let Refusal::Identity(actual) = model_refusal(refusal) else {
                    panic!("typed identity resource refusal")
                };
                assert_eq!(actual, error);
            }
        }
    }
}

/// Preserve the original physical constructor request without a configured bound.
#[implements("FR-262-AC-14")]
pub(crate) fn native_construction(stop: fsl_eval::simulation::ExpansionStop) -> Refusal {
    match stop.allocation_requested {
        Some(requested) => Refusal::Allocation {
            requested,
            location: None,
        },
        None => Refusal::Failed(stop.cause),
    }
}

/// Preserve the physical constructor failure or the original request-owner
/// refusal without projecting or copying its certificate rejection locus.
#[implements("FSpec-FR-331-AC-87")]
pub(crate) fn model_settlement_refusal(
    error: fsl_replay::ModelCheckSettlementError,
) -> Result<Refusal, AnalyzeRefusal> {
    match error {
        fsl_replay::ModelCheckSettlementError::NativeConstruction(stop) => {
            Ok(native_construction(stop))
        }
        fsl_replay::ModelCheckSettlementError::OutputAdmission { rejection, failure } => {
            Err(AnalyzeRefusal::CertificateRetention { rejection, failure })
        }
        refusal => Err(AnalyzeRefusal::ModelSettlement(refusal)),
    }
}

/// Keep product construction refusals distinct from request-owned retention denial.
#[implements("FR-262-AC-14", "FSpec-FR-331-AC-87")]
pub(super) fn product_settlement_refusal(
    original: fsl_replay::ProductClosureRefusal,
) -> Result<Refusal, AnalyzeRefusal> {
    if let fsl_replay::ProductClosureRefusal::Settlement(original) = original {
        return model_settlement_refusal(*original);
    }
    if let fsl_replay::ProductClosureRefusal::OutputAdmission { rejection, failure } = original {
        return Err(AnalyzeRefusal::CertificateRetention { rejection, failure });
    }
    if original.allocation_requested().is_some() {
        return Ok(Refusal::NativeProduct(original));
    }
    Ok(Refusal::Failed(BROKEN))
}

/// Retain the original exact-product construction source through settlement.
#[implements("FR-286-AC-43")]
pub(crate) fn native_exact_build_issue(issue: fsl_replay::ExactProbBuildIssue) -> Refusal {
    Refusal::NativeExactBuild(issue)
}

/// Preserve the original physical native clause failure at an engine boundary.
#[implements("FR-286-AC-43")]
pub(super) fn native_evaluation(outcome: fsl_eval::simulation::model::ClauseOutcome) -> Refusal {
    match outcome {
        fsl_eval::simulation::model::ClauseOutcome::Allocation {
            requested,
            location,
        } => Refusal::Allocation {
            requested,
            location,
        },
        _ => Refusal::Failed(BROKEN),
    }
}
