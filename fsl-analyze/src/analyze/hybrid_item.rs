// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-750: the item of a checked hybrid claim, run on the in-process hybrid
//! provider its negotiated candidate names and settled by the arm of the
//! provider's verdict: a solver result by FR-250's map, a claimed refutation
//! by FR-450's exact replay, and an unsupported construct as a located
//! `unsupported` record. A provider's certificate is read against the entry's
//! form (a refusal is `invalid_result`), checked by FR-751 only where the
//! settlement rests on it, and written to the outcome with its check's result.

use filament_checked::model::capability::Capability;
use filament_checked::model::capability::DeclarationFamily;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::{RequestIndex, Setting};
use fsl_package::{CheckedPackage, EmitLimits};
use fsl_package_base::wire_id::WireGraph;
use fsl_replay::{
    hybrid_locus_wire, Certification, ExactGap, HybridBounds, HybridCheckBounds, HybridCheckLimits,
    HybridCounterexample, HybridCounterexampleKind, HybridInput, HybridReplayBounds,
    HybridReplayRefusal, HybridSettlement, HybridSolveRequest, HybridVerdict, IncompleteCause,
    TerminalValue, UnsupportedConstruct,
};
use fsl_route::Mode;
use fsl_semantics::check::CheckedHybridModel;
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;
use serde_json::{Map, Value};

use super::{AnalyzeItem, DeadlineSupply, EngineReport, HybridItem, Refusal};

/// What a hybrid item settled: its value and, for `refuted`, the replayed
/// counterexample with its FR-286 spelling.
#[derive(Debug)]
pub(crate) struct HybridReport {
    pub(crate) terminal: fsl_replay::TerminalRecord,
    pub(crate) counterexample: Option<Box<HybridCounterexample>>,
    pub(crate) wire: Result<Value, fsl_replay::CounterexampleWireError>,
    pub(crate) certificate: Option<fsl_replay::CertificateRecord>,
    /// The FR-286 spelling of the provider's complete counterexample when
    /// replay disagreed with it (FR-450 "Settlement").
    pub(crate) disagreement: Option<Value>,
}

/// The package and request context a hybrid item reads to spell a locus.
#[derive(Clone, Copy)]
pub(super) struct Spelling<'a> {
    pub(super) packages: &'a ModelPackageInput,
    pub(super) emit: EmitLimits,
    pub(super) read: fsl_package_base::V2ReadLimits,
    /// The run's one strict read of its package, when it holds it.
    pub(super) shared: Option<crate::provider::Shared<'a>>,
}

enum HybridSubject<'a> {
    Source {
        package: &'a CheckedPackage,
        spelling: Spelling<'a>,
        position: usize,
    },
    Package {
        bytes: &'a [u8],
        wire: &'a WireGraph,
        selected: &'a fsl_package::SelectedHybrid,
        supply: fsl_replay::HandoffSupply<'a>,
    },
}

/// The item of the hybrid claim at `claim`, or `None` when the package holds
/// no checked hybrid claim there.
#[allow(
    clippy::too_many_arguments,
    reason = "the item binds the checked claim, provider candidates, spelling, and independent resource limits"
)]
#[implements("FR-621-AC-37")]
pub(super) fn hybrid_item<'a>(
    package: &'a CheckedPackage,
    request_index: RequestIndex,
    claim: &'a OccurrenceKey,
    form: &'a HybridItem,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    limits: super::AnalyzeLimits,
    deadline: DeadlineSupply,
    provider_limits: crate::provider::ProviderLimits,
    manifest: Vec<Value>,
    candidates: Vec<fsl_foundation::BackendId>,
    spelling: Spelling<'a>,
) -> Option<AnalyzeItem<'a>> {
    let graph = package.checker_record();
    let position = graph
        .hybrid_claim_sites()
        .iter()
        .position(|site| &site.identity == claim.node() && &site.claim == claim.origin())?;
    let checked = graph.hybrid_claims().get(position)?;
    let input = HybridInput::source(graph, checked).ok()?;
    Some(run_item(
        request_index,
        claim,
        form,
        evidence_mode,
        limits,
        deadline,
        provider_limits,
        manifest,
        candidates,
        input,
        HybridSubject::Source {
            package,
            spelling,
            position,
        },
    ))
}

#[allow(
    clippy::too_many_arguments,
    reason = "the package route supplies the same item controls as the source route"
)]
#[implements("FR-447-AC-4", "FR-447-AC-20")]
pub(super) fn package_item<'a>(
    selected: &'a fsl_package::SelectedHybrid,
    bytes: &'a [u8],
    wire: &'a WireGraph,
    supply: fsl_replay::HandoffSupply<'a>,
    request_index: RequestIndex,
    form: &'a HybridItem,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    limits: super::AnalyzeLimits,
    deadline: DeadlineSupply,
    provider_limits: crate::provider::ProviderLimits,
    manifest: Vec<Value>,
    candidates: Vec<fsl_foundation::BackendId>,
) -> AnalyzeItem<'a> {
    run_item(
        request_index,
        selected.occurrence(),
        form,
        evidence_mode,
        limits,
        deadline,
        provider_limits,
        manifest,
        candidates,
        HybridInput::package(selected),
        HybridSubject::Package {
            bytes,
            wire,
            selected,
            supply,
        },
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "one shared execution owner retains all negotiated item controls"
)]
#[implements("FR-447-AC-20", "FR-750-AC-26", "FR-751-AC-1", "FR-751-AC-8")]
fn run_item<'a>(
    request_index: RequestIndex,
    claim: &'a OccurrenceKey,
    form: &'a HybridItem,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    limits: super::AnalyzeLimits,
    deadline: DeadlineSupply,
    provider_limits: crate::provider::ProviderLimits,
    manifest: Vec<Value>,
    candidates: Vec<fsl_foundation::BackendId>,
    input: HybridInput<'a>,
    subject: HybridSubject<'a>,
) -> AnalyzeItem<'a> {
    let model = input.model();
    AnalyzeItem::new_with_output_admission(
        request_index,
        Capability::TemporalSatisfaction,
        Some(DeclarationFamily::TemporalTrace),
        Mode::Bounded,
        fsl_hybrid_reference::BACKEND,
        move |cancel, engine, _claim, _diagnostic, output_admission| {
            let mut accounting = fsl_replay::outcome::accounting::ItemAccounting::new(
                request_index,
                fsl_replay::outcome::accounting::AccountingSettlement::Result,
            );
            let report = (|| {
                let root = limits.route_root(cancel);
                let exec = root.exec();
                // The package is emitted once for the item. When FSL cannot
                // emit it, no locus can be spelled or read: an FSL fault, not
                // the provider's.
                let emitted;
                let source_wire;
                let broken = || {
                    EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                        "runtime_invariant",
                        "established-invariant-broken",
                    )))
                };
                let (bytes, wire) = match &subject {
                    HybridSubject::Source {
                        package, spelling, ..
                    } => {
                        (emitted, source_wire) =
                            match emitted_graph(package, *spelling, &exec, cancel) {
                                Ok(read) => read,
                                Err(Some(cause)) => {
                                    return Ok(EngineReport::Refused(Refusal::Incomplete(cause)));
                                }
                                Err(None) => return Ok(broken()),
                            };
                        (&emitted[..], &source_wire)
                    }
                    HybridSubject::Package { bytes, wire, .. } => (*bytes, *wire),
                };
                let locate = |locus: &fsl_replay::ExpressionLocus| match &subject {
                    HybridSubject::Source {
                        package, position, ..
                    } => hybrid_locus_wire(package.checker_record(), wire, *position, locus),
                    HybridSubject::Package { selected, .. } => package_locus(selected, wire, locus),
                };
                let answer = if let Some(provider) = engine.hybrid_provider() {
                    // FSpec FR-779: an option value outside its domain
                    // settles before any solver step.
                    if let Err(refusal) = provider.check_options(&form.options) {
                        return Ok(EngineReport::Refused(Refusal::InvalidOptionValue {
                            option: refusal.option,
                            value: refusal.value,
                        }));
                    }
                    let bounds = engine.descriptor().solver_bounds();
                    let budget = form.limits.resolved_budget(
                        bounds
                            .and_then(|bounds| bounds.max_solver_time)
                            .unwrap_or(u64::MAX),
                        bounds
                            .and_then(|bounds| bounds.max_solver_steps)
                            .unwrap_or(u64::MAX),
                    );
                    let request = HybridSolveRequest {
                        input,
                        wire,
                        budget,
                        options: form.options.clone(),
                        deadline_ms: match deadline {
                            DeadlineSupply::Unbounded => None,
                            DeadlineSupply::Milliseconds(milliseconds) => Some(milliseconds),
                        },
                        plan_schedule: None,
                    };
                    super::accounting::update(&mut accounting, |record| {
                        if let Some(seconds) = budget.time_seconds() {
                            record.set_limit("max_solver_time", seconds)?;
                        }
                        if let Some(steps) = budget.steps() {
                            record.set_limit("max_solver_steps", steps)?;
                        }
                        Ok(())
                    });
                    provider.solve(&request, cancel)
                } else if let Some(exchange) = engine.hybrid_exchange() {
                    use super::hybrid_process::ProcessPackages;
                    let call = super::hybrid_process::ProcessCall {
                        exchange,
                        backend: engine.descriptor().id(),
                        candidates: &candidates,
                        manifest: &manifest,
                        package: bytes,
                        claim,
                        input,
                        wire,
                        budget: form.limits,
                        options: &form.options,
                        deadline_ms: provider_limits.deadline_ms,
                        party: engine.descriptor().party(),
                    };
                    let composed = match &subject {
                        HybridSubject::Source {
                            package, spelling, ..
                        } => {
                            let Some(dependencies) =
                                super::request::dependency_packages(package, spelling.emit)
                            else {
                                return Ok(broken());
                            };
                            super::hybrid_process::compose(
                                &call,
                                ProcessPackages::Source(dependencies),
                                &exec,
                            )
                        }
                        HybridSubject::Package {
                            selected, supply, ..
                        } => super::hybrid_process::compose(
                            &call,
                            ProcessPackages::Selected {
                                claim: selected,
                                dependencies: supply.dependencies,
                            },
                            &exec,
                        ),
                    };
                    use fsl_replay::HybridProcessRequestRefusal as Failure;
                    let request = match composed {
                        Ok(request) => request,
                        Err(Failure::Preparation(original)) => {
                            return Err(super::AnalyzeRefusal::HybridProcessPreparation(original));
                        }
                        Err(Failure::Stopped(stop)) => {
                            return Err(super::AnalyzeRefusal::ReplayMaterialization(Box::new(
                                fsl_replay::ReplayRefusal::ValueMaterialization(*stop),
                            )));
                        }
                        Err(_) => return Ok(super::hybrid_process::malformed_request()),
                    };
                    match super::hybrid_process::answer(&call, &request, cancel, &exec) {
                        Ok(answer) => answer,
                        Err(report) => return Ok(report),
                    }
                } else {
                    return Ok(EngineReport::Refused(Refusal::Unsupported(
                        CatalogCode::new("unsupported_projection", "tool-unavailable"),
                    )));
                };
                let party = engine.descriptor().party();
                let certificate = match answer.read_certificate_for(input) {
                    Err(stop) => return Ok(stop_refusal(&exec, stop)),
                    Ok(Err(refusal)) => {
                        let mut detail = Map::new();
                        detail.insert("pointer".to_owned(), refusal.pointer.into());
                        return Ok(EngineReport::Refused(Refusal::failed_with_detail(
                            CatalogCode::new("invalid_result", refusal.code.as_str()),
                            detail,
                        )));
                    }
                    Ok(Ok(certificate)) => certificate,
                };
                let replay_steps = limits
                    .engines
                    .get(Setting::HybridMaxSolverSteps)
                    .or_else(|| Setting::HybridMaxSolverSteps.default_bound())
                    .unwrap_or(u64::MAX);
                let replay_bounds = HybridReplayBounds::new(replay_steps, cancel.clone());
                let check_bounds = HybridCheckBounds::new(
                    HybridCheckLimits {
                        max_boxes: replay_steps,
                        max_constraints: replay_steps,
                        max_witnesses: replay_steps,
                        max_coefficient_bits: limits.value.integer_bits,
                    },
                    cancel.clone(),
                );
                let bounds = HybridBounds {
                    replay: &replay_bounds,
                    check: &check_bounds,
                };
                use fsl_replay::settle::hybrid::{
                    HybridTerminalRefusal as R, HybridTerminalSubject,
                };
                let native_subject = match &subject {
                    HybridSubject::Source { package, .. } => HybridTerminalSubject::Source(package),
                    HybridSubject::Package { selected, .. } => {
                        HybridTerminalSubject::Package(selected)
                    }
                };
                let settled = fsl_replay::settle::hybrid::settle_hybrid_answer_with_evidence(
                    request_index,
                    engine.descriptor().id().clone(),
                    native_subject,
                    claim,
                    answer.verdict,
                    certificate.as_ref(),
                    party,
                    evidence_mode,
                    bounds,
                    &exec,
                );
                match settled {
                    Ok((terminal, counterexample, certificate)) => {
                        let disagreement = match terminal.value().native_value() {
                            TerminalValue::Inconclusive(
                                fsl_replay::InconclusiveCause::ReplayParity(
                                    fsl_replay::DisagreementCause::HybridTrace(found),
                                ),
                            ) => match counterexample_wire(
                                &locate,
                                model,
                                found.counterexample(),
                                CounterexampleOrigin::Submitted,
                                &exec,
                            ) {
                                Ok(value) => Some(value),
                                Err(fsl_replay::CounterexampleWireError::Stopped(stop)) => {
                                    return Ok(stop_refusal(&exec, stop));
                                }
                                Err(fsl_replay::CounterexampleWireError::KernelFailure(stop)) => {
                                    return Ok(stop_refusal(
                                        &exec,
                                        fsl_eval::simulation::ExpansionFailure::from_stop(stop.0),
                                    ));
                                }
                                Err(
                                    fsl_replay::CounterexampleWireError::Unspelled(_)
                                    | fsl_replay::CounterexampleWireError::CrossModelState { .. },
                                ) => None,
                            },
                            _ => None,
                        };
                        let wire = match &counterexample {
                            Some(found) => counterexample_wire(
                                &locate,
                                model,
                                found,
                                CounterexampleOrigin::Reproduced,
                                &exec,
                            ),
                            None => Ok(Value::Null),
                        };
                        Ok(EngineReport::Hybrid(Box::new(HybridReport {
                            disagreement,
                            terminal,
                            counterexample: counterexample.map(Box::new),
                            certificate,
                            wire,
                        })))
                    }
                    Err(refusal) => match refusal {
                        R::Native(refusal) => fault_of(*refusal, &exec),
                        R::Unsupported(construct) => {
                            Ok(unsupported_construct(&locate, model, &construct))
                        }
                        R::CertificationPhase(original) => {
                            Err(super::AnalyzeRefusal::HybridCertificationPhase(original))
                        }
                        R::Retention(original, failure) => {
                            Err(super::AnalyzeRefusal::HybridTerminalRetention {
                                original,
                                failure,
                            })
                        }
                        R::ForeignClaim(_) | R::MissingCounterexample(_) => {
                            Ok(EngineReport::Refused(Refusal::Failed(super::items::BROKEN)))
                        }
                    },
                }
            })();
            report.map(|report| report.with_accounting(accounting))
        },
    )
    .hybrid()
}

/// The settlement of a replay refusal, by FR-750 "Replay refusals" (analyze
/// path). A trace that breaks FSpec FR-193 "Hybrid trace" is the provider's
/// fault, `invalid_result`/`invalid-value`. A claim whose model is missing, a
/// call whose function cannot be expanded and an ill-kinded term are checked
/// package faults, `failed`, `runtime_invariant`/`established-invariant-broken`
/// naming the invariant. A stop of the replay context is `incomplete`.
fn fault_of(
    refusal: HybridReplayRefusal,
    exec: &fsl_eval::context::EvalContext<'_>,
) -> Result<EngineReport, super::AnalyzeRefusal> {
    let invariant = |name: &str, extra: Vec<(&str, Value)>| {
        let mut detail = Map::new();
        detail.insert("invariant".to_owned(), name.into());
        for (member, value) in extra {
            detail.insert(member.to_owned(), value);
        }
        EngineReport::Refused(Refusal::failed_with_detail(
            CatalogCode::new("runtime_invariant", "established-invariant-broken"),
            detail,
        ))
    };
    Ok(match refusal {
        HybridReplayRefusal::Stopped { stop: record } => {
            EngineReport::Refused(Refusal::Incomplete(super::stop_cause(&record)))
        }
        HybridReplayRefusal::CertificateRetention { rejection, failure } => {
            return Err(super::AnalyzeRefusal::HybridCertificateRetention { rejection, failure });
        }
        HybridReplayRefusal::Trace(trace) => {
            let mut detail = Map::new();
            detail.insert("pointer".to_owned(), trace.pointer.to_string().into());
            EngineReport::Refused(Refusal::failed_with_detail(
                CatalogCode::new("invalid_result", "invalid-value"),
                detail,
            ))
        }
        HybridReplayRefusal::UnknownModel(model) => {
            invariant("hybrid-claim-model", vec![("model", model.get().into())])
        }
        HybridReplayRefusal::Expansion(gap) => invariant(
            "hybrid-call-expansion",
            vec![("gap", format!("{gap}").into())],
        ),
        HybridReplayRefusal::Exact(gap) => match gap {
            ExactGap::IllKindedTerm => invariant("hybrid-term-kind", Vec::new()),
            // `exact_replay` settles the other gaps `NotExact`, so none
            // reaches here.
            other => invariant(
                "hybrid-exact-replay",
                vec![("gap", format!("{other}").into())],
            ),
        },
        HybridReplayRefusal::Arithmetic(stop) => return Ok(stop_refusal(exec, stop)),
    })
}

pub(super) fn stop_refusal(
    _exec: &fsl_eval::context::EvalContext<'_>,
    stop: impl Into<fsl_eval::simulation::ExpansionFailure>,
) -> EngineReport {
    match stop.into() {
        fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
            EngineReport::Refused(Refusal::Incomplete(super::stop_cause(&record)))
        }
        failure => EngineReport::Refused(super::items::native_construction(failure)),
    }
}

/// The record of a provider's `Unsupported` verdict: the FSpec FR-272
/// `expression-form` detail with the construct's `locus`, or an engine fault
/// when the model has no such mode, variable, expression or term.
fn unsupported_construct(
    locate: &impl Fn(&fsl_replay::ExpressionLocus) -> Option<Value>,
    model: &CheckedHybridModel,
    construct: &UnsupportedConstruct,
) -> EngineReport {
    let fault = || {
        EngineReport::Refused(Refusal::Failed(CatalogCode::new(
            "runtime_invariant",
            "established-invariant-broken",
        )))
    };
    let Some(mode) = model.modes.get(construct.mode.get()) else {
        return fault();
    };
    let variable = match construct.variable {
        Some(index) => match model.variables.get(index.get()) {
            Some(variable) => Some(variable),
            None => return fault(),
        },
        None => None,
    };
    let located = locate(&fsl_replay::ExpressionLocus {
        site: construct.site,
        term: construct.term.clone(),
    });
    let Some(locus) = located else {
        return fault();
    };
    let mut detail = Map::new();
    detail.insert("form".to_owned(), construct.form.clone().into());
    detail.insert("declaration".to_owned(), model.name.as_str().into());
    detail.insert("mode".to_owned(), mode.name.as_str().into());
    if let Some(variable) = variable {
        detail.insert("variable".to_owned(), variable.name.as_str().into());
    }
    detail.insert("locus".to_owned(), locus);
    EngineReport::Refused(Refusal::unsupported_construct(detail))
}

#[implements("FR-447-AC-21", "FSpec-FR-322-AC-679")]
fn package_locus(
    selected: &fsl_package::SelectedHybrid,
    wire: &WireGraph,
    locus: &fsl_replay::ExpressionLocus,
) -> Option<Value> {
    use fsl_package::HybridExpressionOccurrence::*;
    let home = fsl_replay::hybrid_term_home(locus.site, 0, 0);
    let Some(place) = selected.expression_location(home, &locus.term.term) else {
        // The admitted default initial condition has no retained term slot.
        return (matches!(locus.site, fsl_replay::ExpressionSite::Initial { entry: 0 })
            && locus.term.term.is_empty())
        .then_some(Value::Null);
    };
    let node = wire.wire_value(&place.node).ok()?;
    match place.occurrence {
        Recorded(ordinal) => Some(serde_json::json!({
            "node": node,
            "occurrence": {"role": "expression", "ordinal": ordinal}
        })),
        Ambiguous | Parameter | Missing => Some(serde_json::json!({
            "node": node,
            "region": place.region,
            "occurrence": match place.occurrence {
                Ambiguous => "ambiguous",
                Parameter => "parameter",
                _ => "missing",
            },
        })),
    }
}

/// The package emitted for this request and its wire graph. A stop while either
/// is made is the item's incomplete cause; `None` is an FSL fault.
fn emitted_graph(
    package: &CheckedPackage,
    spelling: Spelling<'_>,
    exec: &fsl_eval::context::EvalContext<'_>,
    cancel: &filament_exact::Cancel,
) -> Result<(Vec<u8>, WireGraph), Option<fsl_replay::IncompleteCause>> {
    let bytes = emitted_bytes(package, spelling, cancel).map_err(|refusal| match refusal {
        crate::provider::NotAdmitted::Stopped(stop) => Some(stop.into_incomplete()),
        crate::provider::NotAdmitted::EmitterCancelled(cause) => Some(
            crate::provider::incomplete_stop(filament_exact::Stop::Cancelled { cause }),
        ),
        _ => None,
    })?;
    let graph = WireGraph::read_package_bytes_bounded(&bytes, exec.bounds(), exec.builder())
        .map_err(|refusal| match refusal {
            fsl_package_base::wire_id::BoundedWireGraphError::Stop(stop) => {
                Some(crate::provider::incomplete_stop(stop))
            }
            _ => None,
        })?;
    Ok((bytes, graph))
}

/// The v2 bytes of the package emitted for this request, whose node ids spell
/// a `Locus`.
fn emitted_bytes(
    package: &CheckedPackage,
    spelling: Spelling<'_>,
    cancel: &filament_exact::Cancel,
) -> Result<Vec<u8>, crate::provider::NotAdmitted> {
    match spelling.shared {
        Some(shared) => Ok(shared.emitted.bytes().to_vec()),
        None => crate::provider::admitted_bytes(
            package,
            spelling.packages,
            spelling.emit,
            spelling.read,
            cancel,
        )
        .map(|emitted| emitted.bytes().to_vec()),
    }
}

enum CounterexampleOrigin {
    Submitted,
    Reproduced,
}

/// The counterexample in FR-286's spelling. A counterexample whose
/// locus the package cannot spell stays the item's counterexample with its
/// spelling refused: the item never settles `failed` for it (FR-750).
#[implements("FR-750-AC-25")]
fn counterexample_wire(
    locate: &impl Fn(&fsl_replay::ExpressionLocus) -> Option<Value>,
    model: &CheckedHybridModel,
    found: &HybridCounterexample,
    origin: CounterexampleOrigin,
    exec: &fsl_eval::context::EvalContext<'_>,
) -> Result<Value, fsl_replay::CounterexampleWireError> {
    let unspelled = || fsl_replay::CounterexampleWireError::Unspelled("hybrid locus");
    match &found.kind {
        HybridCounterexampleKind::Formula => found
            .to_wire(
                model,
                &|_| Value::Null,
                &fsl_foundation::identity_text::WireLimits::new(exec.bounds(), exec.builder()),
            )
            .map_err(|stop| counterexample_wire_stop(exec, stop)),
        HybridCounterexampleKind::UndefinedEvaluation { at, .. } => {
            let mut locus = locate(&at.locus).ok_or_else(unspelled)?;
            let fields = locus.as_object_mut().ok_or_else(unspelled)?;
            match fields.get("occurrence") {
                Some(Value::Object(_)) => {}
                Some(Value::String(marker))
                    if marker == "ambiguous"
                        && matches!(origin, CounterexampleOrigin::Reproduced) =>
                {
                    if fields.get("region").is_some_and(Value::is_null) {
                        fields.remove("region");
                    }
                }
                _ => return Err(unspelled()),
            }
            found
                .to_wire(
                    model,
                    &|_| locus.clone(),
                    &fsl_foundation::identity_text::WireLimits::new(exec.bounds(), exec.builder()),
                )
                .map_err(|stop| counterexample_wire_stop(exec, stop))
        }
    }
}

fn counterexample_wire_stop(
    exec: &fsl_eval::context::EvalContext<'_>,
    stop: filament_exact::Stop,
) -> fsl_replay::CounterexampleWireError {
    match exec.portable_stop(stop, None) {
        Ok(record) => fsl_replay::CounterexampleWireError::Stopped(*record),
        Err(failure) => fsl_replay::CounterexampleWireError::KernelFailure(failure),
    }
}

#[cfg(test)]
mod tests {
    use filament_exact::{StorageBudget, StorageClass};
    use fsl_replay::{ExpansionGap, TraceFault, TraceRefusal};
    use fsl_semantics::check::{CheckedFunctionRef, HybridModelIndex};
    use ix_trace_rs::trace;

    use super::*;

    fn failed(report: EngineReport) -> (CatalogCode, Map<String, Value>) {
        match report {
            EngineReport::Refused(Refusal::FailedWithDetail(code, detail)) => (code, *detail),
            _ => panic!("expected a failed refusal with detail"),
        }
    }

    #[trace("FR-750-AC-12", "FSpec-FR-331-AC-87")]
    #[test]
    fn storage_denial_retains_the_original_hybrid_rejection() {
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let owner = StorageBudget::new(StorageClass::Workspace, 0);
        let failure = owner
            .reserve(1)
            .expect_err("zero live storage denies a one-byte reservation");
        let expected = failure.clone();
        let rejection = fsl_replay::HybridCertificateRejection {
            rule: fsl_replay::HybridCertificateRule::Coverage,
            at: "/certificate/steps/3".to_owned(),
        };
        let pointer = rejection.at.as_ptr();
        let refusal = match fault_of(
            HybridReplayRefusal::CertificateRetention { rejection, failure },
            &exec,
        ) {
            Err(refusal) => refusal,
            Ok(_) => panic!("storage denial must reach the request boundary"),
        };
        let super::super::AnalyzeRefusal::HybridCertificateRetention { rejection, failure } =
            &refusal
        else {
            panic!(
                "the original typed certificate retention refusal must reach the request boundary"
            );
        };
        assert_eq!(rejection.rule, fsl_replay::HybridCertificateRule::Coverage);
        assert_eq!(rejection.at, "/certificate/steps/3");
        assert_eq!(
            rejection.at.as_ptr(),
            pointer,
            "the original pointer storage moved without copying"
        );
        assert_eq!(failure, &expected);
        let document = refusal.document();
        let diagnostic = &document.diagnostics()[0];
        assert_eq!(diagnostic.code(), "resource_exhausted");
        assert_eq!(diagnostic.cause(), Some("insufficient-next-charge"));
        assert_eq!(owner.live(), 0);
    }

    /// FR-750-AC-12 (analyze path): a missing claim model, an unexpandable
    /// call and an ill-kinded term settle `failed`, `runtime_invariant`/
    /// `established-invariant-broken` naming `hybrid-claim-model`,
    /// `hybrid-call-expansion` and `hybrid-term-kind`; a trace that breaks
    /// FSpec FR-193 is `invalid_result`/`invalid-value` at its pointer; an
    /// stopped replay is `incomplete`.
    #[trace("TC-3037", "FR-750-AC-12")]
    #[test]
    fn each_replay_refusal_settles_by_its_row() {
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let broken = CatalogCode::new("runtime_invariant", "established-invariant-broken");
        for (refusal, invariant) in [
            (
                HybridReplayRefusal::UnknownModel(HybridModelIndex::new(3)),
                "hybrid-claim-model",
            ),
            (
                HybridReplayRefusal::Expansion(ExpansionGap::UnreachableFunction(
                    CheckedFunctionRef::new(7),
                )),
                "hybrid-call-expansion",
            ),
            (
                HybridReplayRefusal::Exact(ExactGap::IllKindedTerm),
                "hybrid-term-kind",
            ),
        ] {
            let context = format!("{refusal:?}");
            let (code, detail) = failed(
                fault_of(refusal, &exec)
                    .expect("the ordinary refusal keeps its original settlement"),
            );
            assert_eq!(code, broken, "{context}");
            assert_eq!(detail["invariant"], invariant, "{context}");
        }
        let (code, detail) = failed(
            fault_of(
                HybridReplayRefusal::Trace(TraceRefusal {
                    pointer: "/loop".parse().expect("a pointer"),
                    fault: TraceFault::LoopNotBeforeLast,
                }),
                &exec,
            )
            .expect("the ordinary refusal keeps its original settlement"),
        );
        assert_eq!(code, CatalogCode::new("invalid_result", "invalid-value"));
        assert_eq!(detail["pointer"], "/loop");
        use fsl_foundation::stop_record::{StopCause, StopRecord};
        for cause in [
            StopCause::Deadline,
            StopCause::Cancelled,
            StopCause::SearchLimit,
        ] {
            let record = StopRecord {
                cause,
                setting: None,
                bound: None,
                needed: None,
                location: None,
                call_stack: Vec::new(),
                position: None,
                steps: None,
            };
            let stopped = fault_of(
                HybridReplayRefusal::Stopped {
                    stop: Box::new(record),
                },
                &exec,
            )
            .expect("a stop keeps its original settlement");
            let EngineReport::Refused(Refusal::Incomplete(found)) = stopped else {
                panic!("a stopped replay is incomplete, never a verdict");
            };
            assert!(
                matches!(found, IncompleteCause::Stopped { ref stop } if stop.cause == cause),
                "{cause:?}: {found:?}"
            );
        }
    }

    /// FR-146-AC-8: certificate retention preserves the original live storage refusal.
    #[trace("FR-146-AC-8", "FSpec-FR-331-AC-87")]
    #[test]
    fn certificate_retention_refusal_keeps_its_storage_diagnostic() {
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let owner = StorageBudget::new(StorageClass::Workspace, 50);
        let lease = owner.reserve(48).expect("the existing retention fits");
        let failure = owner
            .reserve(8)
            .expect_err("the next reservation exceeds live storage");
        let expected = failure.clone();
        let rejection = fsl_replay::HybridCertificateRejection {
            rule: fsl_replay::HybridCertificateRule::BoxShape,
            at: "/certificate/steps/0".to_owned(),
        };
        let original_locus = rejection.at.as_ptr();
        let report = fault_of(
            HybridReplayRefusal::CertificateRetention { rejection, failure },
            &exec,
        );
        let error = match report {
            Err(error) => error,
            Ok(_) => panic!("configured retention denial keeps its original typed source"),
        };
        let super::super::AnalyzeRefusal::HybridCertificateRetention { rejection, failure } =
            &error
        else {
            panic!("the original certificate rejection accompanies the actual owner denial");
        };
        assert_eq!(rejection.rule, fsl_replay::HybridCertificateRule::BoxShape);
        assert_eq!(rejection.at, "/certificate/steps/0");
        assert_eq!(rejection.at.as_ptr(), original_locus);
        assert_eq!(failure, &expected);
        let original_failure = std::ptr::from_ref(failure);
        let document: serde_json::Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(
                &error.document_for(fsl_replay::Operation::Analyze),
            )
            .expect("the original refusal document encodes"),
        )
        .expect("the original refusal document is JSON");
        assert_eq!(document["last_stage"], "S6c");
        assert_eq!(document["diagnostics"][0]["code"], "resource_exhausted");
        assert_eq!(
            document["diagnostics"][0]["cause"],
            "insufficient-next-charge"
        );
        let super::super::AnalyzeRefusal::HybridCertificateRetention { rejection, failure } =
            &error
        else {
            panic!("serialization retains the original typed refusal");
        };
        assert_eq!(rejection.rule, fsl_replay::HybridCertificateRule::BoxShape);
        assert_eq!(rejection.at, "/certificate/steps/0");
        assert_eq!(rejection.at.as_ptr(), original_locus);
        assert_eq!(std::ptr::from_ref(failure), original_failure);
        assert_eq!(failure, &expected);
        assert_eq!(owner.live(), 48);
        drop(lease);
        assert_eq!(owner.live(), 0);
    }
}
