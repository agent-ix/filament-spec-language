// SPDX-License-Identifier: AGPL-3.0-or-later
//! The EN-6 item over an authored temporal clause of a timed subject
//! (FR-632, FR-239, FR-243): built from bytes as [`super::ClauseSubject`]
//! builds EN-1's, so the checked package, the request's subject binding and
//! the item's budgets are everything it needs.
//!
//! The timed subject and the letters of the clause borrow the model system,
//! so they are built inside the item's work, where they live exactly as long
//! as the zone search, its certificate check and the replay of its
//! counterexample (FR-237, through `replay_model_trace`'s timed reading).

use filament_checked::model::capability::Capability;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem, TimedSubjectRefusal,
    TimedSystem, DEFAULT_MAX_CLOCKS,
};
use fsl_eval::simulation::NotSimulated;
use fsl_foundation::{RequestIndex, Setting, SettingLimits};
use fsl_package::CheckedPackage;
use fsl_replay::{
    CertificateCheckLimits, CertifiedItem, ModelCheckLimit, ReplayTargetMembers, RequestTargetWire,
    TimedReplay, ZoneCertificateRequest,
};
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_route::reductions::ObligationReductions;
use fsl_route::request::ItemKind;
use fsl_route::Mode;

use ix_trace_rs::implements;

use super::clause_item::{clause_name, ReplayInputs, ReplayShape, CLAUSE_TRANSCRIPT};
use super::items::{
    admission, settle_zone_item_with_claim, TimedEvidence, TimedItem, BROKEN, CLAUSE_FAMILY,
    INVALID_VALUE,
};
use super::{
    AnalyzeItem, AnalyzeLimits, EngineBounds, EngineReport, Refusal, SourceProvision,
    SubjectBinding, TemporalItem, ENGINE_SETTINGS,
};
use crate::extent_failure::{classify_extent_failure, ExtentFailureDisposition};
use crate::zone_check::{manifest as en6, ZoneCheckItem, ZoneCheckLimits, ZoneCheckRequest};
use fsl_foundation::evidence::EvidenceMode;

/// The alias of the model whose time source the package declares, which the
/// timed subject is read under (FR-230); `None` for an untimed package.
pub(super) fn timed_model(package: &CheckedPackage) -> Option<String> {
    package
        .checker_record()
        .time_sources()
        .first()
        .map(|source| source.model.clone())
}

/// The EN-6 item that decides the authored clause at `key` over the timed
/// subject of `package`, or `None` when the package holds no such clause or
/// no timed model.
pub(super) fn zone_clause_item<'a>(
    analysis: &super::RunInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a SourceProvision,
    key: &OccurrenceKey,
    index: RequestIndex,
    form: &'a TemporalItem,
    evidence_mode: EvidenceMode,
) -> Option<AnalyzeItem<'a>> {
    let (package, input) = (analysis.package, &analysis.model);
    let node = package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.identity() == key.node() && node.claim() == key.origin())?;
    let model = timed_model(package)?;
    let (binding, form, input, invocation) = (
        binding.clone(),
        form.clone(),
        input.clone(),
        analysis.invocation.clone(),
    );
    Some(
        AnalyzeItem::new_with_output_admission(
            index,
            Capability::TemporalSatisfaction,
            CLAUSE_FAMILY,
            Mode::Bounded,
            en6::BACKEND_ID,
            move |cancel, _engine, claim, _diagnostic, output_owner| {
                run(
                    &Run {
                        index,
                        package,
                        input: &input,
                        binding: &binding,
                        limits,
                        provision,
                        node,
                        model: &model,
                        form: &form,
                        invocation: invocation.as_ref(),
                        evidence_mode,
                    },
                    output_owner,
                    cancel,
                    claim,
                )
            },
        )
        .claimed(key.clone()),
    )
}

/// What one EN-6 run of an authored clause reads.
#[derive(Clone, Copy)]
struct Run<'r, 'a> {
    index: RequestIndex,
    package: &'a CheckedPackage,
    input: &'r ModelCheckInput<'a>,
    binding: &'r SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'r SourceProvision,
    node: &'a CheckedTemporalClauseNode,
    model: &'r str,
    form: &'r TemporalItem,
    invocation: Option<&'r filament_semantic_value::value_path::InvocationDocumentRef>,
    evidence_mode: EvidenceMode,
}

#[implements("FR-1051-AC-4")]
#[implements("FR-237-AC-17")]
fn run(
    read: &Run<'_, '_>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    cancel: &filament_exact::Cancel,
    claim: Option<&OccurrenceKey>,
) -> Result<EngineReport, super::AnalyzeRefusal> {
    let Run {
        index,
        package,
        input,
        binding,
        limits,
        provision,
        node,
        model,
        form,
        invocation,
        evidence_mode,
    } = *read;
    let simulation = ModelSimulationRequest {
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
    let root = limits.route_root(cancel);
    let mut exec = root.exec();
    let system = match ModelSystem::new(simulation, &mut exec) {
        Ok(system) => system,
        Err(failure) => return Ok(EngineReport::Refused(admission(&failure))),
    };
    let max_clocks = form.max_clocks.unwrap_or(DEFAULT_MAX_CLOCKS);
    let timed = match TimedSystem::with_max_clocks(&system, model, max_clocks, &exec) {
        Ok(timed) => timed,
        Err(refusal) => return Ok(EngineReport::Refused(subject_refusal(&refusal))),
    };
    let letters = match system.clause_letters(node, &exec) {
        Ok(letters) => letters,
        Err(fsl_eval::simulation::model::LettersRefusal::Stopped(stop)) => {
            return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                stop,
            )))
        }
        Err(_) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
    };
    let Ok(name) = clause_name(node, exec.bounds(), exec.builder()) else {
        return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
    };
    let replay_exploration = fsl_eval::simulation::ExplorationLimits::default();
    let inputs = ReplayInputs {
        cancel,
        reference_budget: super::clause_item::replay_budget(system.input()),
        backend: en6::BACKEND_ID,
        package,
        binding,
        limits: &limits,
        provision,
        max_candidates: form.max_candidates,
        timed: Some(TimedReplay {
            model: model.to_owned(),
            exploration: replay_exploration,
            max_clocks,
            digital: false,
        }),
        stutter_closure: false,
        invocation,
        source_observation: None,
    };
    let bounds = zone_bounds(form, limits.engines);
    let evidence = if evidence_mode.is_checked() {
        let Some(subject) = fsl_replay::checked_subject(
            &certificate_simulation(input, binding, limits, form),
            Vec::new(),
        ) else {
            return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
        };
        Some(TimedEvidence {
            certificate: ZoneCertificateRequest {
                identity: system.identity_limits(),
                subject,
                package_provision: Ok(None),
                model,
                max_clocks,
                item: CertifiedItem::Clause {
                    claim: fsl_replay::node_occurrence(node),
                },
            },
            certificate_limits: certificate_limits(&bounds),
            replay: super::clause_item::source_replay_data(
                &inputs,
                ReplayShape {
                    target: RequestTargetWire::state_clause(name.clone()),
                    members: ReplayTargetMembers::state_clause(name.clone()),
                    node: node.identity().clone(),
                    occurrence: OccurrenceKey::new(node.identity().clone(), node.claim().clone()),
                    transcript: CLAUSE_TRANSCRIPT,
                },
            ),
        })
    } else {
        None
    };
    let item = ZoneClause {
        subject: &timed,
        clause: node.clause(),
        occurrence: fsl_replay::node_occurrence(node),
        letters: &letters,
        reductions: &form.reductions,
    }
    .item(limits.value, &bounds, evidence);
    settle_zone_item_with_claim(index, item, output_owner, cancel, claim)
}

pub(super) struct ZoneClause<'a> {
    pub subject: &'a TimedSystem<'a, 'a>,
    pub clause: &'a filament_checked::model::temporal::CheckedTemporalClause,
    pub occurrence: OccurrenceKey,
    pub letters: &'a dyn fsl_eval::model_subject::ModelLetters,
    pub reductions: &'a fsl_route::reductions::Reductions,
}

impl<'a> ZoneClause<'a> {
    #[implements("FR-632-AC-1", "FR-1051-AC-4")]
    pub(super) fn item(
        self,
        value: filament_exact::ValueLimits,
        bounds: &EngineBounds,
        evidence: Option<TimedEvidence<'a>>,
    ) -> TimedItem<'a, serde_json::Value> {
        TimedItem {
            value,
            exploration: fsl_eval::simulation::ExplorationLimits::default(),
            request: ZoneCheckRequest {
                subject: self.subject,
                item: ZoneCheckItem::Clause {
                    clause: self.clause,
                    letters: self.letters,
                },
                obligation: ItemObligation {
                    subject: serde_json::Value::Null,
                    kind: ObligationKind::Authored(self.occurrence),
                    reductions: ObligationReductions::default(),
                },
                limits: zone_limits(bounds),
                reductions: self.reductions,
            },
            evidence,
        }
    }
}

/// The refusal of a timed subject the request's binding cannot build: an
/// unbounded root needs a bound (as zone search maps it), a clock owner with
/// no universe is a defect of the binding, and a walk of the model's root
/// types that reaches its stage
/// limit is a resource stop (`incomplete`). Only the refusals the package and the
/// checker rule out (a missing timed model, a broken extent check) stay an
/// engine fault.
#[implements("FR-239-AC-4", "FR-230-AC-78")]
pub(super) fn subject_refusal(refusal: &TimedSubjectRefusal) -> Refusal {
    if let TimedSubjectRefusal::NotSimulated(refusal) = refusal {
        if let Some(requested) = refusal.allocation_requested() {
            return Refusal::Allocation {
                requested,
                location: None,
            };
        }
    }
    match refusal {
        TimedSubjectRefusal::NotSimulated(NotSimulated::RequiresBound(_)) => Refusal::RequiresBound,
        TimedSubjectRefusal::Cancelled(source) => {
            Refusal::Incomplete(crate::analyze::interrupted_cause(*source))
        }
        TimedSubjectRefusal::Construction(stop) if stop.limit().is_some() => {
            Refusal::Incomplete(fsl_replay::IncompleteCause::ResourceExhausted)
        }
        TimedSubjectRefusal::Construction(stop) => super::items::native_construction(stop.clone()),
        TimedSubjectRefusal::NotSimulated(NotSimulated::Stopped(stop)) => {
            super::items::kernel_stop_refusal(stop.clone())
        }
        TimedSubjectRefusal::Unbounded { .. } => Refusal::Failed(INVALID_VALUE),
        TimedSubjectRefusal::NotSimulated(NotSimulated::Extent(failure)) => {
            match classify_extent_failure(failure) {
                ExtentFailureDisposition::ResourceExhausted => {
                    Refusal::Incomplete(fsl_replay::IncompleteCause::ResourceExhausted)
                }
                ExtentFailureDisposition::Failed(code) => Refusal::Failed(code),
                ExtentFailureDisposition::Stopped(stop) => super::items::kernel_stop_refusal(stop),
            }
        }
        TimedSubjectRefusal::NoTimedModel { .. } | TimedSubjectRefusal::NotSimulated(_) => {
            Refusal::Failed(BROKEN)
        }
    }
}

/// The caller's settings as a budget reads them: only the rows it set.
impl SettingLimits for EngineBounds {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        ENGINE_SETTINGS
            .iter()
            .filter_map(|setting| self.get(*setting).map(|bound| (*setting, bound)))
            .collect()
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        self.set(setting, bound)
    }
}

/// EN-6's bounds for one item: the caller's `zone_check.*` settings, with
/// each member the item states in place of its setting (FR-239 "Budget
/// sources", FSpec FR-368 "Negotiation"). `model_check.*` bounds never
/// reach them.
#[implements("FR-239-AC-7")]
pub(super) fn zone_bounds(form: &TemporalItem, engines: EngineBounds) -> EngineBounds {
    let stated = |limit, value: usize| {
        form.requested_limits
            .contains(&limit)
            .then(|| u64::try_from(value).unwrap_or(u64::MAX))
    };
    let mut bounds = with_stated(
        engines,
        stated(ModelCheckLimit::MaxStates, form.limits.limits.max_states),
        stated(
            ModelCheckLimit::MaxTransitions,
            form.limits.limits.max_transitions,
        ),
    );
    if let Some(work) = form.max_check_work {
        bounds.set(Setting::ZoneCheckMaxCheckWork, work.get());
    }
    bounds
}

/// `engines` with an item's stated `max_states` and `max_transitions` as its
/// symbolic-state and symbolic-edge bounds.
pub(super) fn with_stated(
    mut engines: EngineBounds,
    max_states: Option<u64>,
    max_transitions: Option<u64>,
) -> EngineBounds {
    for (setting, stated) in [
        (Setting::ZoneCheckMaxSymbolicStates, max_states),
        (Setting::ZoneCheckMaxSymbolicTransitions, max_transitions),
    ] {
        if let Some(bound) = stated {
            engines.set(setting, bound);
        }
    }
    engines
}

/// The zone search's limits under `bounds`, each unset one at its FR-255
/// default.
#[implements("FR-239-AC-7")]
#[implements("FR-255-AC-64")]
pub(super) fn zone_limits(bounds: &EngineBounds) -> ZoneCheckLimits {
    ZoneCheckLimits::from_settings(bounds)
}

/// The certificate checker's limits under `bounds`: its work is
/// `zone_check.max_check_work`, its edges and bytes are
/// `certificate_check.max_certificate_edges` and `.max_certificate_bytes`.
#[implements("FR-255-AC-49")]
pub(super) fn certificate_limits(bounds: &EngineBounds) -> CertificateCheckLimits {
    let default = CertificateCheckLimits::default();
    CertificateCheckLimits {
        max_check_work: bounds
            .get(Setting::ZoneCheckMaxCheckWork)
            .unwrap_or(default.max_check_work),
        max_certificate_edges: bounds
            .get(Setting::CertificateCheckMaxCertificateEdges)
            .unwrap_or(default.max_certificate_edges),
        max_certificate_bytes: bounds
            .get(Setting::CertificateCheckMaxCertificateBytes)
            .unwrap_or(default.max_certificate_bytes),
        ..default
    }
}

pub(super) fn certificate_simulation<'a>(
    input: &ModelCheckInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    form: &TemporalItem,
) -> ModelSimulationRequest<'a> {
    ModelSimulationRequest {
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
    }
}

/// The EN-6 item that decides the derived `deadlock-freedom` or
/// `time-lock-freedom` item anchored at `claim` over the timed subject of
/// `package` (FR-232, FR-626, FSpec FR-368), or `None` for a package with no
/// timed model or an item kind EN-6 does not derive. A time-lock refutation
/// is a symbolic run concretised with exact rational delays (FR-241), and a
/// Zeno behaviour is reported by it (FR-240).
#[implements("FR-1051-AC-4")]
#[implements("FR-237-AC-17")]
#[implements("FR-626-AC-3")]
pub(super) fn zone_derived_item<'a>(
    analysis: &super::RunInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a SourceProvision,
    claim: &OccurrenceKey,
    index: RequestIndex,
    form: &'a TemporalItem,
    evidence_mode: EvidenceMode,
) -> Option<AnalyzeItem<'a>> {
    let input = &analysis.model;
    let model = match form.item_kind {
        ItemKind::DeadlockFreedom => timed_model(analysis.package)?,
        ItemKind::TimeLockFreedom => {
            let mut sources = input.time_sources.iter().filter(|source| {
                source.model_node().package() == claim.node().package()
                    && input
                        .timed_model_in(source.model(), claim.node().package())
                        .is_some_and(|model| model.is_timed_by(source))
            });
            let selected = sources.next()?;
            if sources.next().is_some() {
                return None;
            }
            selected.model().to_owned()
        }
        _ => return None,
    };
    Some(zone_derived(
        DerivedZoneInput {
            input: input.clone(),
            binding: binding.clone(),
            limits,
            replay: DerivedZoneReplay::Source {
                package: analysis.package,
                provision,
            },
            model,
            invocation: analysis.invocation.clone(),
            source_observation: analysis.source_observation.clone(),
            evidence_mode,
        },
        claim,
        index,
        form,
    ))
}

#[implements("FR-626-AC-3", "FR-1051-AC-43")]
pub(super) fn package_zone_time_lock_item<'a>(
    inputs: super::PackageItemInputs<'a>,
    source: &'a filament_checked::model::timed::CheckedTimeSourceRef,
    claim: &OccurrenceKey,
    index: RequestIndex,
    form: &'a TemporalItem,
    evidence_mode: EvidenceMode,
) -> AnalyzeItem<'a> {
    zone_derived(
        DerivedZoneInput {
            input: inputs.input.input(),
            binding: inputs.binding,
            limits: inputs.limits,
            replay: DerivedZoneReplay::Package {
                bytes: inputs.package_bytes,
                supply: inputs.supply,
            },
            model: source.model().to_owned(),
            invocation: inputs.invocation,
            source_observation: inputs.source_observation,
            evidence_mode,
        },
        claim,
        index,
        form,
    )
}

enum DerivedZoneReplay<'a> {
    Source {
        package: &'a CheckedPackage,
        provision: &'a SourceProvision,
    },
    Package {
        bytes: &'a [u8],
        supply: fsl_replay::HandoffSupply<'a>,
    },
}

struct DerivedZoneInput<'a> {
    input: ModelCheckInput<'a>,
    binding: SubjectBinding<'a>,
    limits: AnalyzeLimits,
    replay: DerivedZoneReplay<'a>,
    model: String,
    invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
    source_observation: Option<fsl_semantics::model::observation::DocumentRef>,
    evidence_mode: EvidenceMode,
}

fn zone_derived<'a>(
    read: DerivedZoneInput<'a>,
    claim: &OccurrenceKey,
    index: RequestIndex,
    form: &'a TemporalItem,
) -> AnalyzeItem<'a> {
    let claim = claim.clone();
    let claimed = claim.clone();
    let form = form.clone();
    let family = crate::claim_family::kind_family(form.item_kind);
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::TemporalSatisfaction,
        family,
        Mode::Bounded,
        en6::BACKEND_ID,
        move |cancel, _engine, request_claim, _diagnostic, output_owner| {
            let simulation = certificate_simulation(&read.input, &read.binding, read.limits, &form);
            let identity = read.input.reference_budget().map_or_else(
                || super::reference_output::identity_limits(&read.limits),
                |(_, limits)| limits,
            );
            let root = read.limits.route_root(cancel);
            let mut exec = root.exec();
            let system = match ModelSystem::new(simulation.clone(), &mut exec) {
                Ok(system) => system.with_identity_limits(identity),
                Err(failure) => return Ok(EngineReport::Refused(admission(&failure))),
            };
            let max_clocks = form.max_clocks.unwrap_or(DEFAULT_MAX_CLOCKS);
            let timed = match form.item_kind {
                ItemKind::TimeLockFreedom => TimedSystem::in_package_with_max_clocks(
                    &system,
                    &read.model,
                    claim.node().package(),
                    max_clocks,
                    &exec,
                ),
                _ => TimedSystem::with_max_clocks(&system, &read.model, max_clocks, &exec),
            };
            let timed = match timed {
                Ok(timed) => timed,
                Err(refusal) => return Ok(EngineReport::Refused(subject_refusal(&refusal))),
            };
            let exploration = fsl_eval::simulation::ExplorationLimits::default();
            let (zone_item, certified, obligation) = match form.item_kind {
                ItemKind::TimeLockFreedom => (
                    ZoneCheckItem::TimeLockFreedom,
                    CertifiedItem::TimeLockFreedom,
                    ObligationKind::TimeLockFreedom,
                ),
                _ => (
                    ZoneCheckItem::DeadlockFreedom,
                    CertifiedItem::DeadlockFreedom,
                    ObligationKind::DeadlockFreedom,
                ),
            };
            let bounds = zone_bounds(&form, read.limits.engines);
            let evidence = if read.evidence_mode.is_checked() {
                let Some(subject) = fsl_replay::checked_subject(&simulation, Vec::new()) else {
                    return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                };
                let shape = ReplayShape {
                    target: RequestTargetWire::default(),
                    members: Default::default(),
                    node: claim.node().clone(),
                    occurrence: claim.clone(),
                    transcript: CLAUSE_TRANSCRIPT,
                };
                let mut replay = match &read.replay {
                    DerivedZoneReplay::Source { package, provision } => {
                        let inputs = ReplayInputs {
                            cancel,
                            reference_budget: super::clause_item::replay_budget(system.input()),
                            backend: en6::BACKEND_ID,
                            package,
                            binding: &read.binding,
                            limits: &read.limits,
                            provision,
                            max_candidates: form.max_candidates,
                            timed: Some(TimedReplay {
                                model: read.model.clone(),
                                exploration,
                                max_clocks,
                                digital: false,
                            }),
                            stutter_closure: false,
                            invocation: read.invocation.as_ref(),
                            source_observation: read.source_observation.as_ref(),
                        };
                        super::clause_item::source_replay_data(&inputs, shape)
                    }
                    DerivedZoneReplay::Package { bytes, supply } => {
                        super::clause_item::trace_replay_data(
                            fsl_replay::TraceReplayRoute::Package {
                                bytes,
                                supply: *supply,
                            },
                            &read.binding,
                            &read.limits,
                            shape,
                            en6::BACKEND_ID,
                            read.invocation.as_ref(),
                            read.source_observation.as_ref(),
                        )
                    }
                };
                if let Ok(data) = &mut replay {
                    data.terminals = Some(read.input.terminal_keys());
                }
                Some(TimedEvidence {
                    certificate: ZoneCertificateRequest {
                        identity,
                        subject,
                        package_provision: Ok(None),
                        model: &read.model,
                        max_clocks,
                        item: certified,
                    },
                    certificate_limits: certificate_limits(&bounds),
                    replay,
                })
            } else {
                None
            };
            let item = TimedItem {
                value: read.limits.value,
                exploration,
                request: ZoneCheckRequest {
                    subject: &timed,
                    item: zone_item,
                    obligation: ItemObligation {
                        subject: serde_json::Value::Null,
                        kind: obligation,
                        reductions: ObligationReductions::default(),
                    },
                    limits: zone_limits(&bounds),
                    reductions: &form.reductions,
                },
                evidence,
            };
            settle_zone_item_with_claim(index, item, output_owner, cancel, request_claim)
        },
    )
    .claimed(claimed)
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    /// FR-239-AC-7: an item that states no limit, under no caller setting,
    /// runs EN-6 with the FR-255 `zone_check.*` defaults, and EN-1's bounds
    /// do not reach it. A caller setting and a stated member each replace
    /// only their own bound.
    #[trace("FR-239-AC-7")]
    #[test]
    fn an_unstated_item_runs_under_the_zone_check_defaults() {
        let mut form = TemporalItem::default();
        // EN-1's published 10^7 states and 10^8 transitions, which the item
        // did not state.
        form.limits.limits.max_states = 10_000_000;
        form.limits.limits.max_transitions = 100_000_000;
        let published = ZoneCheckLimits {
            max_symbolic_states: 1_048_576,
            max_symbolic_transitions: 16_777_216,
            max_automaton_states: 1_048_576,
            max_zone_bytes: 1_073_741_824,
            max_check_work: None,
        };
        let silent = zone_bounds(&form, EngineBounds::default());
        assert_eq!(zone_limits(&silent), published);
        assert_eq!(certificate_limits(&silent).max_check_work, 10_000_000);

        let mut caller = EngineBounds::default();
        assert!(caller.set(Setting::ZoneCheckMaxSymbolicStates, 2));
        assert!(caller.set(Setting::ZoneCheckMaxCheckWork, 3));
        form.limits.limits.max_transitions = 5;
        form.requested_limits = vec![ModelCheckLimit::MaxTransitions];
        let bounds = zone_bounds(&form, caller);
        assert_eq!(
            zone_limits(&bounds),
            ZoneCheckLimits {
                max_symbolic_states: 2,
                max_symbolic_transitions: 5,
                max_check_work: Some(3),
                ..published
            }
        );
        assert_eq!(certificate_limits(&bounds).max_check_work, 3);

        form.max_check_work = std::num::NonZeroU64::new(7);
        let bounds = zone_bounds(&form, EngineBounds::default());
        assert_eq!(zone_limits(&bounds).max_check_work, Some(7));
        assert_eq!(certificate_limits(&bounds).max_check_work, 7);
    }

    /// An analyze caller's four distinct `zone_check.*` values reach the EN-6
    /// limits the item builds, and its `model_check.*` values change none.
    #[trace("FR-255-AC-64", "FR-255-AC-65")]
    #[test]
    fn the_callers_zone_check_values_reach_the_zone_search_limits() {
        let form = TemporalItem::default();
        let mut limits =
            crate::analyze::AnalyzeLimits::published(crate::analyze::DeadlineSupply::Unbounded);
        for (setting, bound) in [
            (Setting::ZoneCheckMaxSymbolicStates, 13),
            (Setting::ZoneCheckMaxSymbolicTransitions, 29),
            (Setting::ZoneCheckMaxAutomatonStates, 31),
            (Setting::ZoneCheckMaxZoneBytes, 43),
        ] {
            assert!(limits.engines.set(setting, bound));
        }
        let expected = ZoneCheckLimits {
            max_symbolic_states: 13,
            max_symbolic_transitions: 29,
            max_automaton_states: 31,
            max_zone_bytes: 43,
            max_check_work: None,
        };
        assert_eq!(zone_limits(&zone_bounds(&form, limits.engines)), expected);

        for setting in [
            Setting::ModelCheckMaxStates,
            Setting::ModelCheckMaxTransitions,
            Setting::ModelCheckMaxAutomatonStates,
        ] {
            assert!(limits.engines.set(setting, 97));
        }
        assert_eq!(zone_limits(&zone_bounds(&form, limits.engines)), expected);
    }

    /// FR-255-AC-49: the caller's `certificate_check.*` bounds are the ones
    /// the certificate checker and the probability document run under.
    #[trace("TC-721", "FR-255-AC-49")]
    #[test]
    fn caller_certificate_bounds_reach_the_checkers() {
        use crate::analyze::ProbabilisticLimits;

        let mut caller = EngineBounds::default();
        assert!(caller.set(Setting::CertificateCheckMaxCertificateEdges, 11));
        assert!(caller.set(Setting::CertificateCheckMaxCertificateBytes, 12));
        assert!(caller.set(Setting::CertificateCheckMaxWorkingBytes, 13));
        let checker = certificate_limits(&caller);
        assert_eq!(checker.max_certificate_edges, 11);
        assert_eq!(checker.max_certificate_bytes, 12);
        let exact = ProbabilisticLimits::Exact(Default::default()).under(&caller);
        let ProbabilisticLimits::Exact(exact) = exact else {
            panic!("the evidence kind is unchanged");
        };
        assert_eq!(exact.document.bytes, 12);
        assert_eq!(exact.document.storage_bytes, 13);
    }

    /// A clock owner with no universe is a defect of the request's binding,
    /// and a missing timed model, which the package rules out, stays a fault.
    #[trace("TC-694", "FR-239-AC-4")]
    #[test]
    fn a_timed_subject_refusal_is_typed_by_what_causes_it() {
        let code = |refusal: Refusal| match refusal {
            Refusal::Failed(code) | Refusal::Unsupported(code) => Some(code),
            _ => None,
        };
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let node = filament_exact::NodeKey::construct(
            "test".to_owned(),
            vec![filament_exact::PathSegment::Text("n".to_owned())],
            0,
            exec.bounds(),
            exec.builder(),
        )
        .expect("a valid node key");
        let domains = fsl_semantics::family::ClaimExtent::from_domains(
            [(
                filament_semantic_value::bound::DomainKey::Node { node, path: vec![] },
                fsl_foundation::bound::DomainKind::Integer,
            )]
            .into(),
        );
        let fsl_semantics::family::ClaimExtent::Unbounded(domains) = domains else {
            panic!("one domain is unbounded");
        };
        let requires = subject_refusal(&TimedSubjectRefusal::NotSimulated(
            NotSimulated::RequiresBound(fsl_eval::simulation::RequiresBound {
                domains: Some(domains),
                capacities: Vec::new(),
                clock_references: Vec::new(),
            }),
        ));
        assert!(matches!(requires, Refusal::RequiresBound));
        let unbounded = subject_refusal(&TimedSubjectRefusal::Unbounded {
            clock: "x".to_owned(),
        });
        assert_eq!(code(unbounded), Some(INVALID_VALUE));
        let absent = subject_refusal(&TimedSubjectRefusal::NoTimedModel {
            model: "M".to_owned(),
        });
        assert_eq!(code(absent), Some(BROKEN));
        let limit = subject_refusal(&TimedSubjectRefusal::NotSimulated(NotSimulated::Extent(
            fsl_semantics::family::ClassifyFailure::Limit(
                fsl_foundation::diagnostic::LimitExceeded::new(
                    fsl_foundation::setting::Setting::S3Nodes,
                    1,
                    2,
                ),
            ),
        )));
        assert!(matches!(
            limit,
            Refusal::Incomplete(fsl_replay::IncompleteCause::ResourceExhausted)
        ));
    }
}
