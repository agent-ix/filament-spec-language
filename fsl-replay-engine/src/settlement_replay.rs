// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay transport data bound to a settlement's original checked selection.

use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_foundation::budget::OutputAdmission;
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::certificate::closure::vocabulary::{
    CertificateRequest, ProtocolCertificateRequest,
};
use fsl_replay_base::certificate::subject::vocabulary::{
    CheckedSubject, ModelTraceSubject, SubjectPackage, TimedReplay,
};
use fsl_replay_base::model_check::counterexample::TemporalCounterexample;
use fsl_replay_base::model_check::item::CheckItem;
use fsl_replay_base::model_check::replay::vocabulary::{HandoffSupply, ProtocolTraceSubject};
use fsl_replay_base::request::package::ReplayPackage;
use fsl_replay_base::request::StateEnvironment;
use fsl_replay_base::result::ReplaySource;
use fsl_replay_base::target::{ModelSubjectTarget, RequestTargetWire};
use fsl_replay_base::witness::{EnvelopeSource, NoPayload, WitnessEnvelope, WitnessPacket};
use fsl_replay_base::witness_payload::FamilyPayload;
use fsl_replay_certificate_check::execute::ReplayRefusal;
use fsl_replay_certificate_check::model_check::replay::{
    self, ModelTraceEvidence, ModelTraceReplayResult,
};
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
use fsl_replay_certificate_check::request::DependencyEntryWire;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;
use std::collections::BTreeMap;

/// Original transport route, without a precomputed replay decision.
pub enum TraceReplayRoute<'a> {
    /// Recompile the original source through the production source driver.
    Source {
        /// Source bytes keyed by their admitted labels.
        bytes: Vec<(String, String, Vec<u8>)>,
        /// Original dependency selections.
        dependencies: Vec<DependencyEntryWire>,
        /// Original acquisition result, observed only when replay is demanded.
        emission_selections: Result<
            Vec<fsl_package_base::TemporalClockSelection>,
            Box<fsl_replay_base::outcome::front_end_refusal::CompileRefusal>,
        >,
    },
    /// Strictly read the original package and its handoff beside it.
    Package {
        /// Original admitted bytes.
        bytes: &'a [u8],
        /// The same handoff supplied to package admission.
        supply: HandoffSupply<'a>,
    },
}

/// Plain transport metadata. Subject, item, budgets and cancellation come
/// from the settlement selection rather than a second replay subject.
pub struct TraceReplayData<'a> {
    /// Original source or package acquisition.
    pub route: TraceReplayRoute<'a>,
    /// The existing envelope metadata; settlement attaches its actual payload.
    pub packet: WitnessPacket<NoPayload>,
    /// Original external replay selector when this is not a model-root item.
    pub target: RequestTargetWire,
    /// Original replay bounds.
    pub limits: ReplayLimits,
    /// Original configured reader bounds.
    pub stage_limits: BTreeMap<String, u64>,
    /// Original function invocation, if selected.
    pub invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
    /// Original function observation, if selected.
    pub observation: Option<filament_semantic_value::value_path::ObservationIdentity>,
    /// Receipt documents excluded from ordinary snapshot replay.
    pub excluded_documents: Vec<DocumentRef>,
    /// Required terminal declaration join of a derived item.
    pub terminals: Option<filament_checked::model::terminal::TerminalKeys>,
}

fn fault(cause: &'static str) -> ReplayRefusal {
    ReplayRefusal::Fault(InternalFault::new("replay", cause))
}

#[cfg(feature = "test-support")]
thread_local! {
    static FAIL_REPLAY_EMISSION: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Inject a writer fault into the next source replay emission on this thread.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn with_failing_replay_emitter<T>(run: impl FnOnce() -> T) -> T {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            FAIL_REPLAY_EMISSION.set(false);
        }
    }

    assert!(!FAIL_REPLAY_EMISSION.replace(true), "nested replay emitter fault");
    let _reset = Reset;
    let result = run();
    assert!(!FAIL_REPLAY_EMISSION.get(), "the source replay never emitted");
    result
}

#[implements("FR-940-AC-22")]
fn provide_replay_package(
    package: &fsl_package::CheckedPackage,
    selections: &[fsl_package_base::TemporalClockSelection],
    limits: fsl_package_base::EmitLimits,
    cancel: &filament_exact::Cancel,
) -> Result<fsl_package_base::PackageProvision, fsl_package::ImportViewRefusal> {
    #[cfg(feature = "test-support")]
    if FAIL_REPLAY_EMISSION.replace(false) {
        let fired = std::cell::Cell::new(false);
        let result = fsl_package::test_support::provide_package_with_fault_for_test(
            package,
            selections,
            limits,
            cancel,
            &|_| {
                fired.set(true);
                Some(fsl_package_base::EmitRefusal::Encoding {
                    reason: "injected replay node write fault".to_owned(),
                })
            },
        );
        assert!(fired.get(), "the replay emitter never attempted a node write");
        return result;
    }
    fsl_package::provide_package(package, selections, limits, cancel)
}

enum PreparedTraceReplay<'a> {
    Wire {
        wire: Box<ReplayRequestWire>,
        supply: Option<HandoffSupply<'a>>,
        emission_selections: Vec<fsl_package_base::TemporalClockSelection>,
        storage: filament_exact::StorageLease,
    },
    Retained {
        // Complete acquisitions keep their original admission charge while replay runs.
        _wire_storage: Option<filament_exact::StorageLease>,
        _declared_domains: Vec<fsl_replay_base::identity::DeclaredDomain>,
    },
}

/// The borrowed parts of a model replay selection the replay reads: a zone
/// witness selects them from its certificate request without a second
/// subject owner.
struct BoundSelection<'s, 'p> {
    subject: &'s CheckedSubject<'p>,
    item: CheckItem<'s>,
    temporal_clock_selections: &'s [fsl_package_base::TemporalClockSelection],
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    clocks: &'s fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection,
    reading: Option<&'s TimedReplay>,
}

/// Original model replay subject, identity limits and clock selection.
pub struct ModelTraceReplaySelection<'s, 'p, 'c, 'r> {
    /// The original checked certificate request.
    pub selected: &'s CertificateRequest<'p>,
    /// Identity limits selected by the original model-check request.
    pub identity: filament_semantic_value::identity_limits::IdentityLimits,
    /// The original settlement clock selection.
    pub clocks: &'c fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection,
    /// The selected timing evidence, when present.
    pub reading: Option<&'r TimedReplay>,
}

struct TraceWireSubject<'s, 'p, 'e, 'r, P: FamilyPayload> {
    selected: &'s CheckedSubject<'p>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    envelope: &'e WitnessEnvelope<P>,
    model: bool,
    retained_clause: Option<&'r OccurrenceKey>,
}

impl<'a> TraceReplayData<'a> {
    #[implements("FR-1051-AC-43")]
    fn envelope<'p, T: fsl_eval::simulation::SubjectTransition>(
        &self,
        payload: &'p TemporalCounterexample<T>,
        ctx: &EvalContext<'_>,
    ) -> Result<
        (
            WitnessEnvelope<&'p TemporalCounterexample<T>>,
            Option<ModelSubjectTarget>,
        ),
        ReplayRefusal,
    > {
        let packet = &self.packet;
        let occurrence = packet
            .occurrence_key
            .as_ref()
            .ok_or_else(|| fault("settlement-replay-occurrence"))?;
        let model = ModelSubjectTarget::from_occurrence(occurrence).filter(|_| {
            packet.replay_target.function.is_some()
                || matches!(packet.source, Some(EnvelopeSource::ModelTrace))
        });
        let stop = |stop| replay::stop_refusal(ctx, stop);
        let declared_domains = packet
            .declared_domains
            .as_ref()
            .map(|domains| {
                domains
                    .iter()
                    .map(|domain| domain.checked_copy(ctx.bounds(), ctx.builder()))
                    .collect::<Result<Vec<_>, _>>()
            })
            .transpose()
            .map_err(stop)?;
        let source = if model.is_some() {
            Some(EnvelopeSource::ModelTrace)
        } else {
            packet
                .source
                .as_ref()
                .map(|source| source.checked_copy(ctx.bounds(), ctx.builder()))
                .transpose()
                .map_err(stop)?
        };
        let rebound = WitnessPacket {
            obligation_identity: packet.obligation_identity.clone(),
            occurrence_key: packet.occurrence_key.clone(),
            clause_node: packet.clause_node.clone(),
            replay_target: if model.is_some() {
                Default::default()
            } else {
                packet.replay_target.clone()
            },
            profile_selections: packet.profile_selections.clone(),
            run_limits: packet.run_limits,
            declared_domains,
            backend: packet.backend.clone(),
            trace_position: packet.trace_position.clone(),
            source,
            family_payload: Some(payload),
        };
        let envelope = match &model {
            Some(target) => WitnessEnvelope::reconstruct_model_subject(
                rebound,
                self.limits,
                target.clone(),
                ctx.bounds(),
                ctx.builder(),
            ),
            None => WitnessEnvelope::reconstruct(rebound, self.limits, ctx.bounds(), ctx.builder()),
        }
        .map_err(|error| match error {
            fsl_replay_base::witness::WitnessRefusal::BoundExceeded(bound) => {
                ReplayRefusal::Request(
                    fsl_replay_base::request::ReplayRequestRefusal::BoundExceeded(bound),
                )
            }
            fsl_replay_base::witness::WitnessRefusal::Stopped(stop) => {
                replay::stop_refusal(ctx, stop)
            }
            _ => fault("settlement-replay-envelope"),
        })?;
        Ok((envelope, model))
    }

    #[implements("FR-1051-AC-43")]
    fn prepare<P: FamilyPayload>(
        self,
        subject: TraceWireSubject<'_, '_, '_, '_, P>,
        clock_item: CheckItem<'_>,
        native_clocks: &[fsl_package_base::TemporalClockSelection],
        clocks: &fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection,
        owner: &mut OutputAdmission,
        ctx: &mut EvalContext<'_>,
    ) -> Result<PreparedTraceReplay<'a>, ReplayRefusal> {
        let TraceWireSubject {
            selected,
            identity,
            envelope,
            model,
            retained_clause,
        } = subject;
        replay::poll_cancel(ctx)?;
        let mut wire_storage = ctx.builder().reserve(0).map_err(ReplayRefusal::ValueMaterialization)?;
        let (package, dependencies, byte_provision, supply, emission_selections) = match (
            self.route,
            selected.package,
        ) {
            (
                TraceReplayRoute::Source {
                    bytes,
                    dependencies,
                    emission_selections,
                },
                SubjectPackage::Source { package, .. },
            ) => {
                if let (Some(claim), SubjectPackage::Source { read: None, .. }) =
                    (retained_clause, selected.package)
                {
                    let native = provide_replay_package(
                        package,
                        native_clocks,
                        selected.limits.emit,
                        ctx.bounds().cancel(),
                    )
                    .map_err(|error| ReplayRefusal::Provision(Box::new(error)))?;
                    match native.emission {
                        fsl_package_base::AnalysisEmission::GraphOnly { graph, .. } => {
                            fsl_replay_certificate_check::certificate::clock_selection::validate_retained_declaration(selected, claim, &graph, clocks.rows(), ctx)?;
                            bind_trace_limits(self.stage_limits, selected.limits, identity, owner, ctx, &mut wire_storage)?;
                            return Ok(PreparedTraceReplay::Retained {
                                _wire_storage: None,
                                _declared_domains: Vec::new(),
                            });
                        }
                        fsl_package_base::AnalysisEmission::Refused(refusal) => {
                            return Err(ReplayRefusal::Provision(Box::new(
                                fsl_package::ImportViewRefusal::RootEmission {
                                    refusal: Box::new(refusal),
                                },
                            )))
                        }
                        fsl_package_base::AnalysisEmission::Complete(_) => {}
                    }
                }
                let emission_selections =
                    emission_selections.map_err(|refusal| ReplayRefusal::Recompile {
                        refusal,
                        pointer: None,
                    })?;
                if matches!(clock_item, CheckItem::Clause { .. }) {
                    fsl_replay_certificate_check::certificate::clock_selection::validate_settlement_clocks(
                        selected, clock_item, &emission_selections, clocks, ctx,
                    )?;
                }
                let supplied = provide_replay_package(
                    package,
                    &emission_selections,
                    selected.limits.emit,
                    ctx.bounds().cancel(),
                )
                .map_err(|error| ReplayRefusal::Provision(Box::new(error)))?;
                let emission = match supplied.emission {
                    fsl_package_base::AnalysisEmission::Complete(emission) => emission,
                    fsl_package_base::AnalysisEmission::GraphOnly { graph, refusal } => {
                        if let Some(claim) = retained_clause {
                            fsl_replay_certificate_check::certificate::clock_selection::validate_retained_declaration(selected, claim, &graph, clocks.rows(), ctx)?;
                            bind_trace_limits(self.stage_limits, selected.limits, identity, owner, ctx, &mut wire_storage)?;
                            return Ok(PreparedTraceReplay::Retained {
                                _wire_storage: None,
                                _declared_domains: Vec::new(),
                            });
                        }
                        return Err(ReplayRefusal::Provision(Box::new(
                            fsl_package::ImportViewRefusal::RootEmission {
                                refusal: Box::new(refusal),
                            },
                        )));
                    }
                    fsl_package_base::AnalysisEmission::Refused(refusal) => {
                        return Err(ReplayRefusal::Provision(Box::new(
                            fsl_package::ImportViewRefusal::RootEmission {
                                refusal: Box::new(refusal),
                            },
                        )))
                    }
                };
                (
                    ReplayPackage::read_emitted(emission.package(), self.limits.input_bytes)
                        .map_err(ReplayRefusal::PackageWireRead)?,
                    dependencies,
                    bytes,
                    None,
                    emission_selections,
                )
            }
            (TraceReplayRoute::Package { bytes, supply }, SubjectPackage::Package(package)) => {
                if Some(bytes) != package.package().canonical_bytes() {
                    return Err(ReplayRefusal::Request(
                        fsl_replay_base::request::ReplayRequestRefusal::AdmissionMismatch,
                    ));
                }
                (
                    ReplayPackage::read(bytes, self.limits.input_bytes)
                        .map_err(ReplayRefusal::PackageWireRead)?,
                    Vec::new(),
                    Vec::new(),
                    Some(supply),
                    Vec::new(),
                )
            }
            _ => return Err(fault("replay-route-matches-checked-owner")),
        };
        let witness = match envelope.source() {
            EnvelopeSource::Witness(witness) => Some(witness),
            EnvelopeSource::ModelTrace => None,
            _ => return Err(fault("settlement-replay-source-is-trace")),
        };
        let stage_limits = bind_trace_limits(self.stage_limits, selected.limits, identity, owner, ctx, &mut wire_storage)?;
        let declared_domains = envelope
            .declared_domains()
            .iter()
            .map(|domain| domain.checked_copy(ctx.bounds(), ctx.builder()))
            .collect::<Result<_, _>>()
            .map_err(|stop| replay::stop_refusal(ctx, stop))?;
        if retained_clause.is_some_and(|claim| {
            fsl_replay_certificate_check::certificate::clock_selection::requires_checked_source_replay(selected, claim)
        }) {
            admit_documents(
                selected,
                &self.excluded_documents,
                owner,
                ctx,
                &mut wire_storage,
                None,
            )?;
            return Ok(PreparedTraceReplay::Retained {
                _wire_storage: Some(wire_storage),
                _declared_domains: declared_domains,
            });
        }
        let source = witness
            .cloned()
            .map_or(ReplaySource::ModelTrace, ReplaySource::Witness);
        let wire = ReplayRequestWire {
            package,
            dependencies,
            byte_provision,
            profile_selections: envelope.profile_selections().to_vec(),
            replay_target: if model {
                RequestTargetWire::default()
            } else {
                self.target
            },
            source: std::sync::Arc::new(source),
            invocation: if model { None } else { self.invocation.clone() },
            observation: if model { None } else { self.observation },
            source_invocation: if model { None } else { self.invocation },
            certificate: None,
            obligation_identity: envelope.obligation_identity(),
            backend: envelope.backend().as_str().to_owned(),
            state_environment: StateEnvironment::new(Vec::new()),
            value_limits: envelope.run_limits(),
            stage_limits,
            supplied_limits: None,
            object_environment: None,
            declared_domains,
            documents: documents(selected, &self.excluded_documents, owner, ctx, &mut wire_storage)?,
        };
        Ok(PreparedTraceReplay::Wire {
            wire: Box::new(wire),
            supply,
            emission_selections,
            storage: wire_storage,
        })
    }

    /// Execute the selected model item's actual counterexample independently.
    #[implements("FR-1051-AC-42", "FR-1051-AC-43")]
    pub fn model(
        self,
        selection: ModelTraceReplaySelection<'_, '_, '_, '_>,
        payload: &TemporalCounterexample,
        stutter: bool,
        owner: &mut OutputAdmission,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        if stutter {
            fsl_replay_certificate_check::certificate::clock_selection::validate_stutter_reading(
                &selection.selected.subject,
                selection.selected.item,
                selection.reading.is_some(),
                ctx,
            )?;
        }
        self.model_bound(
            BoundSelection {
                subject: &selection.selected.subject,
                item: selection.selected.item,
                temporal_clock_selections: selection.selected.temporal_clock_selections,
                identity: selection.identity,
                clocks: selection.clocks,
                reading: selection.reading,
            },
            payload,
            stutter,
            false,
            owner,
            ctx,
        )
    }

    /// Execute a zone witness under the same native item and timed reading
    /// used for the stored certificate check.
    #[implements("FR-1051-AC-42", "FR-1051-AC-43")]
    pub fn zone(
        self,
        selected: &fsl_replay_certificate_check::certificate::zone_certificate::ZoneCertificateRequest<'_>,
        clocks: &fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection,
        exploration: fsl_eval::simulation::ExplorationLimits,
        payload: &TemporalCounterexample,
        owner: &mut OutputAdmission,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        use fsl_replay_certificate_check::certificate::zone_certificate::CertifiedItem;
        let timed = TimedReplay {
            model: selected.model.to_owned(),
            max_clocks: selected.max_clocks,
            exploration,
            digital: false,
        };
        let (item, time_lock) = match &selected.item {
            CertifiedItem::Clause { claim } => (CheckItem::Clause { claim }, false),
            CertifiedItem::DeadlockFreedom => (CheckItem::DeadlockFreedom, false),
            CertifiedItem::TimeLockFreedom => (CheckItem::DeadlockFreedom, true),
            _ => return Err(fault("zone-model-replay-item")),
        };
        self.model_bound(
            BoundSelection {
                subject: &selected.subject,
                item,
                temporal_clock_selections: match clocks { fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection::RetainedNative => &[], fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection::Configured(rows) => rows },
                identity: selected.identity,
                clocks,
                reading: Some(&timed),
            },
            payload,
            false,
            time_lock,
            owner,
            ctx,
        )
    }

    #[implements("FR-1051-AC-43")]
    fn model_bound(
        self,
        selection: BoundSelection<'_, '_>,
        payload: &TemporalCounterexample,
        stutter: bool,
        time_lock: bool,
        owner: &mut OutputAdmission,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        let identity = selection.identity;
        let (clocks, reading) = (selection.clocks, selection.reading);
        let selected = &selection;
        let (envelope, target) = self.envelope(payload, ctx)?;
        bind_item(selected.item, &envelope)?;
        if time_lock {
            if !matches!(payload.kind, fsl_replay_base::model_check::counterexample::CounterexampleKind::TimeLock
                | fsl_replay_base::model_check::counterexample::CounterexampleKind::UndefinedEvaluation(_)) {
                return Err(ReplayRefusal::Request(fsl_replay_base::request::ReplayRequestRefusal::AdmissionMismatch));
            }
        } else {
            bind_kind(selected.item, &payload.kind)?;
        }
        fsl_replay_certificate_check::certificate::clock_selection::validate_settlement_clocks(
            selected.subject,
            selected.item,
            selected.temporal_clock_selections,
            clocks,
            ctx,
        )?;
        let limits = self.limits;
        let terminals = self.terminals.clone();
        let retained = match (selected.item, reading) {
            (CheckItem::Clause { claim }, None) => Some(claim),
            _ => None,
        };
        let result = match self.prepare(
            TraceWireSubject {
                selected: selected.subject,
                identity,
                envelope: &envelope,
                model: target.is_some(),
                retained_clause: retained,
            },
            selected.item,
            selected.temporal_clock_selections,
            clocks,
            owner,
            ctx,
        )? {
            PreparedTraceReplay::Retained {
                _wire_storage,
                _declared_domains,
            } => replay::replay_checked_source_model_trace(
                selected.subject,
                &envelope,
                stutter,
                identity,
                ctx,
            )?,
            PreparedTraceReplay::Wire {
                wire,
                supply,
                emission_selections,
                storage: _wire_storage,
            } => {
                let subject = ModelTraceSubject {
                    initial: selected.subject.binding.initial.clone(),
                    universes: selected.subject.binding.universes.clone(),
                    expansion: selected.subject.limits.expansion,
                    timed: reading.cloned(),
                    stutter_closure: stutter,
                };
                let wire = *wire;
                match (supply, target) {
                    (None, Some(target)) => crate::source_replay::replay_model_subject(
                        wire,
                        selected.subject.binding.packages,
                        replay::ModelSubjectReplayEvidence {
                            target,
                            subject: &subject,
                            envelope: &envelope,
                        },
                        selected.subject.reference_budget.clone(),
                        limits,
                        ctx.bounds().cancel(),
                    ),
                    (None, None) => {
                        crate::source_replay::replay_model_trace_with_temporal_selections(
                            wire,
                            selected.subject.binding.packages,
                            ModelTraceEvidence {
                                subject: &subject,
                                envelope: &envelope,
                            },
                            selected.subject.reference_budget.clone(),
                            &emission_selections,
                            limits,
                            ctx.bounds().cancel(),
                        )
                    }
                    (Some(supply), Some(target)) => replay::replay_model_subject_from_package(
                        fsl_replay_certificate_check::model_check::replay::ReplayRequestInput {
                            wire,
                            packages: selected.subject.binding.packages,
                        },
                        target,
                        supply,
                        &subject,
                        &envelope,
                        fsl_replay_certificate_check::model_check::replay::ReplayControls {
                            reference_budget: selected.subject.reference_budget.clone(),
                            replay_limits: limits,
                            ctx,
                        },
                    ),
                    (Some(supply), None) => replay::replay_model_trace_from_package(
                        fsl_replay_certificate_check::model_check::replay::ReplayRequestInput {
                            wire,
                            packages: selected.subject.binding.packages,
                        },
                        supply,
                        &subject,
                        &envelope,
                        fsl_replay_certificate_check::model_check::replay::ReplayControls {
                            reference_budget: selected.subject.reference_budget.clone(),
                            replay_limits: limits,
                            ctx,
                        },
                    ),
                }?
            }
        };
        if let Some(expected) = &terminals {
            if let Some(mismatch) = expected.mismatch(result.terminals()) {
                return Err(ReplayRefusal::ModelTrace(Box::new(
                    replay::ModelTraceRefusal::TerminalDeclaration(mismatch),
                )));
            }
        }
        Ok(result)
    }

    /// Re-execute protocol evidence against the same checked selection used
    /// by the proof check, with the original invocation cancellation handle.
    #[implements("FR-1051-AC-42", "FR-1051-AC-43")]
    pub fn protocol(
        self,
        selected: &ProtocolCertificateRequest<'_>,
        limits: &fsl_replay_base::limits::model_check_limits::ModelCheckLimits,
        clocks: &fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection,
        payload: &TemporalCounterexample<fsl_eval::simulation::protocol::ProtocolTransition>,
        owner: &mut OutputAdmission,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        let (envelope, target) = self.envelope(payload, ctx)?;
        bind_item(selected.item.as_ref(), &envelope)?;
        bind_kind(selected.item.as_ref(), &payload.kind)?;
        fsl_replay_certificate_check::certificate::clock_selection::validate_settlement_clocks(
            &selected.subject.model,
            selected.item.as_ref(),
            selected.temporal_clock_selections,
            clocks,
            ctx,
        )?;
        let native = &selected.subject;
        let subject = ProtocolTraceSubject {
            model: ModelTraceSubject {
                initial: native.model.binding.initial.clone(),
                universes: native.model.binding.universes.clone(),
                expansion: native.model.limits.expansion,
                timed: None,
                stutter_closure: false,
            },
            protocol: native.protocol.clone(),
            over: native.over.clone(),
            roles: native.roles.clone(),
            capacities: native.capacities.clone(),
            memory: native.memory.clone(),
            max_store_buffer: selected.max_store_buffer,
            max_messages: selected.max_messages,
            max_live_instances: selected.max_live_instances,
        };
        let replay_limits = self.limits;
        let terminals = self.terminals.clone();
        let PreparedTraceReplay::Wire {
            wire,
            supply,
            emission_selections,
            storage: _wire_storage,
        } = self.prepare(
            TraceWireSubject {
                selected: &native.model,
                identity: limits.identity,
                envelope: &envelope,
                model: target.is_some(),
                retained_clause: None,
            },
            selected.item.as_ref(),
            selected.temporal_clock_selections,
            clocks,
            owner,
            ctx,
        )?
        else {
            return Err(fault("protocol-replay-requires-package"));
        };
        let wire = *wire;
        let repeat = match selected.item.as_ref() {
            CheckItem::LoopInvariant { repeat } | CheckItem::LoopTermination { repeat } => {
                Some(repeat)
            }
            _ => None,
        };
        let protocol_occurrence = repeat
            .map(|repeat| {
                let node = match native.model.package {
                    SubjectPackage::Source { package, .. } => package
                        .checked()
                        .protocol_node_keys(&native.protocol)
                        .and_then(|keys| keys.clause())
                        .cloned(),
                    SubjectPackage::Package(owner) => owner
                        .input()
                        .protocol_definition(&native.protocol)
                        .and_then(|definition| match definition {
                            fsl_eval::simulation::model::ProtocolDefinition::Package(form) => {
                                Some(owner.package().node_key(
                                    form.protocol.clause(),
                                    ctx.bounds(),
                                    ctx.builder(),
                                ))
                            }
                            _ => None,
                        })
                        .transpose()
                        .map_err(|stop| replay::stop_refusal(ctx, stop))?
                        .flatten(),
                }
                .ok_or_else(|| fault("settlement-protocol-repeat-owner"))?;
                let (bounds, storage) = (ctx.bounds(), ctx.builder());
                let ordinal = u64::try_from(repeat.index())
                    .map_err(|_| fault("settlement-protocol-repeat-index"))?;
                let origin = filament_exact::Role::construct("repeat".to_owned(), bounds, storage)
                    .and_then(|role| {
                        Ok(filament_exact::Origin::construct(role, ordinal))
                    })
                    .map_err(|stop| replay::stop_refusal(ctx, stop))?;
                Ok::<_, ReplayRefusal>(OccurrenceKey::new(node, origin))
            })
            .transpose()?;
        let result = if let (Some(target), Some(occurrence)) = (&target, &protocol_occurrence) {
            match supply {
                None => {
                    crate::source_replay::replay_protocol_model_subject_with_temporal_selections(
                        wire,
                        crate::source_replay::ProtocolReplayEvidence {
                            packages: native.model.binding.packages,
                            subject: &subject,
                            envelope: &envelope,
                        },
                        crate::source_replay::ProtocolModelSubjectSelection {
                            target: target.clone(),
                            protocol_occurrence: occurrence,
                        },
                        native.model.reference_budget.clone(),
                        &emission_selections,
                        replay_limits,
                        ctx.bounds().cancel(),
                    )
                }
                Some(supply) => replay::replay_protocol_model_subject_from_package(
                    fsl_replay_certificate_check::model_check::replay::ReplayRequestInput {
                        wire,
                        packages: native.model.binding.packages,
                    },
                    target.clone(),
                    occurrence,
                    supply,
                    &subject,
                    &envelope,
                    fsl_replay_certificate_check::model_check::replay::ReplayControls {
                        reference_budget: native.model.reference_budget.clone(),
                        replay_limits,
                        ctx,
                    },
                ),
            }
        } else {
            match (supply, target) {
                (None, Some(target)) => {
                    crate::source_replay::replay_protocol_trace_from_model_subject(
                        wire,
                        crate::source_replay::ProtocolReplayEvidence {
                            packages: native.model.binding.packages,
                            subject: &subject,
                            envelope: &envelope,
                        },
                        target,
                        native.model.reference_budget.clone(),
                        replay_limits,
                        ctx.bounds().cancel(),
                    )
                }
                (None, None) => {
                    crate::source_replay::replay_protocol_trace_with_temporal_selections(
                        wire,
                        crate::source_replay::ProtocolReplayEvidence {
                            packages: native.model.binding.packages,
                            subject: &subject,
                            envelope: &envelope,
                        },
                        native.model.reference_budget.clone(),
                        &emission_selections,
                        replay_limits,
                        ctx.bounds().cancel(),
                    )
                }
                (Some(supply), Some(target)) => {
                    replay::replay_protocol_trace_from_model_subject_package(
                        fsl_replay_certificate_check::model_check::replay::ReplayRequestInput {
                            wire,
                            packages: native.model.binding.packages,
                        },
                        target,
                        supply,
                        &subject,
                        &envelope,
                        fsl_replay_certificate_check::model_check::replay::ReplayControls {
                            reference_budget: native.model.reference_budget.clone(),
                            replay_limits,
                            ctx,
                        },
                    )
                }
                (Some(supply), None) => replay::replay_protocol_trace_from_package(
                    fsl_replay_certificate_check::model_check::replay::ReplayRequestInput {
                        wire,
                        packages: native.model.binding.packages,
                    },
                    supply,
                    &subject,
                    &envelope,
                    fsl_replay_certificate_check::model_check::replay::ReplayControls {
                        reference_budget: native.model.reference_budget.clone(),
                        replay_limits,
                        ctx,
                    },
                ),
            }
        }?;
        if let Some(expected) = &terminals {
            if let Some(mismatch) = expected.mismatch(result.terminals()) {
                return Err(ReplayRefusal::ModelTrace(Box::new(
                    replay::ModelTraceRefusal::TerminalDeclaration(mismatch),
                )));
            }
        }
        Ok(result)
    }
}

/// Bind the same selected settings after acquisition, including retained routes.
/// Acquisition and clock refusals keep their existing precedence.
#[implements("FR-1051-AC-43")]
fn bind_trace_limits(
    stage: std::collections::BTreeMap<String, u64>,
    subject: fsl_eval::simulation::model::SubjectRunLimits,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    owner: &mut OutputAdmission,
    ctx: &EvalContext<'_>,
    storage: &mut filament_exact::StorageLease,
) -> Result<std::collections::BTreeMap<String, u64>, ReplayRefusal> {
    let mut stage = crate::graph_settlement_replay::bind_subject_limits(stage, subject, owner, ctx, storage)?;
    crate::graph_settlement_replay::bind_settings(
        &mut stage,
        &[(
            fsl_foundation::Setting::IdentityInputBytes.name(),
            identity.input_bytes,
        )],
        owner,
        ctx,
        storage,
    )?;
    Ok(stage)
}

#[implements("FR-1051-AC-43")]
fn bind_item<P: FamilyPayload>(
    item: CheckItem<'_>,
    envelope: &WitnessEnvelope<P>,
) -> Result<(), ReplayRefusal> {
    let expected = match item {
        CheckItem::Clause { claim } => Some(claim.clone()),
        CheckItem::Invariant { node, claim } => {
            Some(OccurrenceKey::new(node.clone(), claim.clone()))
        }
        _ => None,
    };
    if let Some(expected) = expected.filter(|claim| claim != envelope.occurrence_key()) {
        return Err(ReplayRefusal::ModelTrace(Box::new(
            replay::ModelTraceRefusal::ItemIdentity {
                clause_node: envelope.clause_node().clone(),
                occurrence_key: Box::new(envelope.occurrence_key().clone()),
                expected_node: expected.node().clone(),
                expected_key: Box::new(expected),
            },
        )));
    }
    Ok(())
}

#[implements("FR-1051-AC-43")]
fn bind_kind(
    item: CheckItem<'_>,
    kind: &fsl_replay_base::model_check::counterexample::CounterexampleKind,
) -> Result<(), ReplayRefusal> {
    use fsl_replay_base::model_check::counterexample::{
        CounterexampleKind as Kind, LoopProofObligation,
    };
    let agrees = match (item, kind) {
        (_, Kind::UndefinedEvaluation(_)) => true,
        (CheckItem::Clause { .. } | CheckItem::Invariant { .. }, Kind::Formula) => true,
        (CheckItem::DeadlockFreedom, Kind::Deadlock) | (CheckItem::RaceFreedom, Kind::Race(_)) => {
            true
        }
        (CheckItem::LoopInvariant { repeat }, Kind::LoopProof(proof)) => {
            proof.repeat == repeat.index() && proof.obligation == LoopProofObligation::Invariant
        }
        (CheckItem::LoopTermination { repeat }, Kind::LoopProof(proof)) => {
            proof.repeat == repeat.index() && proof.obligation == LoopProofObligation::Termination
        }
        _ => false,
    };
    if agrees {
        Ok(())
    } else {
        Err(ReplayRefusal::Request(
            fsl_replay_base::request::ReplayRequestRefusal::AdmissionMismatch,
        ))
    }
}

#[implements("FR-1051-AC-43")]
pub(crate) fn documents(
    selected: &CheckedSubject<'_>,
    excluded: &[DocumentRef],
    owner: &mut OutputAdmission,
    ctx: &EvalContext<'_>,
    storage: &mut filament_exact::StorageLease,
) -> Result<Vec<Vec<u8>>, ReplayRefusal> {
    let mut result = Vec::new();
    admit_documents(selected, excluded, owner, ctx, storage, Some(&mut result))?;
    Ok(result)
}

#[implements("FR-1051-AC-43")]
fn admit_documents(
    selected: &CheckedSubject<'_>,
    excluded: &[DocumentRef],
    owner: &mut OutputAdmission,
    ctx: &EvalContext<'_>,
    storage: &mut filament_exact::StorageLease,
    mut output: Option<&mut Vec<Vec<u8>>>,
) -> Result<(), ReplayRefusal> {
    for document in selected.binding.packages.values() {
        let measured = measure_replay_document(document.tree(), ctx.bounds(), |stop| {
            replay::stop_refusal(ctx, stop)
        })?;
        let initialized = admit_document(measured.byte_len(), owner, storage)?;
        if let Some(output) = &mut output {
            reserve_document_slot(output, initialized)?;
            output.push(measured.write()?);
        }
    }
    for (name, bytes) in selected.binding.snapshots {
        replay::poll_cancel(ctx)?;
        if excluded.contains(name) {
            continue;
        }
        let initialized = admit_document(bytes.len(), owner, storage)?;
        if let Some(output) = &mut output {
            reserve_document_slot(output, initialized)?;
            let mut retained = reserve_replay_document(bytes.len())?;
            retained.extend_from_slice(bytes);
            output.push(retained);
        }
    }
    Ok(())
}

#[implements("FR-1051-AC-43")]
fn admit_document(
    bytes: usize,
    owner: &mut OutputAdmission,
    storage: &mut filament_exact::StorageLease,
) -> Result<usize, ReplayRefusal> {
    owner
        .admit_projected_nodes(1)
        .map_err(ReplayRefusal::OutputAdmission)?;
    let initialized = bytes
        .checked_add(std::mem::size_of::<Vec<u8>>())
        .ok_or(ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
    reserve_wire_storage(storage, initialized)?;
    Ok(initialized)
}

fn reserve_document_slot(output: &mut Vec<Vec<u8>>, initialized: usize) -> Result<(), ReplayRefusal> {
    output.try_reserve_exact(1).map_err(|_| {
        ReplayRefusal::ReplayMaterializationHostAllocationFailed {
            requested: initialized,
        }
    })
}

fn reserve_replay_document(byte_len: usize) -> Result<Vec<u8>, ReplayRefusal> {
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(byte_len).map_err(|_| {
        ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested: byte_len }
    })?;
    Ok(bytes)
}

/// Measure one replay document under the caller's bounds before retaining it.
#[doc(hidden)]
#[implements("FR-1051-AC-43")]
pub fn measure_replay_document<'a>(
    value: &'a serde_json::Value,
    bounds: &filament_exact::Bounds,
    stop_refusal: impl FnOnce(filament_exact::Stop) -> ReplayRefusal,
) -> Result<MeasuredReplayDocument<'a>, ReplayRefusal> {
    let mut counter = ByteCount {
        bytes: 0,
        bounds,
        stop: None,
    };
    let measured = serde_json::to_writer(&mut counter, value);
    if let Some(stop) = counter.stop {
        return Err(stop_refusal(stop));
    }
    measured.map_err(|_| ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
    Ok(MeasuredReplayDocument {
        value,
        byte_len: counter.bytes,
    })
}

/// A replay document lent through measurement and post-admission writing.
#[doc(hidden)]
pub struct MeasuredReplayDocument<'a> {
    value: &'a serde_json::Value,
    byte_len: usize,
}

impl MeasuredReplayDocument<'_> {
    /// The exact JSON byte length to admit before writing.
    #[must_use]
    pub fn byte_len(&self) -> usize {
        self.byte_len
    }

    /// Write the measured JSON value after the caller admits its byte length.
    #[implements("FR-1051-AC-43")]
    pub fn write(self) -> Result<Vec<u8>, ReplayRefusal> {
        let mut bytes = reserve_replay_document(self.byte_len)?;
        serde_json::to_writer(&mut bytes, self.value).expect("JSON writes to its admitted buffer");
        Ok(bytes)
    }
}

pub(crate) fn reserve_wire_storage(
    storage: &mut filament_exact::StorageLease,
    bytes: usize,
) -> Result<(), ReplayRefusal> {
    let needed = storage.bytes()
        .checked_add(filament_exact::length_amount(bytes))
        .ok_or(ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
    storage.resize(needed).map_err(ReplayRefusal::ValueMaterialization)
}

struct ByteCount<'a> {
    bytes: usize,
    bounds: &'a filament_exact::Bounds,
    stop: Option<filament_exact::Stop>,
}
impl std::io::Write for ByteCount<'_> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        if let Err(stop) = self.bounds.poll() {
            self.stop = Some(stop);
            return Err(std::io::Error::other("replay document sizing stopped"));
        }
        self.bytes = self
            .bytes
            .checked_add(bytes.len())
            .ok_or_else(|| std::io::Error::other("JSON byte count overflow"))?;
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}
