// SPDX-License-Identifier: AGPL-3.0-or-later
#![allow(
    dead_code,
    reason = "shared weak-memory fixture APIs are consumed by separate integration binaries"
)]
//! FR-219, FR-220, FR-221, FR-225, FR-227 and FR-229 (TC-664, TC-665,
//! TC-666, TC-670, TC-672, TC-674): request memory selection, EN-1's
//! access classification and pre-check, and `ProtocolSystem<Tso>` over
//! ADR-025 §10's store buffering (`crate::litmus`).
//!
//! State counts follow ADR-025 §10's convention: states inside the
//! `parallel` (some branch thread live) and joined states (the root at
//! `finish`). The protocol system also has the state before the fork and
//! the states after `finish`, which §10's table does not count.

use std::collections::BTreeSet;

use fsl_analyze::model_check::{check_protocol, ProtocolCheckRequest, SubjectContext};
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters, ProtocolSubject};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};

use filament_checked::model::protocol::AccessClass;
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::Cancel;
use fsl_eval::context::EvalContext;
use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::protocol::{
    classify_accesses, InstanceAccess, MemoryModel, MemorySelection, ProtocolRefusal,
    ProtocolSystem, ProtocolTransition, RestKind, ThreadPath, WeakAccesses,
};
use fsl_eval::simulation::Location;
use fsl_eval::temporal::AtomReading;
use fsl_package::CheckedPackage;
use fsl_replay::{
    settle_protocol_check, ModelCheckItem, ModelCheckLimits, ModelCheckOutcome, ModelCheckRecord,
    ModelTraceReplayResult, ModelTraceSubject, ProtocolTraceSubject, ReplayLimits, ReplayRefusal,
    TemporalCounterexample,
};
use fsl_route::model_request::ModelRequest;

type ScopedDiagnosticRecord = (
    fsl_analyze::analyze::AnalyzeRecord<
        fsl_replay::TerminalRecord<
            fsl_eval::simulation::protocol::OwnedDiagnosticStream<fsl_replay::DiagnosticWhere>,
        >,
    >,
    Option<Result<fsl_replay::OutcomeItem, fsl_replay::OutcomeItemError>>,
    Option<fsl_replay::RecordedDiagnosticStream>,
    Option<Result<fsl_replay::DiagnosticStreamReservation, fsl_foundation::budget::BudgetStop>>,
);

use crate::fill::Reached;
use crate::litmus::{
    attempt, core, document, field, key, package, protocol_profiled_package, sb_unit,
    unit_text_with, Documents, PROTOCOL_PROFILE,
};
use crate::model_settle_support::{envelope_at, request};
use crate::route::TestRoot;

/// The request entry selecting `model` for `parallel`.
pub(crate) fn select(parallel: &str, model: MemoryModelName) -> MemorySelection {
    MemorySelection {
        parallel: parallel.to_owned(),
        model,
    }
}

/// One unit, its documents and its checked package.
pub(crate) struct Case {
    pub(crate) body: String,
    pub(crate) documents: Documents,
    pub(crate) checked: CheckedPackage,
    temporal_clock_selections: Vec<fsl_package::TemporalClockSelection>,
    /// The letters of the unit's one claim.
    pub(crate) letters: &'static dyn ModelLetters,
    /// The cell `SB`'s `over` input is bound to, when not the core.
    over: Option<ModelInstance>,
    /// The further profile lines of the unit's header.
    pub(crate) profiles: &'static str,
}

impl Case {
    /// The real native Complete stream in an original terminal record. This
    /// fixture chooses an explicit diagnostic grant separate from verdict work.
    pub(crate) fn diagnostic_terminal<'s>(
        &'s self,
        mut subject: impl FnMut() -> ProtocolSubject<'s>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> (
        fsl_replay::TerminalRecord,
        fsl_foundation::budget::DiagnosticGrant,
        bool,
    ) {
        use fsl_eval::simulation::protocol::LoadBufferingDiagnostics;
        use fsl_foundation::budget::DiagnosticGrant;
        let certificate = fsl_analyze::model_check::protocol_certificate_request(
            subject(),
            &TestRoot::new().exec(),
            &self.temporal_clock_selections,
            ModelCheckItem::DeadlockFreedom,
            None,
            None,
            None,
            None,
        )
        .expect("the protocol certificate route remains bounded")
        .expect("the original source or strict Bare subject admits its certificate identity");
        let applicable = certificate
            .subject
            .memory
            .parallels()
            .iter()
            .any(|parallel| parallel.model == MemoryModelName::Ra);
        let cancel = Cancel::new();
        let grant = DiagnosticGrant {
            retained_bytes: 1_073_741_824,
            scalar_limits: filament_exact::ValueLimits {
                integer_bits: 1_048_576,
                decimal_digits: 1_048_576,
                scale_expansion: 1_048_576,
                text_input_bytes: 16_777_216,
                text_scalars: 16_777_216,
                normalized_scalars: 16_777_216,
                unit_edges: 1_048_576,
                value_occurrences: 16_777_216,
            },
            max_candidates: 1_000_000,
        };
        let owner = grant.budget(&cancel);
        let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
        let terminal = if applicable {
            let original = self.scoped_diagnostic_record(
                subject(),
                certificate,
                &cancel,
                &diagnostics,
                output_owner,
            );
            assert!(
                original.2.is_none(),
                "native verdict sibling never runs the legacy collector"
            );
            assert!(
                matches!(&original.1, Some(Ok(_))),
                "main outcome prepares before H"
            );
            let stream = original
                .0
                .terminal_holder()
                .and_then(|terminal| terminal.load_buffering_diagnostics())
                .expect("RA has a native diagnostic stream");
            assert!(
                stream.is_complete(),
                "incomplete native frontier, usage={:?}, budget_stop={:?}",
                stream.usage(),
                stream.budget_stop()
            );
            let (record, outcome, previous, reservation) = original;
            let native = fsl_analyze::analyze::try_project_native_protocol_record((
                record,
                outcome,
                previous,
                reservation,
            ))
            .unwrap_or_else(|_| panic!("actual native Complete cause phase"));
            let (record, outcome, previous, _unused_reservation) =
                fsl_analyze::analyze::try_record_native_protocol_record(native)
                    .unwrap_or_else(|_| panic!("same original inline/reserved output owner"));
            assert!(previous.is_none());
            assert!(matches!(outcome, Some(Ok(_))));
            let fsl_analyze::analyze::AnalysisSettlement::Terminal(terminal) = record.settlement
            else {
                panic!("these same supported SIX fixtures settle actual terminals");
            };
            terminal
        } else {
            let mut finalizer = DiagnosticFinalizer {
                certificate: &certificate,
                diagnostics: &diagnostics,
                output_owner,
            };
            fsl_analyze::model_check::check_protocol_finalizing_published(
                ProtocolCheckRequest {
                    fingerprint: None,
                    spill_memory_ceiling_bytes: None,
                    workers: 1,
                    temporal_clock_selections: &self.temporal_clock_selections,
                    subject: subject(),
                    item: ModelCheckItem::DeadlockFreedom,
                    constraint: None,
                    max_depth: Some(0),
                    max_store_buffer: None,
                    max_messages: None,
                    max_live_instances: None,
                    limits: ModelCheckLimits::default(),
                    ignore_memory_constraints: false,
                },
                None,
                &mut finalizer,
                &mut TestRoot::with_cancel(&cancel).exec(),
            )
            .expect("the actual original checker retains a protocol system for this fixture")
        };
        (terminal, grant, applicable)
    }

    /// SAME original case and original native ProtocolItem/checker, through
    /// the actual Analyze scoped settlement. No reconstructed model/context.
    pub(crate) fn scoped_diagnostic_record<'s>(
        &'s self,
        subject: ProtocolSubject<'s>,
        certificate: fsl_replay::ProtocolCertificateRequest<'s>,
        cancel: &Cancel,
        diagnostics: &fsl_eval::simulation::protocol::LoadBufferingDiagnostics<'_>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> ScopedDiagnosticRecord {
        let engine = fsl_analyze::analyze::Engine::model_check().expect("actual EN-1 registry");
        fsl_analyze::analyze::settle_protocol_item_retaining_native(
            fsl_analyze::analyze::ProtocolItem {
                clocks: fsl_replay::SettlementClockSelection::Configured(
                    self.temporal_clock_selections.clone(),
                ),
                request: ProtocolCheckRequest {
                    fingerprint: None,
                    spill_memory_ceiling_bytes: None,
                    workers: 1,
                    temporal_clock_selections: &self.temporal_clock_selections,
                    subject,
                    item: ModelCheckItem::DeadlockFreedom,
                    constraint: None,
                    max_depth: Some(0),
                    max_store_buffer: None,
                    max_messages: None,
                    max_live_instances: None,
                    limits: ModelCheckLimits::default(),
                    ignore_memory_constraints: false,
                },
                evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
                certificate: Some(certificate),
                replay: Some(Err(ReplayRefusal::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "test",
                        "depth-zero-replay-not-demanded",
                    ),
                ))),
                engines: fsl_analyze::analyze::EngineBounds::default(),
                value: crate::route::value_limits(),
            },
            fsl_analyze::analyze::ProtocolSettlementInputs {
                constraint: None,
                reductions: &fsl_route::reductions::Reductions::default(),
                owner: output_owner,
                cancel,
            },
            (
                fsl_foundation::RequestIndex::new(0),
                filament_checked::model::capability::Capability::TemporalSatisfaction,
                &engine,
                None,
            ),
            diagnostics,
            filament_semantic_value::identity_limits::IdentityLimits {
                input_bytes: filament_semantic_value::identity_limits::DEFAULT_IDENTITY_INPUT_BYTES,
            },
        )
        .expect("the declared parent request admits native protocol settlement")
    }

    pub(crate) fn new(body: &str) -> Self {
        Self::with_letters(body, &NoBothZero)
    }

    /// [`Self::new`] over the three cells `x`, `y` and `z`.
    pub(crate) fn with_three_cells(body: &str) -> Self {
        let mut case = Self::new(body);
        case.documents = Documents::with_cells(&["x", "y", "z"]);
        case
    }

    /// The unit with `body`, its claim's atom read by `letters`.
    pub(crate) fn with_letters(body: &str, letters: &'static dyn ModelLetters) -> Self {
        let checked = package(body);
        let temporal_clock_selections = crate::fill::tcb_01_event_position_selection(&checked);
        Self {
            body: body.to_owned(),
            documents: Documents::new(),
            checked,
            temporal_clock_selections,
            letters,
            over: None,
            profiles: "",
        }
    }

    /// The unit `body` over the already `checked` package, `SB` over the
    /// object `object` of `population`.
    pub(crate) fn over_checked(
        body: &str,
        checked: CheckedPackage,
        population: &str,
        object: &str,
    ) -> Self {
        let temporal_clock_selections = crate::fill::tcb_01_event_position_selection(&checked);
        Self {
            body: body.to_owned(),
            documents: Documents::new(),
            checked,
            temporal_clock_selections,
            letters: &NoBothZero,
            over: Some(ModelInstance {
                population: key(population),
                key: object.to_owned(),
            }),
            profiles: "",
        }
    }

    /// [`Self::with_letters`] with the protocol profile alias retained as a
    /// declaration but removed from the selected profiles, for FR-368's
    /// no-protocol-profile route case.
    pub(crate) fn without_protocol_profile(body: &str, letters: &'static dyn ModelLetters) -> Self {
        let checked = crate::litmus::package_without_protocol_profile_selection(body);
        let temporal_clock_selections = crate::fill::tcb_01_event_position_selection(&checked);
        Self {
            body: body.to_owned(),
            documents: Documents::new(),
            checked,
            temporal_clock_selections,
            letters,
            over: None,
            profiles: "",
        }
    }

    /// [`Self::with_letters`] with the protocol profile selected, so `SB`'s
    /// clause has its node.
    pub(crate) fn protocol_profiled(body: &str, letters: &'static dyn ModelLetters) -> Self {
        let mut case = Self::with_letters(body, letters);
        case.checked = protocol_profiled_package(body);
        case.temporal_clock_selections =
            crate::fill::tcb_01_event_position_selection(&case.checked);
        case.profiles = PROTOCOL_PROFILE;
        case
    }

    /// The unit with `body`, `SB` over the object `object` of `population`;
    /// `spare` adds the `Spare` object `z` to the universe.
    pub(crate) fn over_object(body: &str, population: &str, object: &str, spare: bool) -> Self {
        Self {
            documents: if spare {
                Documents::with_spare_cell()
            } else {
                Documents::new()
            },
            over: Some(ModelInstance {
                population: key(population),
                key: object.to_owned(),
            }),
            ..Self::new(body)
        }
    }

    /// The unit with `body`, `SB` over one of `x`, `y` or `z` in the cells
    /// population.
    pub(crate) fn over_cells(body: &str, object: &str) -> Self {
        let mut case = Self::over_object(body, "cells", object, false);
        case.documents = Documents::with_cells(&["x", "y", "z"]);
        case
    }

    /// The unit's checked package.
    pub(crate) fn checked(&self) -> &CheckedPackage {
        &self.checked
    }

    pub(crate) fn temporal_clock_selections(&self) -> &[fsl_package::TemporalClockSelection] {
        &self.temporal_clock_selections
    }

    /// The original fixture transport for an authored claim or derived race item.
    pub(crate) fn replay_data(&self, race: bool) -> fsl_replay::TraceReplayData<'static> {
        let (node, occurrence) = if race {
            crate::model_settle_support::protocol_anchor(&self.checked, "SB")
        } else {
            let node = &self.checked.checked().temporal_clauses()[0];
            (
                node.identity().clone(),
                OccurrenceKey::new(node.identity().clone(), node.claim().clone()),
            )
        };
        crate::model_settle_support::source_trace_data(
            &self.checked,
            unit_text_with(self.profiles, &self.body).as_bytes(),
            node,
            occurrence,
            &self.temporal_clock_selections,
        )
    }

    pub(crate) fn subject(&self, selection: &[MemorySelection]) -> ProtocolSubject<'_> {
        let mut subject = self.documents.subject(&self.checked, "SB", selection);
        if let Some(over) = &self.over {
            subject.over = over.clone();
        }
        subject
    }

    /// The applications selected by the operation contracts of `SB`.
    pub(crate) fn accesses(&self, selection: &[MemorySelection]) -> WeakAccesses {
        let subject = self.subject(selection);
        let root = TestRoot::new();
        let mut exec = root.exec();
        let model = ModelSystem::new(subject.model.simulation.clone(), &mut exec).expect("admits");
        let protocol = self.checked.checked().protocol("SB").expect("SB");
        classify_accesses(
            &model,
            protocol,
            &subject.memory,
            &subject.over,
            &subject.capacities,
            fsl_eval::simulation::protocol::ClassificationMode::Contracted,
            &mut exec,
        )
        .expect("classifies")
    }

    /// The obligation identity of the deadlock-freedom item over `SB`
    /// under `selection`, written from the subject and the clause alone.
    pub(crate) fn obligation(
        &self,
        selection: &[MemorySelection],
    ) -> impl std::fmt::Debug + PartialEq {
        let [clause] = self.checked.checked().temporal_clauses() else {
            panic!("one declared clause");
        };
        let subject = self.subject(selection);
        let context = SubjectContext::new(&subject.model, &TestRoot::new().exec()).expect("the package emits");
        let mut written = ModelRequest::new();
        let index = context
            .author_clause(&mut written, clause)
            .expect("the clause has a record");
        crate::derived_request_support::model_obligation(
            written.obligation(index).expect("an obligation"),
            &subject.model,
        )
    }

    /// The concrete protocol system of `SB` under `memory`: state keys keep
    /// every message ordinal and delivery identity (FR-205).
    pub(crate) fn concrete_system<M: MemoryModel>(
        &self,
        selection: &[MemorySelection],
        memory: M,
    ) -> Result<ProtocolSystem<'_, M>, ProtocolRefusal> {
        Self::concrete_build(&self.subject(selection), memory)
    }

    /// The protocol system of `SB` under `memory`, using the checker's cycle keys.
    pub(crate) fn system<M: MemoryModel>(
        &self,
        selection: &[MemorySelection],
        memory: M,
    ) -> Result<ProtocolSystem<'_, M>, ProtocolRefusal> {
        Self::build(&self.subject(selection), memory)
    }

    /// [`Self::subject`] with each expansion bound to `max_candidates`, and
    /// `absent` further `Cell` keys in the universe that the initial state
    /// does not hold.
    fn subject_within(
        &self,
        selection: &[MemorySelection],
        max_candidates: u64,
        absent: usize,
    ) -> ProtocolSubject<'_> {
        let mut subject = self.subject(selection);
        subject.model.simulation.limits.expansion.max_candidates = max_candidates;
        let cells = subject
            .model
            .simulation
            .universes
            .iter_mut()
            .find(|universe| universe.population == key("cells"))
            .expect("the cells universe");
        cells.keys.extend((0..absent).map(|n| format!("absent{n}")));
        subject
    }

    /// [`Self::system`] over [`Self::subject_within`].
    pub(crate) fn system_within<M: MemoryModel>(
        &self,
        selection: &[MemorySelection],
        memory: M,
        max_candidates: u64,
        absent: usize,
    ) -> Result<ProtocolSystem<'_, M>, ProtocolRefusal> {
        Self::build(
            &self.subject_within(selection, max_candidates, absent),
            memory,
        )
    }

    /// The deadlock-freedom item over [`Self::subject_within`], and its
    /// FR-127 record.
    pub(crate) fn deadlock_within(
        &self,
        selection: &[MemorySelection],
        max_candidates: u64,
        absent: usize,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
        observe: impl FnOnce(&ModelCheckOutcome<ProtocolTransition>),
    ) -> ModelCheckRecord<ProtocolTransition> {
        let outcome = check_protocol(
            ProtocolCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &self.temporal_clock_selections,
                subject: self.subject_within(selection, max_candidates, absent),
                item: ModelCheckItem::DeadlockFreedom,
                constraint: None,
                max_depth: None,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
                limits: ModelCheckLimits::default(),
                ignore_memory_constraints: false,
            },
            &mut TestRoot::new().exec(),
        )
        .expect("the protocol subject checks");
        observe(&outcome);
        let record = settle_protocol_check(
            outcome,
            fsl_replay::ProtocolSettlementRequest {
                limits: &ModelCheckLimits::default(),
                certificate: &fsl_analyze::model_check::protocol_certificate_request(
                    self.subject_within(selection, max_candidates, absent),
                    &TestRoot::new().exec(),
                    &self.temporal_clock_selections,
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("the protocol certificate route remains bounded")
                .expect("the protocol item names its package"),
                clocks: fsl_replay::SettlementClockSelection::Configured(
                    self.temporal_clock_selections.clone(),
                ),
                replay: Ok(self.replay_data(false)),
            },
            output_owner,
            &mut TestRoot::new().exec(),
        )
        .expect("the fixture native construction succeeds");
        record
    }

    fn concrete_build<'s, M: MemoryModel>(
        subject: &ProtocolSubject<'s>,
        memory: M,
    ) -> Result<ProtocolSystem<'s, M>, ProtocolRefusal> {
        let root = TestRoot::new();
        let mut exec = root.exec();
        let model = ModelSystem::new(subject.model.simulation.clone(), &mut exec).expect("admits");
        ProtocolSystem::new(model, subject, memory, &mut exec)
    }

    fn build<'s, M: MemoryModel>(
        subject: &ProtocolSubject<'s>,
        memory: M,
    ) -> Result<ProtocolSystem<'s, M>, ProtocolRefusal> {
        Self::concrete_build(subject, memory).map(|system| system.with_cycle_keys(BTreeSet::new()))
    }

    /// EN-1 over `SB` with `item`, the selection and the store buffer bound.
    pub(crate) fn check(
        &self,
        selection: &[MemorySelection],
        item: ModelCheckItem<'_>,
        max_store_buffer: Option<u64>,
    ) -> ModelCheckOutcome<ProtocolTransition> {
        self.check_bounded(selection, item, max_store_buffer, None, None)
    }

    /// [`Self::check`] under the optional message and instance bounds too.
    pub(crate) fn check_bounded(
        &self,
        selection: &[MemorySelection],
        item: ModelCheckItem<'_>,
        max_store_buffer: Option<u64>,
        max_messages: Option<u64>,
        max_live_instances: Option<u64>,
    ) -> ModelCheckOutcome<ProtocolTransition> {
        check_protocol(
            ProtocolCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &self.temporal_clock_selections,
                subject: self.subject(selection),
                item,
                constraint: None,
                max_depth: None,
                max_store_buffer,
                max_messages,
                max_live_instances,
                limits: ModelCheckLimits::default(),
                ignore_memory_constraints: false,
            },
            &mut TestRoot::new().exec(),
        )
        .expect("the protocol subject checks")
    }

    /// EN-1 over `SB`'s claim.
    pub(crate) fn claim(
        &self,
        selection: &[MemorySelection],
        max_store_buffer: Option<u64>,
    ) -> ModelCheckOutcome<ProtocolTransition> {
        let clause = self.checked.checked().temporal_clauses()[0].clause();
        self.check(
            selection,
            ModelCheckItem::Clause {
                clause,
                letters: self.letters,
            },
            max_store_buffer,
        )
    }

    /// FR-127's record of `outcome` over the claim (the deadlock-freedom
    /// item when `deadlock`), its counterexample replayed by FR-217.
    pub(crate) fn settle(
        &self,
        selection: &[MemorySelection],
        outcome: ModelCheckOutcome<ProtocolTransition>,
        deadlock: bool,
        max_store_buffer: Option<u64>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> ModelCheckRecord<ProtocolTransition> {
        self.settle_with_messages(
            selection,
            outcome,
            deadlock,
            max_store_buffer,
            None,
            output_owner,
        )
    }

    /// Settle a deadlock-freedom outcome and retain its original proof source
    /// for the same closure to be checked again under a different bound.
    pub(crate) fn settle_holding_source(
        &self,
        selection: &[MemorySelection],
        outcome: ModelCheckOutcome<ProtocolTransition>,
        max_store_buffer: Option<u64>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
        cancel: &Cancel,
    ) -> fsl_replay::SettledModelCheck<ProtocolTransition> {
        fsl_replay::settle_protocol_check_with_source(
            outcome,
            fsl_replay::ProtocolSettlementRequest {
                limits: &ModelCheckLimits::default(),
                certificate: &fsl_analyze::model_check::protocol_certificate_request(
                    self.subject(selection),
                    &TestRoot::new().exec(),
                    &self.temporal_clock_selections,
                    ModelCheckItem::DeadlockFreedom,
                    max_store_buffer,
                    None,
                    None,
                    None,
                )
                .expect("the protocol certificate route remains bounded")
                .expect("the protocol item names its package"),
                clocks: fsl_replay::SettlementClockSelection::Configured(
                    self.temporal_clock_selections.clone(),
                ),
                replay: Ok(self.replay_data(false)),
            },
            output_owner,
            &mut TestRoot::with_cancel(cancel).exec(),
        )
        .expect("the fixture native construction succeeds")
    }

    /// [`Self::settle`] over a subject whose protocol name is `protocol`.
    pub(crate) fn settle_naming(
        &self,
        selection: &[MemorySelection],
        outcome: ModelCheckOutcome<ProtocolTransition>,
        max_store_buffer: Option<u64>,
        protocol: &str,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> ModelCheckRecord<ProtocolTransition> {
        let mut subject = self.subject(selection);
        protocol.clone_into(&mut subject.protocol);
        settle_protocol_check(
            outcome,
            fsl_replay::ProtocolSettlementRequest {
                limits: &ModelCheckLimits::default(),
                certificate: &fsl_analyze::model_check::protocol_certificate_request(
                    subject,
                    &TestRoot::new().exec(),
                    &self.temporal_clock_selections,
                    ModelCheckItem::DeadlockFreedom,
                    max_store_buffer,
                    None,
                    None,
                    None,
                )
                .expect("the protocol certificate route remains bounded")
                .expect("the protocol item names its package"),
                clocks: fsl_replay::SettlementClockSelection::Configured(
                    self.temporal_clock_selections.clone(),
                ),
                replay: Ok(self.replay_data(false)),
            },
            output_owner,
            &mut TestRoot::new().exec(),
        )
        .expect("the fixture native construction succeeds")
    }

    pub(crate) fn settle_with_messages(
        &self,
        selection: &[MemorySelection],
        outcome: ModelCheckOutcome<ProtocolTransition>,
        deadlock: bool,
        max_store_buffer: Option<u64>,
        max_messages: Option<u64>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> ModelCheckRecord<ProtocolTransition> {
        let (item, clocks) = if deadlock {
            (
                ModelCheckItem::DeadlockFreedom,
                self.temporal_clock_selections.clone(),
            )
        } else {
            let node = &self.checked.checked().temporal_clauses()[0];
            let record = self.checked.checker_record();
            let facts = record
                .temporal_clause_facts_of(node)
                .expect("the fixture clause has source facts");
            // Package construction also uses the await clocks. Settlement
            // binds only the clock declared on the selected clause.
            let clocks = self
                .temporal_clock_selections
                .iter()
                .filter(|row| {
                    &row.source == record.source() && row.declaration_span == facts.span()
                })
                .cloned()
                .collect();
            (
                ModelCheckItem::Clause {
                    clause: node.clause(),
                    letters: self.letters,
                },
                clocks,
            )
        };
        settle_protocol_check(
            outcome,
            fsl_replay::ProtocolSettlementRequest {
                limits: &ModelCheckLimits::default(),
                certificate: &fsl_analyze::model_check::protocol_certificate_request(
                    self.subject(selection),
                    &TestRoot::new().exec(),
                    &self.temporal_clock_selections,
                    item,
                    max_store_buffer,
                    max_messages,
                    None,
                    None,
                )
                .expect("the protocol certificate route remains bounded")
                .expect("the protocol item names its package"),
                clocks: fsl_replay::SettlementClockSelection::Configured(clocks),
                replay: Ok(self.replay_data(false)),
            },
            output_owner,
            &mut TestRoot::new().exec(),
        )
        .expect("the fixture native construction succeeds")
    }

    /// FR-127's record of `outcome` over the race-freedom item (FR-224), its
    /// counterexample replayed by FR-217.
    pub(crate) fn settle_race(
        &self,
        selection: &[MemorySelection],
        outcome: ModelCheckOutcome<ProtocolTransition>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> ModelCheckRecord<ProtocolTransition> {
        settle_protocol_check(
            outcome,
            fsl_replay::ProtocolSettlementRequest {
                limits: &ModelCheckLimits::default(),
                certificate: &fsl_analyze::model_check::protocol_certificate_request(
                    self.subject(selection),
                    &TestRoot::new().exec(),
                    &self.temporal_clock_selections,
                    ModelCheckItem::RaceFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("the protocol certificate route remains bounded")
                .expect("the protocol item names its package"),
                clocks: fsl_replay::SettlementClockSelection::Configured(
                    self.temporal_clock_selections.clone(),
                ),
                replay: Ok(self.replay_data(true)),
            },
            output_owner,
            &mut TestRoot::new().exec(),
        )
        .expect("the fixture native construction succeeds")
    }

    /// FR-217's replay of `payload`, a counterexample to the race-freedom
    /// item, under `selection`'s resolved models.
    pub(crate) fn replay_race(
        &self,
        selection: &[MemorySelection],
        payload: TemporalCounterexample<ProtocolTransition>,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        let unit = unit_text_with(self.profiles, &self.body).into_bytes();
        let (node, occurrence) = crate::model_settle_support::protocol_anchor(&self.checked, "SB");
        let wire = request(
            &self.checked,
            &[],
            &document(),
            self.documents.snapshots.iter(),
            &unit,
        );
        crate::model_intake_support::replay_protocol_trace(
            wire,
            &self.trace_subject(selection),
            &envelope_at(payload, node, occurrence),
            None,
            ReplayLimits::default(),
        )
    }

    /// The subject FR-217's replay reads, its resolved models `selection`'s
    /// (FR-227 Inputs).
    pub(crate) fn trace_subject(&self, selection: &[MemorySelection]) -> ProtocolTraceSubject {
        let subject = self.subject(selection);
        ProtocolTraceSubject {
            model: ModelTraceSubject {
                timed: None,
                initial: vec![self.documents.initial.clone()],
                universes: self.documents.universes(),
                expansion: subject.model.simulation.limits.expansion,
                stutter_closure: false,
            },
            protocol: "SB".to_owned(),
            over: core(),
            roles: subject.roles.clone(),
            capacities: Vec::new(),
            memory: subject.memory.clone(),
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
        }
    }

    /// FR-217's replay of `payload`, a counterexample to the claim, with
    /// the subject's resolved models replaced by `selection`'s.
    pub(crate) fn replay(
        &self,
        selection: &[MemorySelection],
        payload: TemporalCounterexample<ProtocolTransition>,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        let unit = unit_text_with(self.profiles, &self.body).into_bytes();
        let node = &self.checked.checked().temporal_clauses()[0];
        let clause_node = node.identity().clone();
        let occurrence = OccurrenceKey::new(clause_node.clone(), node.claim().clone());
        let wire = request(
            &self.checked,
            &[],
            &document(),
            self.documents.snapshots.iter(),
            &unit,
        );
        crate::model_intake_support::replay_protocol_trace(
            wire,
            &self.trace_subject(selection),
            &envelope_at(payload, clause_node, occurrence),
            None,
            ReplayLimits::default(),
        )
    }
}

/// The claim's one atom, `not (k.r1 = 0 and k.r2 = 0)`, read from the
/// bound core's registers.
pub(crate) struct NoBothZero;

impl ModelLetters for NoBothZero {
    crate::units::unguarded!();

    fn reads(
        &self,
        _atom: FormulaNodeId,
        _ctx: &EvalContext<'_>,
    ) -> crate::units::Reads {
        crate::units::unread()
    }

    fn atom(
        &self,
        _atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        let both = field(state, "cores", &instance.key, "r1") == 0
            && field(state, "cores", &instance.key, "r2") == 0;
        Ok(if both {
            AtomReading::False
        } else {
            AtomReading::True
        })
    }
}

/// The branch thread `label` of `Both`'s first instance.
pub(crate) fn branch(label: &str) -> ThreadPath {
    ThreadPath::root(0).child("Both", label, 0)
}

/// ADR-025 §10's counts: states with a live branch thread, and states
/// whose root rests at `finish`.
pub(crate) fn counts<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    reached: &[Reached<M>],
) -> (usize, usize) {
    let mut inside = 0;
    let mut joined = 0;
    for state in reached {
        let threads = system.threads(&state.state).expect("threads");
        if threads.iter().any(|thread| !thread.path.steps.is_empty()) {
            inside += 1;
        } else if threads.iter().any(|thread| {
            thread.rest_point.kind == RestKind::Node
                && thread.rest_point.node.as_deref() == Some("Done")
        }) {
            joined += 1;
        }
    }
    (inside, joined)
}

/// The `(object key, field name)` of a location `accesses` has a cell for.
pub(crate) fn named(accesses: &WeakAccesses, location: &Location) -> (String, String) {
    let cell = accesses.cell(location).expect("a touched field has a cell");
    (cell.key.clone(), cell.name.clone())
}

/// The class of each instance of `node` and its shared location's name.
pub(crate) fn classes(accesses: &WeakAccesses, node: &str) -> Vec<(AccessClass, (String, String))> {
    accesses
        .attempt(node)
        .expect("a weak attempt")
        .instances
        .iter()
        .map(|instance| match &instance.access {
            InstanceAccess::Access {
                class,
                location: Some(location),
            } => (*class, named(accesses, location)),
            other => panic!("{node}: one shared location, got {other:?}"),
        })
        .collect()
}

/// The names of the locations `node`'s instances touch that are not
/// shared, field locations only.
pub(crate) fn local(accesses: &WeakAccesses, node: &str) -> BTreeSet<(String, String)> {
    accesses
        .attempt(node)
        .expect("a weak attempt")
        .instances
        .iter()
        .flat_map(|instance| instance.local.iter())
        .filter(|location| matches!(location, Location::Field { .. }))
        .map(|location| named(accesses, location))
        .collect()
}

pub(crate) fn name(key: &str, field: &str) -> (String, String) {
    (key.to_owned(), field.to_owned())
}

/// A `parallel` nested in `SB::Both`'s left branch.
pub(crate) fn nested_unit(inner: &str) -> String {
    let run = format!(
        "parallel Both {{ \
         branch left sequence L {{ {} parallel Inner {inner} {{ branch a sequence A {{ }} \
         branch b sequence B {{ }} }} join all [a, b]; {} }} \
         branch right sequence R {{ {} {} }} }} join all [left, right];",
        attempt("Sx", "w", "Cell::set", "release", "IsX, StoreOne"),
        attempt("Ly", "c", "Core::read1", "acquire", "ReadsY1, Read1"),
        attempt("Sy", "w", "Cell::set", "release", "IsY, StoreOne"),
        attempt("Lx", "c", "Core::read2", "acquire", "ReadsX2, Read2"),
    );
    sb_unit(&run)
}

/// A branch body of the attempts `attempts`, in a sequence `name`.
pub(crate) fn steps(name: &str, attempts: &[String]) -> String {
    format!("sequence {name} {{ {} }}", attempts.concat())
}

/// The store `node` of `value` (`StoreOne` or `StoreTwo`) to `cell`.
pub(crate) fn store(node: &str, cell: &str, value: &str) -> String {
    let select = if cell == "x" { "IsX" } else { "IsY" };
    attempt(
        node,
        "w",
        "Cell::set",
        "relaxed",
        &format!("{select}, {value}"),
    )
}

/// The `relaxed` load `node` of `cell` into register `n`.
pub(crate) fn load(node: &str, cell: &str, n: u8) -> String {
    load_ordered(node, cell, n, "relaxed")
}

/// The load `node` of `cell` into register `n` with `ordering` (empty for
/// none, as a local access must be).
pub(crate) fn load_ordered(node: &str, cell: &str, n: u8, ordering: &str) -> String {
    let select = if cell == "x" { "ReadsX" } else { "ReadsY" };
    attempt(
        node,
        "c",
        &format!("Core::read{n}"),
        ordering,
        &format!("{select}{n}, Read{n}"),
    )
}

/// Run the genuine original checker/finalizer and consume its SAME system for
/// native warnings. The explicit depth-zero semantic search establishes a real
/// bounded main record; it does not bound or supply the independent H frontier.
struct DiagnosticFinalizer<'borrow, 'subject> {
    certificate: &'borrow fsl_replay::ProtocolCertificateRequest<'subject>,
    diagnostics: &'borrow fsl_eval::simulation::protocol::LoadBufferingDiagnostics<'borrow>,
    output_owner: &'borrow mut fsl_foundation::budget::OutputAdmission,
}

#[derive(Debug)]
enum DiagnosticFinalizerError {
    Check(fsl_analyze::model_check::ModelCheckRefusal),
    Settlement(fsl_replay::ModelCheckSettlementError),
}

impl fsl_analyze::model_check::ProtocolFinalizer for DiagnosticFinalizer<'_, '_> {
    type Output = Result<fsl_replay::TerminalRecord, DiagnosticFinalizerError>;

    fn unprepared(
        &mut self,
        result: Result<
            ModelCheckOutcome<ProtocolTransition>,
            fsl_analyze::model_check::ModelCheckRefusal,
        >,
        _accounting: Option<
            &mut Result<
                fsl_replay::outcome::accounting::ItemAccounting,
                fsl_replay::outcome::accounting::AccountingError,
            >,
        >,
        _ctx: &mut EvalContext<'_>,
    ) -> Self::Output {
        match result {
            Err(original) => Err(DiagnosticFinalizerError::Check(original)),
            Ok(_) => panic!("this fixture requires the real retained protocol system"),
        }
    }

    fn model_prepared(
        &mut self,
        result: Result<
            ModelCheckOutcome<ProtocolTransition>,
            fsl_analyze::model_check::ModelCheckRefusal,
        >,
        model: ModelSystem<'_>,
        accounting: Option<
            &mut Result<
                fsl_replay::outcome::accounting::ItemAccounting,
                fsl_replay::outcome::accounting::AccountingError,
            >,
        >,
        ctx: &mut EvalContext<'_>,
    ) -> Self::Output {
        let output = self.unprepared(result, accounting, ctx);
        drop(model);
        output
    }

    fn prepared<M: MemoryModel>(
        &mut self,
        result: Result<
            ModelCheckOutcome<ProtocolTransition>,
            fsl_analyze::model_check::ModelCheckRefusal,
        >,
        system: ProtocolSystem<'_, M>,
        ctx: &mut EvalContext<'_>,
    ) -> Self::Output {
        use fsl_replay::{DiagnosticStreamReservation, DiagnosticWhere, RecordedDiagnosticStream};
        let outcome = result.map_err(DiagnosticFinalizerError::Check)?;
        let record = fsl_replay::settle_protocol_verdict_before_diagnostics(
            outcome,
            fsl_replay::ProtocolSettlementRequest {
                limits: &ModelCheckLimits::default(),
                certificate: self.certificate,
                clocks: fsl_replay::SettlementClockSelection::Configured(
                    self.certificate.temporal_clock_selections.to_vec(),
                ),
                replay: Err(ReplayRefusal::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "test",
                        "depth-zero-replay-not-demanded",
                    ),
                )),
            },
            self.output_owner,
            ctx,
        )
        .map_err(DiagnosticFinalizerError::Settlement)?;
        let terminal = fsl_replay::model_terminal(
            record,
            fsl_foundation::RequestIndex::new(0),
            fsl_foundation::BackendId::new("en-1"),
        )
        .expect("the original main record prepares before diagnostic work");
        let session = system.model().native_protocol_session_policy();
        let identity = filament_semantic_value::identity_limits::IdentityLimits {
            input_bytes: filament_semantic_value::identity_limits::DEFAULT_IDENTITY_INPUT_BYTES,
        };
        let applicable = self
            .certificate
            .subject
            .memory
            .parallels()
            .iter()
            .any(|parallel| parallel.model == MemoryModelName::Ra);
        let (produced, reservation) = self.diagnostics.produce_with_output(
            system,
            identity,
            session,
            &mut DiagnosticWhere::from_native_parts,
            &mut |owner| {
                if applicable {
                    DiagnosticStreamReservation::new(owner).map(Some)
                } else {
                    Ok(None)
                }
            },
        );
        let complete = produced
            .try_into_complete::<fsl_replay::RecordedDiagnosticCause>()
            .unwrap_or_else(|original| {
                panic!(
                    "incomplete native frontier, usage={:?}, budget_stop={:?}",
                    original.usage(),
                    original.budget_stop()
                )
            });
        if !applicable {
            let fsl_foundation::budget::DiagnosticWarningStream::Complete { warnings, .. } =
                complete
            else {
                panic!("try_into_complete returned only a genuine completion");
            };
            assert!(
                warnings.is_empty(),
                "the actual non-RA frontier emits no load-buffering pair"
            );
            assert!(reservation.flatten().is_none());
            return Ok(terminal);
        }
        let stream = match RecordedDiagnosticStream::from_inline(complete) {
            Ok(inline) => inline,
            Err(original) => reservation
                .flatten()
                .expect("the original producer reserved this non-inline output before work")
                .finish(original),
        };
        // This caller observes only the original terminal; move its stream once.
        let terminal = terminal.map_load_buffering_diagnostics(|previous| {
            assert!(previous.is_none());
            Some(stream)
        });
        Ok(terminal)
    }
}
