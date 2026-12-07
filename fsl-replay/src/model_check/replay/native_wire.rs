// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-237-AC-15 and FR-217-AC-11: replay of a counterexample document over
//! the checked item's own native subject.
//!
//! The document is not trusted for what it cannot say. A model undefined
//! evaluation's locus, the instance an `over_binding` names and every
//! protocol transition identity are not decodable from the wire, so each is
//! found on the native subject instead: the trace is re-established step by
//! step against the subject's own successors, written back with the writers
//! FR-286 uses, and refused at the first member that differs from the
//! supplied document. The settlement is then the typed executors', over the
//! trace the native subject established.

use super::*;
use crate::limits::CallerLimits;
use crate::model_check::counterexample::{ModelStep, StepSite};
use crate::outcome::{ProtocolCounterexampleWire, ProtocolWire};
use crate::ModelCounterexampleWire;
use filament_exact::{EffectiveId, ObjectReference};
use fsl_eval::simulation::protocol::ProtocolState;
use fsl_eval::simulation::StateKey;
use serde_json::Value as Json;

/// The checked item a gate replays over: its own checked package, the model
/// packages and snapshots the package was checked against, and the limits
/// the run read. Nothing is recompiled.
#[derive(Clone, Copy)]
pub struct CheckedItemSource<'a> {
    /// The checked source package.
    pub package: &'a CheckedPackage,
    /// The domain package bytes by the identity each declares.
    pub packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    /// The snapshot provision the subject's initial states are documents of.
    pub snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
    /// The resolved limits the run and the replay both read.
    pub limits: &'a CallerLimits,
}

impl<'a> CheckedItemSource<'a> {
    fn simulation(&self, subject: &ModelTraceSubject) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(self.package),
            packages: self.packages,
            normalization: self.limits.spine.model,
            snapshots: self.snapshots,
            initial: subject.initial.clone(),
            universes: subject.universes.clone(),
            observation: self.limits.observation,
            expansion: subject.expansion,
            meter: self.limits.accounting.0,
            emit: self.limits.spine.package.emit(),
        }
    }

    fn result(&self, settlement: ModelTraceSettlement) -> ModelTraceReplayResult {
        ModelTraceReplayResult {
            settlement,
            hints: Vec::new(),
            terminals: self.package.graph().terminal_keys(),
        }
    }
}

fn native(pointer: impl Into<String>) -> ReplayRefusal {
    refused(ModelTraceRefusal::NativeWire {
        pointer: pointer.into(),
    })
}

/// Canonical structural text for an effective declaration, streamed through
/// the caller's existing output reservation rather than materialized first.
fn encode_effective_id_text<S: filament_canonical::Sink + ?Sized>(
    effective: &EffectiveId,
    writer: &mut filament_canonical::Writer<'_, S>,
) -> Result<(), filament_canonical::Error> {
    writer.begin_array()?;
    for original in effective.owner_chain() {
        writer.begin_object()?;
        writer.name("node")?;
        writer.string(original.node())?;
        writer.name("package")?;
        writer.string(original.package())?;
        writer.end_object()?;
    }
    writer.end_array()
}

/// A post-state mismatch from typed replay is an invalid supplied wire value
/// at the member whose key failed to select a native successor.
#[implements("FR-237-AC-15")]
fn native_wire_refusal(refusal: ReplayRefusal) -> ReplayRefusal {
    match refusal {
        ReplayRefusal::ModelTrace(refusal) => match *refusal {
            ModelTraceRefusal::PostState { step, .. } => {
                native(format!("/prefix/{step}/post_state"))
            }
            other => ReplayRefusal::ModelTrace(Box::new(other)),
        },
        other => other,
    }
}

/// The JSON pointer of the first member at which `supplied` and `written`
/// differ.
fn first_difference(supplied: &Json, written: &Json) -> String {
    fn escape(name: &str) -> String {
        name.replace('~', "~0").replace('/', "~1")
    }
    fn walk(supplied: &Json, written: &Json, at: &mut String) -> bool {
        match (supplied, written) {
            (Json::Object(left), Json::Object(right)) => {
                let mut names: Vec<&String> = left.keys().chain(right.keys()).collect();
                names.sort();
                names.dedup();
                for name in names {
                    let length = at.len();
                    at.push('/');
                    at.push_str(&escape(name));
                    match (left.get(name), right.get(name)) {
                        (Some(left), Some(right)) => {
                            if walk(left, right, at) {
                                return true;
                            }
                        }
                        _ => return true,
                    }
                    at.truncate(length);
                }
                false
            }
            (Json::Array(left), Json::Array(right)) => {
                for (index, (left, right)) in left.iter().zip(right).enumerate() {
                    let length = at.len();
                    at.push_str(&format!("/{index}"));
                    if walk(left, right, at) {
                        return true;
                    }
                    at.truncate(length);
                }
                if left.len() != right.len() {
                    at.push_str(&format!("/{}", left.len().min(right.len())));
                    return true;
                }
                false
            }
            _ => supplied != written,
        }
    }
    let mut at = String::new();
    walk(supplied, written, &mut at);
    if at.is_empty() {
        "/".to_owned()
    } else {
        at
    }
}

/// FR-237-AC-15: replay a model-arm counterexample document over the checked
/// item's native model subject, as [`replay_model_trace`] replays the typed
/// payload.
///
/// `item` is the item's occurrence key: the claim of an authored clause, or
/// the generated anchor of a derived item. An `undefined-evaluation` locus is
/// found by the subject's own search of the replayed positions; an
/// `over_binding` is the claim instance whose typed reference the document
/// names. A document the subject does not write back as supplied refuses
/// [`ModelTraceRefusal::NativeWire`] at the first member that differs.
///
/// An undefined evaluation over a timed subject, and over a state constraint,
/// is not found here and refuses at `/kind`.
///
/// # Errors
///
/// [`ReplayRefusal`] as [`replay_model_trace`] refuses a model counterexample.
#[implements("FR-237-AC-15")]
#[implements("FSpec-FR-331-AC-87")]
pub fn replay_model_wire(
    source: &CheckedItemSource<'_>,
    subject: &ModelTraceSubject,
    wire: &ModelCounterexampleWire,
    item: &OccurrenceKey,
    cancel: &Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let package = source.package;
    let meter = source.limits.accounting.0;
    poll_cancel(cancel)?;
    refuse_model_alphabet_for_a_task_item(names_task_product_item(package, item))?;
    let mut payload = wire.counterexample().clone();
    let undefined = wire.undefined_claim().is_some();
    // A kind the wire does not type names its item by the claim it is over.
    let mut shell = payload.clone();
    if undefined {
        let authored = package
            .graph()
            .temporal_clauses()
            .iter()
            .any(|candidate| candidate.identity() == *item.node());
        if !authored {
            shell.kind = CounterexampleKind::Deadlock;
        }
    }
    let clause = resolve_item(
        item.node(),
        item,
        &shell,
        package,
        DerivedAnchors::Model,
        |clause| admit_replay_fairness(&payload.fairness, clause.fairness()),
    )?;
    let simulation = source.simulation(subject);
    let system = if resolved_deadlock(&shell, clause.is_none()) {
        ModelSystem::new_over_read_identities(simulation)
    } else {
        ModelSystem::new_with_cancel(simulation, cancel)
    }
    .map_err(ReplayRefusal::Admission)?;
    system.cancel_plan_with(cancel);
    poll_cancel(cancel)?;
    let evaluator_clause = clause.map(|clause| clause.evaluator_view());
    let letters = clause
        .map(|clause| own_clause_letters(&system, clause, item))
        .transpose()?;
    let formula = || {
        evaluator_clause
            .as_ref()
            .zip(letters.as_ref())
            .map(|(clause, letters)| FormulaReplay {
                clause,
                letters,
                meter,
            })
    };
    let original = (|| -> Result<ModelTraceReplayResult, ReplayRefusal> {
        let mut over = None;
        if let Some(written) = wire.over_binding() {
            let (Some(clause), true) = (clause, payload.over_binding.is_none()) else {
                return Err(native("/over_binding"));
            };
            let over_type = &clause.over().1;
            let ValueType::Reference(effective) = over_type else {
                return Err(native("/over_binding"));
            };
            let instances = claim_instances_for_replay(&system, over_type)?;
            let found = instances.as_slice().iter().find_map(|instance| {
                let reference = system.written_reference(effective.clone(), instance).ok()?;
                let typed = crate::outcome::binding_wire(Some(&reference)).ok()?;
                (typed == *written).then(|| (instance.clone(), reference))
            });
            let (instance, reference) = found.ok_or_else(|| native("/over_binding"))?;
            payload.over_binding = Some(instance);
            over = Some(reference);
        }
        if undefined {
            if subject.timed.is_some() {
                return Err(native("/kind"));
            }
            check_closure_stutters(&payload, subject.stutter_closure)?;
            let formula = formula();
            if let Some(formula) = &formula {
                admitted_over(&system, formula.clause, payload.over_binding.as_ref())?;
            }
            let Some((positions, _)) =
                replay_prefix(&system, &payload, &MODEL_STEPS).map_err(native_wire_refusal)?
            else {
                return Ok(source.result(no_value()));
            };
            if let Some(closure) = payload.closure_loop() {
                close_closure_loop(&system, &positions, closure)?;
            } else if let Some(lasso) = payload.lasso.as_ref() {
                close_loop(&system, &positions, lasso.clone())?;
            }
            let reads = match &formula {
                Some(formula) => match undefined_letter(&system, &payload, &positions, formula)? {
                    LetterRead::NoValue => return Ok(source.result(no_value())),
                    LetterRead::Settled(settlement) => return Ok(source.result(settlement)),
                    LetterRead::Read(first) => ItemReads::Authored(first),
                },
                None => ItemReads::Deadlock,
            };
            match first_undefined(&system, &system, &positions, &reads, None)? {
                FirstUndefined::Found(found) => {
                    payload.kind = CounterexampleKind::UndefinedEvaluation(found);
                }
                FirstUndefined::Settled(settlement) => return Ok(source.result(settlement)),
                FirstUndefined::None => {
                    return Ok(source.result(disagrees(Category::Success)));
                }
            }
        }
        let written =
            crate::outcome::write_temporal(&payload, over.as_ref(), Some(item), &derive(&payload))
                .map_err(|_| native("/"))?;
        if &written != wire.document() {
            return Err(native(first_difference(wire.document(), &written)));
        }
        let (settlement, hints) = match &subject.timed {
            Some(reading) => timed::settle(
                &timed::timed_subject(&system, &reading.model, reading.max_clocks)?,
                &payload,
                formula(),
                &reading.exploration,
                cancel,
            )
            .map_err(native_wire_refusal)?,
            None => settle(&system, &payload, formula(), subject.stutter_closure)
                .map_err(native_wire_refusal)?,
        };
        Ok(ModelTraceReplayResult {
            settlement,
            hints,
            terminals: package.graph().terminal_keys(),
        })
    })();
    finish_own_letters(letters.as_ref(), original)
}

/// What one protocol wire replay holds beside its system.
struct WireRun<'r> {
    wire: &'r ProtocolCounterexampleWire,
    subject: &'r ProtocolTraceSubject,
    clause: Option<&'r fsl_semantics::check::CheckedTemporalClause>,
    inputs: FairnessInputs,
    meter: ScalarLimits,
    item: &'r OccurrenceKey,
    over: ObjectReference,
}

/// The member that could not select a concrete native successor.
#[derive(Clone, Copy)]
enum ProtocolStepMismatch {
    Transition,
    SendRecord,
    PostState,
}

/// Match one raw step using the owner's wire writers, concrete key encoder
/// and comparison admission. The caller retains its own resource and refusal
/// policy; matching itself imports no state or transition from the document.
#[implements("FR-217-AC-11")]
#[allow(
    clippy::type_complexity,
    clippy::too_many_arguments,
    reason = "a native successor, its supplied-member mismatch, or the caller's typed refusal"
)]
fn matching_protocol_successor<M: MemoryModel, E, W>(
    step: &crate::ProtocolWireStep,
    successors: impl IntoIterator<Item = (ProtocolTransition, ProtocolState<M>)>,
    mut before_next: impl FnMut() -> Result<(), E>,
    mut transition_wire: impl FnMut(&ProtocolTransition) -> Result<Option<W>, E>,
    mut send_record_wire: impl FnMut(&ProtocolTransition) -> Result<Option<W>, E>,
    mut state_key: impl FnMut(&ProtocolState<M>) -> Result<StateKey, E>,
    mut same_value: impl FnMut(&W, &Json) -> Result<bool, E>,
    mut same_key: impl FnMut(&StateKey, &StateKey) -> Result<bool, E>,
) -> Result<Result<(ProtocolTransition, ProtocolState<M>, StateKey), ProtocolStepMismatch>, E> {
    let mut named_transition = false;
    let mut named_record = false;
    let mut successors = successors.into_iter();
    loop {
        before_next()?;
        let Some((transition, next)) = successors.next() else {
            break;
        };
        let Some(written) = transition_wire(&transition)? else {
            continue;
        };
        if !same_value(&written, step.transition())? {
            continue;
        }
        named_transition = true;
        let record = send_record_wire(&transition)?;
        let same_record = match (record.as_ref(), step.send_record()) {
            (None, None) => true,
            (Some(written), Some(supplied)) => same_value(written, supplied)?,
            _ => false,
        };
        if !same_record {
            continue;
        }
        named_record = true;
        let key = state_key(&next)?;
        if same_key(&key, step.post_state())? {
            return Ok(Ok((transition, next, key)));
        }
    }
    Ok(Err(if named_record {
        ProtocolStepMismatch::PostState
    } else if named_transition {
        ProtocolStepMismatch::SendRecord
    } else {
        ProtocolStepMismatch::Transition
    }))
}

impl WireRun<'_> {
    fn settle<M: MemoryModel>(
        &self,
        system: &ProtocolSystem<'_, M>,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        let payload = self.establish(system)?;
        ProtocolReplay {
            payload: &payload,
            inputs: self.inputs.clone(),
            clause: self.clause,
            claim: self.item,
            meter: self.meter,
        }
        .settle(system)
    }

    /// The typed counterexample the document names, found step by step among
    /// the system's own successors, and written back as the document.
    #[implements("FR-217-AC-11")]
    fn establish<M: MemoryModel>(
        &self,
        system: &ProtocolSystem<'_, M>,
    ) -> Result<TemporalCounterexample<ProtocolTransition>, ReplayRefusal> {
        use crate::shared_wire::{protocol_send_record_wire, protocol_transition_wire};
        let wire = self.wire;
        let initial = system
            .try_initial()
            .map_err(|error| refused(ModelTraceRefusal::Protocol(error.into())))?;
        let count = initial.len();
        let mut current = initial.into_iter().nth(wire.initial_state).ok_or_else(|| {
            refused(ModelTraceRefusal::InitialState {
                index: wire.initial_state,
                count,
            })
        })?;
        let mut prefix: Vec<ModelStep<ProtocolTransition>> = Vec::with_capacity(wire.steps.len());
        for step in &wire.steps {
            let expansion = match expand(system, &current)? {
                Ok(expansion) => expansion,
                Err(_) => return Err(native(&step.pointer)),
            };
            let matched = matching_protocol_successor(
                step,
                expansion.successors,
                || Ok(()),
                |transition| Ok(protocol_transition_wire(transition)),
                |transition| Ok(transition.send_record().and_then(protocol_send_record_wire)),
                |state| state_key_of(system, state),
                |left, right| Ok(left == right),
                |left, right| Ok(left == right),
            )?;
            let (transition, next, key) = match matched {
                Ok(matched) => matched,
                Err(mismatch) => {
                    let member = match mismatch {
                        ProtocolStepMismatch::PostState => "post_state",
                        ProtocolStepMismatch::Transition | ProtocolStepMismatch::SendRecord => {
                            "transition"
                        }
                    };
                    return Err(native(format!("{}/{member}", step.pointer)));
                }
            };
            prefix.push(ModelStep {
                transition,
                post_state: key,
                delay: None,
            });
            current = next;
        }
        let kind = match wire.kind {
            crate::outcome::ProtocolWireKind::Formula => CounterexampleKind::Formula,
            crate::outcome::ProtocolWireKind::Deadlock => CounterexampleKind::Deadlock,
        };
        let fairness = match self.clause {
            Some(clause) => fairness_set(
                system,
                &self.inputs,
                clause.evaluator_view().fairness(),
                clause.evaluator_view().protocol_fairness(),
            )
            .map_err(|error| match error {
                ProtocolFairnessError::UnknownOperation { name } => {
                    refused(ModelTraceRefusal::UnknownFairnessOperation { name })
                }
                ProtocolFairnessError::UnknownProtocolTarget { .. } => {
                    fault("s3-protocol-fairness-target-remains-resolved")
                }
                ProtocolFairnessError::Encoding(_) => fault("a-fairness-member-encodes"),
            })?,
            None => Vec::new(),
        };
        let blocked = if matches!(kind, CounterexampleKind::Deadlock) {
            let steps = prefix
                .iter()
                .map(|step| &step.transition)
                .collect::<Vec<_>>();
            system
                .blocked(&current, &steps)
                .map_err(|_| native("/blocked"))?
        } else {
            Vec::new()
        };
        let lasso = wire.looped.then(|| crate::Lasso {
            entry: if wire.terminal_stutter {
                prefix.len()
            } else {
                wire.stem
            },
            terminal_stutter: wire.terminal_stutter,
            terminal_stutter_delay: None,
        });
        let payload = TemporalCounterexample::<ProtocolTransition> {
            initial_state: wire.initial_state,
            prefix,
            over_binding: wire.bound.then(|| self.subject.over.clone()),
            fairness,
            kind,
            lasso,
            blocked,
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        };
        let subject = ProtocolWire {
            protocol: self.subject.protocol.clone(),
            over: self.over.clone(),
            roles: self
                .subject
                .roles
                .iter()
                .map(|binding| (binding.role.clone(), binding.model.clone()))
                .collect(),
            capacities: self
                .subject
                .capacities
                .iter()
                .map(|binding| (binding.name.clone(), binding.value))
                .collect(),
            max_live_instances: wire.subject().max_live_instances,
        };
        let written = crate::outcome::write_protocol_temporal(
            &payload,
            &subject,
            Some(self.item),
            &derive(&payload),
        )
        .map_err(|_| native("/"))?;
        if &written != wire.document() {
            return Err(native(first_difference(wire.document(), &written)));
        }
        Ok(payload)
    }
}

/// FR-217-AC-11: replay a protocol counterexample document over the checked
/// item's native protocol subject, as [`replay_protocol_trace`] replays the
/// typed payload.
///
/// A protocol transition identity is not decodable from the wire, so each step
/// is found among the subject's own successors by its written transition,
/// send record and post-state key. The fairness set, blocked threads and
/// `over` reference are the subject's own. The re-established trace is
/// written back with [`protocol_temporal_wire`](crate::protocol_temporal_wire)
/// under the caller's subject, and any member that differs from the supplied
/// document, the document's subject included, refuses
/// [`ModelTraceRefusal::NativeWire`] at its pointer.
///
/// # Errors
///
/// [`ReplayRefusal`] as [`replay_protocol_trace`] refuses a counterexample.
#[implements("FR-217-AC-11")]
pub fn replay_protocol_wire(
    source: &CheckedItemSource<'_>,
    subject: &ProtocolTraceSubject,
    wire: &ProtocolCounterexampleWire,
    item: &OccurrenceKey,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let package = source.package;
    let meter = source.limits.accounting.0;
    if wire
        .subject()
        .max_live_instances
        .is_some_and(|bound| bound != live_instance_bound(subject.max_live_instances))
    {
        return Err(native("/max_live_instances"));
    }
    let shell = TemporalCounterexample::<ProtocolTransition> {
        initial_state: wire.initial_state,
        prefix: Vec::new(),
        over_binding: None,
        fairness: Vec::new(),
        kind: match wire.kind {
            crate::outcome::ProtocolWireKind::Formula => CounterexampleKind::Formula,
            crate::outcome::ProtocolWireKind::Deadlock => CounterexampleKind::Deadlock,
        },
        lasso: None,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    let clause = resolve_item(
        item.node(),
        item,
        &shell,
        package,
        DerivedAnchors::Protocol(&subject.protocol),
        |_| Ok(()),
    )?;
    let simulation = source.simulation(&subject.model);
    let model = ModelSystem::new(simulation.clone()).map_err(ReplayRefusal::Admission)?;
    admit_protocol_capacities(&model, &simulation, subject)?;
    let over = fsl_eval::simulation::protocol::over_reference(
        simulation.clone(),
        &subject.protocol,
        &subject.over,
    )
    .ok_or_else(|| native("/subject/over"))?;
    let protocol_subject = ProtocolSubject {
        model: ModelSubject {
            simulation,
            proof_bounds: Vec::new(),
        },
        protocol: subject.protocol.clone(),
        over: subject.over.clone(),
        roles: subject.roles.clone(),
        capacities: subject.capacities.clone(),
        memory: subject.memory.clone(),
    };
    let built = |refusal| refused(ModelTraceRefusal::Protocol(refusal));
    let run = WireRun {
        wire,
        subject,
        clause,
        inputs: FairnessInputs::of(&protocol_subject),
        meter,
        item,
        over,
    };
    let live_instances = live_instance_bound(subject.max_live_instances);
    let settlement = match SubjectMemory::of(
        &subject.memory,
        subject.max_store_buffer,
        subject.max_messages,
    ) {
        SubjectMemory::Sc => run.settle(
            &ProtocolSystem::new_with_loop_proof(model, &protocol_subject, Sc, None)
                .map_err(built)?
                .with_max_live_instances(live_instances),
        )?,
        SubjectMemory::Tso(tso) => run.settle(
            &ProtocolSystem::new_with_loop_proof(model, &protocol_subject, tso, None)
                .map_err(built)?
                .with_max_live_instances(live_instances),
        )?,
        SubjectMemory::Ra(ra) => run.settle(
            &ProtocolSystem::new_with_loop_proof(model, &protocol_subject, ra, None)
                .map_err(built)?
                .with_max_live_instances(live_instances),
        )?,
    };
    Ok(settlement)
}

/// The checker's own derivation of the members a FR-364 document does not
/// copy from its counterexample, from the payload it established over its own
/// subject: `trace_position`, the written position of an undefined evaluation
/// past the closure stutters the document drops, and the state a
/// terminal-stutter step repeats. The writers only place these in the
/// document. A native-wire subject is a model or a protocol, whose formula
/// lasso is decided at its origin (position 0).
fn derive<T: fsl_eval::simulation::SubjectTransition>(
    payload: &TemporalCounterexample<T>,
) -> crate::outcome::Derived<'_> {
    let prefix = u64::try_from(payload.prefix.len()).ok();
    crate::outcome::Derived {
        terminal_state: payload.prefix.last().map(|last| &last.post_state),
        trace_position: match (&payload.kind, payload.lasso.as_ref()) {
            (CounterexampleKind::Deadlock | CounterexampleKind::TimeLock, _) => None,
            (CounterexampleKind::Formula, Some(_)) => Some(0),
            _ => prefix,
        },
        undefined_position: match &payload.kind {
            CounterexampleKind::UndefinedEvaluation(found) => {
                Some(written_position(payload, found.site.position))
            }
            _ => None,
        },
    }
}

/// The position of the lasso written without its closure stutters that the
/// engine's product `position` names: each dropped closure step that precedes
/// the position is one position fewer; the sole closure loop is written, so
/// it drops nothing.
fn written_position<T: fsl_eval::simulation::SubjectTransition>(
    payload: &TemporalCounterexample<T>,
    position: u64,
) -> u64 {
    let sole_loop = matches!(
        (payload.closure_stutters.as_slice(), payload.lasso.as_ref()),
        ([only], Some(lasso))
            if only.site == StepSite::Loop(0)
                && !lasso.terminal_stutter
                && lasso.entry == payload.prefix.len()
    );
    if sole_loop {
        return position;
    }
    let in_prefix = payload
        .closure_stutters
        .iter()
        .filter(|step| matches!(step.site, StepSite::Prefix(_)))
        .count();
    let loop_start = payload
        .lasso
        .as_ref()
        .map_or(0, |lasso| lasso.entry)
        .saturating_add(in_prefix);
    let dropped = payload
        .closure_stutters
        .iter()
        .filter(|step| {
            let product_step = match step.site {
                StepSite::Prefix(index) => index,
                StepSite::Loop(index) => loop_start.saturating_add(index),
            };
            u64::try_from(product_step).is_ok_and(|step| step < position)
        })
        .count();
    position.saturating_sub(u64::try_from(dropped).unwrap_or(u64::MAX))
}

/// The supplied member that failed to name the original native successor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeProtocolPrefixMember {
    /// Transition identity.
    Transition,
    /// Optional send record, including presence.
    SendRecord,
    /// Full concrete post-state identity.
    PostState,
}

/// A strict prefix could not be established over the original native owner.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum NativeProtocolPrefixRefusal {
    /// The genuine input carries no original ledger/identity policy.
    #[error("native prefix has no original reference budget")]
    MissingBudget,
    /// A nominally equal but different ledger is not the original owner.
    #[error("native prefix reference budget is foreign")]
    ForeignBudget,
    /// The supplied, actual-input and native-system identity policies differ.
    #[error("native prefix identity policy differs from its original owner")]
    IdentityPolicy {
        /// The supplied original operation's identity ceiling.
        expected: filament_semantic_value::identity_limits::IdentityLimits,
        /// The genuine input's actual ceiling.
        input: filament_semantic_value::identity_limits::IdentityLimits,
        /// The already constructed native system's actual ceiling.
        system: filament_semantic_value::identity_limits::IdentityLimits,
    },
    /// The system has no original request token attached.
    #[error("native prefix has no original cancellation handle")]
    MissingCancellation,
    /// A different request token cannot replace the original handle.
    #[error("native prefix cancellation handle is foreign")]
    ForeignCancellation,
    /// The exact original cancellation reason.
    #[error("native prefix cancelled: {0:?}")]
    Cancelled(filament_exact::CancelCause),
    /// The first native-join denial, with unchanged original limits/counters.
    #[error("native prefix original allowance exhausted: {denied:?}")]
    Budget {
        /// The full first attempted charge.
        denied: filament_contract_model::NativeJoinDeniedCharge,
        /// Previously admitted cumulative work/storage.
        consumed: filament_contract_model::NativeJoinCharge,
        /// Original configured limits, not a fresh remaining allowance.
        limits: filament_contract_model::NativeJoinCharge,
        /// Original non-owning first-denial location.
        locus: Option<filament_contract_model::NativeJoinLocus>,
    },
    /// The existing identity codec's typed refusal.
    #[error(transparent)]
    Key(fsl_eval::simulation::model::ModelKeyError),
    /// The existing engine's typed expansion refusal.
    #[error(transparent)]
    Expansion(fsl_eval::simulation::model::ModelKeyExpansionError),
    /// The numeric initial selector is outside the original lazy roots.
    #[error("native prefix initial selector {index} is unavailable")]
    Initial {
        /// Original raw selector, not an external workflow identity.
        index: usize,
    },
    /// A supplied wrapper could not match the original native successor.
    #[error("native prefix step {step} disagrees at {member:?}")]
    Mismatch {
        /// Original supplied prefix index.
        step: usize,
        /// Member whose native value could not be established.
        member: NativeProtocolPrefixMember,
    },
    /// An original method bound prevents completing the matching decision.
    #[error("native prefix step {step} is limited by the original engine")]
    Limited {
        /// Original supplied prefix index.
        step: usize,
        /// Original memory-bound cut.
        memory: bool,
        /// Original message-bound cut.
        messages: bool,
        /// Original live-instance-bound cut.
        instances: bool,
    },
    /// The original native reader already refused its physical storage.
    #[error("native prefix original read storage exhausted: {attempted}")]
    ReadStorage {
        /// First attempted byte charge, never a reconstructed remaining limit.
        attempted: u128,
        /// Original native-read consumed bytes.
        consumed: u64,
        /// Original native-read configured byte ceiling.
        limit: u64,
        /// Original non-owning first-denial location.
        locus: Option<filament_contract_model::NativeJoinLocus>,
    },
    /// The actual original ledger mutex is poisoned.
    #[error("native prefix original ledger is poisoned")]
    Poisoned,
    /// The original structural node codec's exact malformed/allocation cause.
    #[error(transparent)]
    NodeWire(fsl_foundation::node_wire::NodeWireError),
    /// The original canonical candidate-byte reader's exact cause and location.
    #[error(transparent)]
    JsonRead(filament_canonical::ReadError),
    /// An arbitrary numeric lexeme has no original owned token at this position.
    #[error("recording numeric token has no exact original owner at {pointer:?}")]
    NumberHintMismatch {
        /// Admitted RFC 6901 pointer within the candidate result document.
        pointer: String,
    },
    /// The original protocol wrapper's structural refusal, without native authority.
    #[error(transparent)]
    StepWire(#[from] crate::TemporalCounterexampleReadRefusal),
    /// A supported owner invariant failed without a supplied state to trust.
    #[error("native prefix owner fault: {0}")]
    Fault(&'static str),
}

impl From<fsl_eval::simulation::model::ModelKeyError> for NativeProtocolPrefixRefusal {
    fn from(error: fsl_eval::simulation::model::ModelKeyError) -> Self {
        Self::Key(error)
    }
}

/// Read-only checkpoints from a fully matched native prefix. This view has
/// no constructor, decoder, mutable state, registry or caller-supplied facts.
pub struct NativeProtocolPrefixView<'p, M: MemoryModel> {
    system: &'p ProtocolSystem<'p, M>,
    positions: &'p [Position<ProtocolState<M>>],
    transitions: &'p [ProtocolTransition],
    scope: &'p NativeProtocolPrefixScope<'p>,
}
impl<'p, M: MemoryModel> NativeProtocolPrefixView<'p, M> {
    /// Compare a genuine native codec value with an admitted typed value under
    /// this original scope. Codec equality supplies no independent provenance.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn supplied_value_matches<
        T: fsl_eval::simulation::protocol::ProtocolWireEncode + ?Sized,
    >(
        &self,
        actual: &T,
        supplied: &filament_exact::Value,
    ) -> Result<bool, NativeProtocolPrefixRefusal> {
        let actual = self.scope.native_wire_bytes(actual)?;
        let supplied = self.supplied_value_bytes(supplied)?;
        self.scope
            .work(actual.len().min(supplied.len()).saturating_add(1))?;
        Ok(actual == supplied)
    }

    /// Compare only an actual matched binder value. Genuine absence remains None.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn bound_supplied_value_matches(
        &self,
        step: usize,
        supplied: &filament_exact::Value,
    ) -> Result<Option<bool>, NativeProtocolPrefixRefusal> {
        self.scope.work(1)?;
        let Some(transition) = self.transitions.get(step) else {
            return Ok(None);
        };
        let Some(actual) = self.scope.remember(self.scope.key(
            self.system.recording_bound_record_bytes_with_budget(
                transition,
                self.scope.original.1,
                &mut NativeProtocolPrefixModelBudget(self.scope),
                self.scope.cancel,
            ),
        ))?
        else {
            return Ok(None);
        };
        let supplied = self.supplied_value_bytes(supplied)?;
        self.scope
            .work(actual.len().min(supplied.len()).saturating_add(1))?;
        Ok(Some(actual == supplied))
    }

    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    fn supplied_value_bytes(
        &self,
        supplied: &filament_exact::Value,
    ) -> Result<Vec<u8>, NativeProtocolPrefixRefusal> {
        self.scope.encoded(|writer| {
            self.scope
                .remember(self.scope.key(self.system.model().write_value_with_budget(
                    supplied,
                    self.scope.original.1,
                    &mut NativeProtocolPrefixModelBudget(self.scope),
                    self.scope.cancel,
                    writer,
                )))
                .map_err(|_| filament_canonical::Error::ReservationDenied { requested: 0 })
        })
    }

    /// Resolve a member through this original model's admitted populations and
    /// identities. Raw labels alone never construct a new identity.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn recording_reference(
        &self,
        population: &str,
        key: &str,
        declared: &filament_exact::EffectiveId,
    ) -> Result<Option<filament_exact::ObjectReference>, NativeProtocolPrefixRefusal> {
        self.scope.poll()?;
        self.scope.remember(
            self.scope
                .key(self.system.model().recording_reference_with_budget(
                    population,
                    key,
                    declared,
                    self.scope.original.1,
                    &mut NativeProtocolPrefixModelBudget(self.scope),
                    self.scope.cancel,
                )),
        )
    }

    /// Compare an actual matched binder record through the original native
    /// typing owner. None preserves genuine absence, including unread CEnd.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn bound_record_matches(
        &self,
        step: usize,
        supplied: &Json,
    ) -> Result<Option<bool>, NativeProtocolPrefixRefusal> {
        self.scope.work(1)?;
        let Some(transition) = self.transitions.get(step) else {
            return Ok(None);
        };
        let Some(native) = self
            .scope
            .key(self.system.recording_bound_record_bytes_with_budget(
                transition,
                self.scope.original.1,
                &mut NativeProtocolPrefixModelBudget(self.scope),
                self.scope.cancel,
            ))?
        else {
            return Ok(None);
        };
        let written = self
            .scope
            .key(crate::shared_wire::protocol_wire_from_native(
                &native,
                self.scope.original.1,
                &mut NativeProtocolPrefixModelBudget(self.scope),
                self.scope.cancel,
            ))?;
        self.scope.same_wire(&written, supplied).map(Some)
    }

    /// Admit directly owned JSON payload metadata on this same verified scope
    /// before its authentic owner moves it. This is not codec/occurrence proof.
    #[implements("FR-895-AC-54", "FR-895-AC-55", "FR-895-AC-57", "FR-895-AC-58")]
    pub fn admit_json_ownership(&self, value: &Json) -> Result<(), NativeProtocolPrefixRefusal> {
        self.scope
            .key(fsl_eval::simulation::model::admit_json_payload_ownership(
                value,
                &mut NativeProtocolPrefixModelBudget(self.scope),
                self.scope.cancel,
            ))
    }

    /// Admit original work before inspecting the next native entry.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn admit_work(&self, units: u128) -> Result<(), NativeProtocolPrefixRefusal> {
        self.scope
            .charge(filament_contract_model::NativeJoinChargeKind::Work, units)
    }
    /// Admit and reserve a retained vector's actual capacity before growth.
    #[implements("FR-895-AC-54", "FR-895-AC-57")]
    pub fn reserve_items<T>(
        &self,
        items: &mut Vec<T>,
        additional: usize,
    ) -> Result<(), NativeProtocolPrefixRefusal> {
        self.scope.work(1)?;
        self.scope.remember(self.scope.reserve(items, additional))
    }
    /// Admit logical ownership transfer, separate from already funded capacity.
    /// The caller supplies its authentic owner tariff, never a clone estimate.
    #[implements("FR-895-AC-54", "FR-895-AC-57")]
    pub fn admit_owned_storage(&self, units: u128) -> Result<(), NativeProtocolPrefixRefusal> {
        self.scope.charge(
            filament_contract_model::NativeJoinChargeKind::Storage,
            units,
        )
    }
    /// Project a borrowed checked node through its original shared codec and
    /// admitted JSON reader. Codec projection does not grant native authority.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn node_key_json(
        &self,
        node: &filament_exact::NodeKey,
    ) -> Result<Json, NativeProtocolPrefixRefusal> {
        self.scope.work(1)?;
        let bytes = self.scope.native_wire_bytes(node)?;
        self.scope
            .key(crate::reference_codec::written_native_json_with_budget(
                &bytes,
                &mut NativeProtocolPrefixModelBudget(self.scope),
                self.scope.cancel,
            ))
    }

    /// Compare a built-in codec value with the shared protocol wire spelling
    /// on this same original scope. This proves codec equality only: callers
    /// obtain occurrence authority separately from authenticated native views.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn wire_value_matches<T: fsl_eval::simulation::protocol::ProtocolWireEncode + ?Sized>(
        &self,
        value: &T,
        supplied: &Json,
    ) -> Result<bool, NativeProtocolPrefixRefusal> {
        self.scope.work(1)?;
        let native = self.scope.native_wire_bytes(value)?;
        let written = self
            .scope
            .key(crate::shared_wire::protocol_wire_from_native(
                &native,
                self.scope.original.1,
                &mut NativeProtocolPrefixModelBudget(self.scope),
                self.scope.cancel,
            ))?;
        self.scope.same_wire(&written, supplied)
    }

    /// Compare the selected genuine business effect's thread path. None
    /// means no BEO at that step; false grants no occurrence association.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn business_effect_path_matches(
        &self,
        step: usize,
        supplied: &Json,
    ) -> Result<Option<bool>, NativeProtocolPrefixRefusal> {
        self.scope.work(1)?;
        let Some(effect) = self
            .transitions
            .get(step)
            .and_then(ProtocolTransition::business_effect)
        else {
            return Ok(None);
        };
        self.wire_value_matches(effect.path(), supplied).map(Some)
    }

    /// Number of genuinely matched transitions.
    pub fn len(&self) -> usize {
        self.transitions.len()
    }
    /// Whether the matched prefix has no transitions.
    pub fn is_empty(&self) -> bool {
        self.transitions.is_empty()
    }
    /// Original native state at position `index`, zero being the initial root.
    pub fn checkpoint(&self, index: usize) -> Option<&'p ProtocolState<M>> {
        self.positions.get(index).map(|position| &position.state)
    }
    /// Full concrete native identity at the same checkpoint.
    pub fn state_key(&self, index: usize) -> Option<&'p StateKey> {
        self.positions
            .get(index)
            .map(|position| &position.state_key)
    }
    /// Original native transition at the supplied prefix index.
    pub fn transition(&self, index: usize) -> Option<&'p ProtocolTransition> {
        self.transitions.get(index)
    }
}

struct NativeProtocolPrefixScope<'a> {
    original: &'a fsl_eval::simulation::model::ReferenceBudget,
    cancel: &'a filament_exact::Cancel,
    position: std::cell::Cell<usize>,
    form: std::cell::Cell<&'static str>,
    source: filament_contract_model::NativeJoinLocusSource,
    refused: std::cell::RefCell<Option<NativeProtocolPrefixRefusal>>,
}
impl NativeProtocolPrefixScope<'_> {
    #[implements("FR-895-AC-57")]
    fn remember<T>(
        &self,
        result: Result<T, NativeProtocolPrefixRefusal>,
    ) -> Result<T, NativeProtocolPrefixRefusal> {
        // Candidate wire/number mismatches own admitted diagnostic strings.
        // Return them once; they are not a resource latch to clone here.
        if matches!(
            &result,
            Err(NativeProtocolPrefixRefusal::JsonRead(_)
                | NativeProtocolPrefixRefusal::NumberHintMismatch { .. })
        ) {
            return result;
        }
        if let Err(error) = &result {
            let mut first = self.refused.borrow_mut();
            if first.is_none() {
                *first = Some(error.clone());
            }
        }
        result
    }
    fn stopped(
        budget: &filament_contract_model::NativeJoinBudget,
    ) -> Option<NativeProtocolPrefixRefusal> {
        if let Some(denied) = budget.first_unpaid() {
            Some(NativeProtocolPrefixRefusal::Budget {
                denied,
                consumed: budget.consumed(),
                limits: filament_contract_model::NativeJoinCharge {
                    work: budget.work_limit(),
                    storage: budget.storage_limit(),
                },
                locus: budget.first_unpaid_locus(),
            })
        } else {
            budget.first_unpaid_read_storage().map(|attempted| {
                NativeProtocolPrefixRefusal::ReadStorage {
                    attempted,
                    consumed: budget.read_storage_consumed(),
                    limit: budget.read_storage_limit(),
                    locus: budget.first_unpaid_locus(),
                }
            })
        }
    }
    fn original_stop(&self) -> Result<(), NativeProtocolPrefixRefusal> {
        let result = {
            let budget = self
                .original
                .0
                .lock()
                .map_err(|_| NativeProtocolPrefixRefusal::Poisoned)?;
            Self::stopped(&budget).map_or(Ok(()), Err)
        };
        self.remember(result)
    }
    fn poll(&self) -> Result<(), NativeProtocolPrefixRefusal> {
        if let Some(error) = self.refused.borrow().as_ref() {
            return Err(error.clone());
        }
        self.original_stop()?;
        // No original ledger guard survives this observer callback.
        self.cancel.poll();
        self.original_stop()?;
        self.remember(self.cancel.tripped().map_or(Ok(()), |cause| {
            Err(NativeProtocolPrefixRefusal::Cancelled(cause))
        }))
    }
    fn charge(
        &self,
        kind: filament_contract_model::NativeJoinChargeKind,
        amount: u128,
    ) -> Result<(), NativeProtocolPrefixRefusal> {
        self.charge_at(
            kind,
            amount,
            filament_contract_model::NativeJoinLocus {
                source: self.source,
                form: self.form.get(),
            },
        )
    }
    fn charge_at(
        &self,
        kind: filament_contract_model::NativeJoinChargeKind,
        amount: u128,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<(), NativeProtocolPrefixRefusal> {
        self.poll()?;
        let result = {
            let mut budget = self
                .original
                .0
                .lock()
                .map_err(|_| NativeProtocolPrefixRefusal::Poisoned)?;
            if let Some(error) = Self::stopped(&budget) {
                Err(error)
            } else {
                budget
                    .accounted_charge(kind, amount, locus)
                    .map_err(|denied| NativeProtocolPrefixRefusal::Budget {
                        denied,
                        consumed: budget.consumed(),
                        limits: filament_contract_model::NativeJoinCharge {
                            work: budget.work_limit(),
                            storage: budget.storage_limit(),
                        },
                        locus: budget.first_unpaid_locus(),
                    })
            }
        };
        self.remember(result)?;
        self.poll()
    }
    fn work(&self, units: usize) -> Result<(), NativeProtocolPrefixRefusal> {
        self.charge(
            filament_contract_model::NativeJoinChargeKind::Work,
            units as u128,
        )
    }
    fn admit(&self, bytes: usize) -> Result<(), NativeProtocolPrefixRefusal> {
        self.charge(
            filament_contract_model::NativeJoinChargeKind::Storage,
            bytes as u128,
        )
    }
    fn reserve<T>(
        &self,
        list: &mut Vec<T>,
        extra: usize,
    ) -> Result<(), NativeProtocolPrefixRefusal> {
        let needed = list
            .len()
            .checked_add(extra)
            .ok_or(NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
            ))?;
        if needed > list.capacity() {
            let capacity = list
                .capacity()
                .checked_mul(2)
                .ok_or(NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
                ))?
                .max(needed);
            let bytes =
                capacity
                    .checked_mul(size_of::<T>())
                    .ok_or(NativeProtocolPrefixRefusal::Key(
                        fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
                    ))?;
            self.admit(bytes)?;
            list.try_reserve_exact(capacity - list.len()).map_err(|_| {
                NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::Encoding(
                        fsl_eval::simulation::EncodingRefusal::Allocation { requested: bytes },
                    ),
                )
            })?;
        }
        Ok(())
    }
    fn push<T>(&self, list: &mut Vec<T>, value: T) -> Result<(), NativeProtocolPrefixRefusal> {
        self.work(1)?;
        self.reserve(list, 1)?;
        list.push(value);
        Ok(())
    }
    fn key<T>(
        &self,
        result: Result<T, fsl_eval::simulation::model::ModelKeyError>,
    ) -> Result<T, NativeProtocolPrefixRefusal> {
        self.original_stop()?;
        if let Some(error) = self.refused.borrow().as_ref() {
            return Err(error.clone());
        }
        result.map_err(|error| match error {
            fsl_eval::simulation::model::ModelKeyError::Cancelled(cause) => {
                NativeProtocolPrefixRefusal::Cancelled(cause)
            }
            other => NativeProtocolPrefixRefusal::Key(other),
        })
    }
    fn expansion<T>(
        &self,
        result: Result<T, fsl_eval::simulation::model::ModelKeyExpansionError>,
    ) -> Result<T, NativeProtocolPrefixRefusal> {
        self.original_stop()?;
        if let Some(error) = self.refused.borrow().as_ref() {
            return Err(error.clone());
        }
        result.map_err(|error| match error {
            fsl_eval::simulation::model::ModelKeyExpansionError::Key(
                fsl_eval::simulation::model::ModelKeyError::Cancelled(cause),
            ) => NativeProtocolPrefixRefusal::Cancelled(cause),
            other => NativeProtocolPrefixRefusal::Expansion(other),
        })
    }
    fn native_wire_bytes<T: fsl_eval::simulation::protocol::ProtocolWireEncode + ?Sized>(
        &self,
        value: &T,
    ) -> Result<Vec<u8>, NativeProtocolPrefixRefusal> {
        self.encoded(|writer| {
            value.encode_protocol_wire_into(writer, &mut |reason| {
                let _ = self.remember::<()>(Err(NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::Unsupported(reason),
                )));
                filament_canonical::Error::ReservationDenied { requested: 0 }
            })
        })
    }
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    fn encoded(
        &self,
        encode: impl FnOnce(
            &mut filament_canonical::Writer<'_, NativeProtocolPrefixOutput<'_, '_>>,
        ) -> Result<(), filament_canonical::Error>,
    ) -> Result<Vec<u8>, NativeProtocolPrefixRefusal> {
        self.poll()?;
        let mut output = NativeProtocolPrefixOutput {
            scope: self,
            bytes: Vec::new(),
        };
        let mut reservation = NativeProtocolPrefixReservation(self);
        let mut writer = filament_canonical::Writer::with_reservation(
            &mut output,
            filament_canonical::Limits::new(self.original.1.input_bytes),
            &mut reservation,
        );
        let result = encode(&mut writer).and_then(|()| writer.finish());
        if let Some(first) = self.refused.borrow().as_ref() {
            return Err(first.clone());
        }
        match result {
            Ok(_) => {
                self.poll()?;
                Ok(output.bytes)
            }
            Err(error) => self.remember(Err(match error {
                filament_canonical::Error::Allocation { .. }
                | filament_canonical::Error::Limit(_) => NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::Encoding(
                        fsl_eval::simulation::EncodingRefusal::of(&error, self.original.1),
                    ),
                ),
                filament_canonical::Error::ReservationDenied { .. } => {
                    NativeProtocolPrefixRefusal::Key(
                        fsl_eval::simulation::model::ModelKeyError::Denied,
                    )
                }
                _ => NativeProtocolPrefixRefusal::Fault(
                    "the original built-in protocol codec encodes",
                ),
            })),
        }
    }

    #[implements("FR-895-AC-57")]
    fn joined_pointer(
        &self,
        parts: &[&str],
        token: Option<&str>,
    ) -> Result<String, NativeProtocolPrefixRefusal> {
        let pointer = crate::shared_wire::join_pointer_with(
            parts,
            token,
            &mut |units| self.work(units),
            &mut |bytes| {
                self.admit(bytes)?;
                let mut text = String::new();
                text.try_reserve_exact(bytes).map_err(|_| {
                    NativeProtocolPrefixRefusal::Key(
                        fsl_eval::simulation::model::ModelKeyError::Encoding(
                            fsl_eval::simulation::EncodingRefusal::Allocation { requested: bytes },
                        ),
                    )
                })?;
                Ok(text)
            },
            &mut || {
                NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
                )
            },
        )?;
        self.poll()?;
        Ok(pointer)
    }

    fn same_key(
        &self,
        written: &StateKey,
        supplied: &StateKey,
    ) -> Result<bool, NativeProtocolPrefixRefusal> {
        self.work(1)?;
        let written = written.as_bytes();
        let supplied = supplied.as_bytes();
        self.work(written.len().min(supplied.len()).saturating_add(1))?;
        Ok(written == supplied)
    }

    // Compare the genuine wire spelling with the supplied raw JSON through
    // the shared canonical reader. No supplied State or transition is imported.
    fn same_wire(
        &self,
        written: &[u8],
        supplied: &Json,
    ) -> Result<bool, NativeProtocolPrefixRefusal> {
        let maximum = u64::try_from(written.len()).map_err(|_| {
            NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
            )
        })?;
        let read = filament_canonical::read_with_reservation(
            written,
            maximum,
            &mut NativeProtocolPrefixReservation(self),
        );
        let document = match read {
            Ok(document) => document,
            Err(error) => {
                if let Some(first) = self.refused.borrow().as_ref() {
                    return Err(first.clone());
                }
                return Err(match error {
                    filament_canonical::ReadError::Allocation { requested } => {
                        NativeProtocolPrefixRefusal::Key(
                            fsl_eval::simulation::model::ModelKeyError::Encoding(
                                fsl_eval::simulation::EncodingRefusal::Allocation { requested },
                            ),
                        )
                    }
                    _ => NativeProtocolPrefixRefusal::Fault(
                        "original protocol writer produces canonical JSON",
                    ),
                });
            }
        };
        let mut pending = Vec::new();
        self.push(&mut pending, (document.root(), supplied))?;
        loop {
            self.work(1)?;
            let Some((native, supplied)) = pending.pop() else {
                break;
            };
            match (native.node(), supplied) {
                (filament_canonical::Node::Null, Json::Null) => {}
                (filament_canonical::Node::Bool(native), Json::Bool(supplied))
                    if native == *supplied => {}
                (filament_canonical::Node::String(native), Json::String(supplied)) => {
                    self.work(native.len().min(supplied.len()).saturating_add(1))?;
                    if native != supplied {
                        return Ok(false);
                    }
                }
                (filament_canonical::Node::Number(native), Json::Number(supplied)) => {
                    // serde_json's declared arbitrary_precision feature
                    // retains the original number text. Compare that exact
                    // spelling, as the legacy Value equality does; never
                    // normalize a caller's float/exponent into an integer.
                    self.work(1)?;
                    let supplied = supplied.as_str();
                    self.work(native.text().len().min(supplied.len()).saturating_add(1))?;
                    if native.text() != supplied {
                        return Ok(false);
                    }
                }
                (filament_canonical::Node::Array(native), Json::Array(supplied)) => {
                    if native.len() != supplied.len() {
                        return Ok(false);
                    }
                    for (native, supplied) in native.zip(supplied) {
                        self.push(&mut pending, (native, supplied))?;
                    }
                }
                (filament_canonical::Node::Object(native), Json::Object(supplied)) => {
                    if native.len() != supplied.len() {
                        return Ok(false);
                    }
                    let height = (usize::BITS - supplied.len().leading_zeros()) as usize;
                    for (name, value) in native {
                        self.work(
                            name.len()
                                .saturating_add(1)
                                .saturating_mul(height.saturating_mul(2).saturating_add(1)),
                        )?;
                        let Some(supplied) = supplied.get(name) else {
                            return Ok(false);
                        };
                        self.push(&mut pending, (value, supplied))?;
                    }
                }
                _ => return Ok(false),
            }
        }
        self.poll()?;
        Ok(true)
    }
}

// Built-in codecs write through the same original prefix admission. The
// shared wire owner subsequently applies its original identity respelling.
struct NativeProtocolPrefixOutput<'s, 'a> {
    scope: &'s NativeProtocolPrefixScope<'a>,
    bytes: Vec<u8>,
}
impl filament_canonical::Sink for NativeProtocolPrefixOutput<'_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
        let result = self
            .scope
            .work(bytes.len())
            .and_then(|()| self.scope.reserve(&mut self.bytes, bytes.len()));
        if let Err(error) = result {
            let _ = self.scope.remember::<()>(Err(error));
            return Err(filament_canonical::Error::ReservationDenied { requested: 0 });
        }
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

struct NativeProtocolPrefixModelBudget<'s, 'a>(&'s NativeProtocolPrefixScope<'a>);
impl filament_exact::Reservation for NativeProtocolPrefixModelBudget<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.0
            .admit(bytes)
            .map_err(|_| filament_exact::ReservationDenied)
    }
}
impl filament_exact::IntegerDecimalBudget for NativeProtocolPrefixModelBudget<'_, '_> {
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.0
            .charge(
                filament_contract_model::NativeJoinChargeKind::Work,
                u128::from(units),
            )
            .map_err(|_| filament_exact::ReservationDenied)
    }
}
impl fsl_eval::simulation::model::ModelKeyBudget for NativeProtocolPrefixModelBudget<'_, '_> {
    fn owned_storage(
        &mut self,
        units: u128,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        self.0
            .charge(
                filament_contract_model::NativeJoinChargeKind::Storage,
                units,
            )
            .map_err(|_| fsl_eval::simulation::model::ModelKeyError::Denied)
    }

    fn integer(
        &mut self,
        _: &filament_exact::Integer,
    ) -> Result<(), filament_exact::ReservationDenied> {
        self.0
            .work(1)
            .map_err(|_| filament_exact::ReservationDenied)
    }
}
struct NativeProtocolPrefixReservation<'s, 'a>(&'s NativeProtocolPrefixScope<'a>);
impl filament_canonical::Reservation for NativeProtocolPrefixReservation<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        self.0
            .admit(bytes)
            .map_err(|_| filament_canonical::ReservationDenied)
    }
    fn request(
        &mut self,
        request: filament_canonical::ReservationRequest,
    ) -> Result<(), filament_canonical::ReservationDenied> {
        let result = match request {
            filament_canonical::ReservationRequest::Work { units, .. } => self.0.work(units),
            filament_canonical::ReservationRequest::Capacity { bytes }
            | filament_canonical::ReservationRequest::Initialized { bytes, .. } => {
                self.0.admit(bytes)
            }
            _ => self.0.remember(Err(NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::Unsupported(
                    "canonical admission request",
                ),
            ))),
        };
        result.map_err(|_| filament_canonical::ReservationDenied)
    }
}

/// Establish a supplied raw prefix over its original borrowed native system.
///
/// The numeric selector is resolved lazily by the actual initial owner. Each
/// transition, optional send record and full concrete post-state is matched
/// against actual successors. No formula, counterexample, fairness shell,
/// imported state, fresh allowance or cancellation handle is constructed.
///
/// The view cannot outlive the callback; the original ledger's guards are
/// dropped before initial/expansion/writer/callback calls. Engine-internal
/// allocation/evaluation retains its existing model/scalar/candidate bounds.
///
/// # Errors
/// Returns the exact original ownership, representation, resource or typed
/// cancellation refusal before exposing any checkpoint view.
#[implements("FR-895-AC-54", "FR-895-AC-56", "FR-895-AC-57")]
pub fn with_native_protocol_prefix<M: MemoryModel + 'static, R>(
    system: &ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    initial_state: usize,
    steps: &[crate::ProtocolWireStep],
    cancel: &filament_exact::Cancel,
    visit: impl for<'p> FnOnce(NativeProtocolPrefixView<'p, M>) -> R,
) -> Result<R, NativeProtocolPrefixRefusal> {
    let actual_cancel = verify_native_protocol_owner(system, original, cancel)?;
    let scope = NativeProtocolPrefixScope {
        original,
        cancel: &actual_cancel,
        position: std::cell::Cell::new(0),
        form: std::cell::Cell::new("protocol-native-prefix-initial"),
        source: filament_contract_model::NativeJoinLocusSource::Package,
        refused: std::cell::RefCell::new(None),
    };
    scope.work(1)?;
    // Only the actual selected Sc owner has the supported shallow component.
    // Refuse before invoking another owner's initial, codec or evaluator.
    if (system.memory() as &dyn std::any::Any)
        .downcast_ref::<Sc>()
        .is_none()
    {
        return Err(NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::Unsupported(
                "native prefix memory ownership",
            ),
        ));
    }
    let mut positions = Vec::new();
    let mut transitions = Vec::new();
    scope.reserve(&mut positions, 1)?;
    let initial = scope
        .expansion(system.initial_at_for_prefix_with_budget(
            initial_state,
            &mut NativeProtocolPrefixModelBudget(&scope),
            &actual_cancel,
        ))?
        .ok_or(NativeProtocolPrefixRefusal::Initial {
            index: initial_state,
        })?;
    let key = scope.key(system.concrete_key_with_budget(
        &initial,
        original.1,
        &mut NativeProtocolPrefixModelBudget(&scope),
        &actual_cancel,
    ))?;
    admit_native_prefix_transfer(system, &initial, None, &scope)?;
    scope.push(
        &mut positions,
        Position {
            state: initial,
            state_key: key,
        },
    )?;
    for (index, step) in steps.iter().enumerate() {
        scope.position.set(index);
        scope.form.set("protocol-native-prefix-expansion");
        scope.work(1)?;
        scope.reserve(&mut positions, 1)?;
        scope.reserve(&mut transitions, 1)?;
        let current = positions.last().ok_or(NativeProtocolPrefixRefusal::Fault(
            "native prefix retains its initial checkpoint",
        ))?;
        let (expansion, cut) =
            scope.expansion(system.concrete_successors_for_prefix_with_budget(
                &current.state,
                original.1,
                &mut NativeProtocolPrefixModelBudget(&scope),
                &actual_cancel,
            ))?;
        let matched = matching_protocol_successor(
            step,
            expansion.successors,
            || scope.work(1),
            |transition| {
                scope.form.set("protocol-native-prefix-transition");
                scope
                    .key(crate::shared_wire::protocol_transition_wire_with_budget(
                        transition,
                        original.1,
                        &mut NativeProtocolPrefixModelBudget(&scope),
                        &actual_cancel,
                    ))
                    .map(Some)
            },
            |transition| {
                scope.form.set("protocol-native-prefix-send");
                transition
                    .send_record()
                    .map(|record| {
                        scope.key(crate::shared_wire::protocol_send_record_wire_with_budget(
                            record,
                            original.1,
                            &mut NativeProtocolPrefixModelBudget(&scope),
                            &actual_cancel,
                        ))
                    })
                    .transpose()
            },
            |state| {
                scope.form.set("protocol-native-prefix-key");
                scope.key(system.concrete_key_with_budget(
                    state,
                    original.1,
                    &mut NativeProtocolPrefixModelBudget(&scope),
                    &actual_cancel,
                ))
            },
            |native: &Vec<u8>, supplied| scope.same_wire(native, supplied),
            |native, supplied| scope.same_key(native, supplied),
        )?;
        let (transition, next, key) = match matched {
            Ok(matched) => matched,
            Err(_) if cut.memory || cut.messages || cut.instances => {
                return Err(NativeProtocolPrefixRefusal::Limited {
                    step: index,
                    memory: cut.memory,
                    messages: cut.messages,
                    instances: cut.instances,
                });
            }
            Err(member) => {
                return Err(NativeProtocolPrefixRefusal::Mismatch {
                    step: index,
                    member: match member {
                        ProtocolStepMismatch::Transition => NativeProtocolPrefixMember::Transition,
                        ProtocolStepMismatch::SendRecord => NativeProtocolPrefixMember::SendRecord,
                        ProtocolStepMismatch::PostState => NativeProtocolPrefixMember::PostState,
                    },
                });
            }
        };
        scope.form.set("protocol-native-prefix-retention");
        admit_native_prefix_transfer(system, &next, Some(&transition), &scope)?;
        scope.work(1)?;
        scope.reserve(&mut transitions, 1)?;
        transitions.push(transition);
        scope.push(
            &mut positions,
            Position {
                state: next,
                state_key: key,
            },
        )?;
    }
    scope.form.set("protocol-native-prefix-callback");
    scope.poll()?;
    let result = visit(NativeProtocolPrefixView {
        system,
        positions: &positions,
        transitions: &transitions,
        scope: &scope,
    });
    scope.poll()?;
    Ok(result)
}

#[implements("FR-895-AC-54", "FR-895-AC-55", "FR-895-AC-59")]
fn admit_native_prefix_transfer<M: MemoryModel + 'static>(
    system: &ProtocolSystem<'_, M>,
    state: &ProtocolState<M>,
    transition: Option<&ProtocolTransition>,
    scope: &NativeProtocolPrefixScope<'_>,
) -> Result<(), NativeProtocolPrefixRefusal> {
    scope.key(system.admit_prefix_ownership(
        state,
        transition,
        &mut NativeProtocolPrefixModelBudget(scope),
        scope.cancel,
    ))
}

fn verify_native_protocol_owner<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
) -> Result<filament_exact::Cancel, NativeProtocolPrefixRefusal> {
    let Some((actual, identity)) = system.model().input().reference_budget() else {
        return Err(NativeProtocolPrefixRefusal::MissingBudget);
    };
    if !std::sync::Arc::ptr_eq(actual, &original.0) {
        return Err(NativeProtocolPrefixRefusal::ForeignBudget);
    }
    if identity != original.1 || system.identity_limits() != original.1 {
        return Err(NativeProtocolPrefixRefusal::IdentityPolicy {
            expected: original.1,
            input: identity,
            system: system.identity_limits(),
        });
    }
    let actual_cancel = system
        .model()
        .plan_cancel_handle()
        .ok_or(NativeProtocolPrefixRefusal::MissingCancellation)?;
    if actual_cancel != *cancel {
        return Err(NativeProtocolPrefixRefusal::ForeignCancellation);
    }
    Ok(actual_cancel)
}

/// Admit a pre-prefix native read/retention charge on the genuine original
/// operation. This does not select an initial state or establish provenance.
/// The real caller locus is retained unchanged on the first unpaid charge.
#[implements("FR-895-AC-56", "FR-895-AC-57")]
pub fn admit_native_protocol_charge<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    kind: filament_contract_model::NativeJoinChargeKind,
    amount: u128,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(), NativeProtocolPrefixRefusal> {
    let actual_cancel = verify_native_protocol_owner(system, original, cancel)?;
    admit_recording_read_charge(original, &actual_cancel, kind, amount, locus)
}

/// Project a plain, derived fixed-shape output representation under the original
/// controls. This is not the sealed native identity boundary or provenance proof.
/// Callers retain responsibility for using actual plain derived output owners.
/// Numeric values use the original writer's exact integral magnitude bound
/// through 2^53 inclusive; other numeric representations are unavailable here.
#[implements("FR-895-AC-56", "FR-895-AC-57")]
pub fn project_native_protocol_output<
    M: MemoryModel,
    T: filament_canonical::FixedShape + ?Sized,
>(
    system: &ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    value: &T,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<Json, NativeProtocolPrefixRefusal> {
    let actual_cancel = verify_native_protocol_owner(system, original, cancel)?;
    let scope = NativeProtocolPrefixScope {
        original,
        cancel: &actual_cancel,
        position: std::cell::Cell::new(0),
        form: std::cell::Cell::new(locus.form),
        source: locus.source,
        refused: std::cell::RefCell::new(None),
    };
    scope.work(1)?;
    let bytes = scope.encoded(|writer| filament_canonical::Encode::encode_into(value, writer))?;
    scope.key(crate::reference_codec::written_native_json_with_budget(
        &bytes,
        &mut NativeProtocolPrefixModelBudget(&scope),
        &actual_cancel,
    ))
}

/// Read an original structural node definition directly from its original text.
/// No JSON serialization, source compilation or identity authority is introduced.
#[implements("FR-895-AC-56", "FR-895-AC-57")]
pub fn read_native_protocol_node_key<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    text: &str,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<filament_exact::NodeKey, NativeProtocolPrefixRefusal> {
    let actual_cancel = verify_native_protocol_owner(system, original, cancel)?;
    let scope = NativeProtocolPrefixScope {
        original,
        cancel: &actual_cancel,
        position: std::cell::Cell::new(0),
        form: std::cell::Cell::new(locus.form),
        source: locus.source,
        refused: std::cell::RefCell::new(None),
    };
    scope.work(1)?;
    if u64::try_from(text.len()).map_or(true, |bytes| bytes > original.1.input_bytes) {
        return scope.remember(Err(NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_eval::simulation::EncodingRefusal::Limit(
                    fsl_foundation::diagnostic::LimitExceeded::new(
                        fsl_foundation::Setting::IdentityInputBytes,
                        original.1.input_bytes,
                        text.len() as u128,
                    ),
                ),
            ),
        )));
    }
    let result = fsl_foundation::node_wire::node_key_from_text_with_budget(
        text,
        &mut NativeProtocolPrefixModelBudget(&scope),
    );
    scope.poll()?;
    scope.remember(result.map_err(NativeProtocolPrefixRefusal::NodeWire))
}

/// Read and move an original protocol wrapper under its genuine input controls.
/// The supplied JSON and pointer were admitted by their original input owner;
/// this owner funds shape diagnostics, base64 decode and StateKey retention.
/// Shape admission is not native execution or workflow provenance proof.
#[implements("FR-217-AC-11", "FR-895-AC-56", "FR-895-AC-57")]
pub fn read_native_protocol_step_owned<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    mut value: Json,
    pointer: String,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<crate::ProtocolWireStep, NativeProtocolPrefixRefusal> {
    let actual_cancel = verify_native_protocol_owner(system, original, cancel)?;
    let scope = NativeProtocolPrefixScope {
        original,
        cancel: &actual_cancel,
        position: std::cell::Cell::new(0),
        form: std::cell::Cell::new(locus.form),
        source: locus.source,
        refused: std::cell::RefCell::new(None),
    };
    scope.work(1)?;
    let post_state = crate::outcome::protocol_step_members_with(
        &value,
        &pointer,
        &mut |units| scope.work(units),
        &mut |parts, token| scope.joined_pointer(parts, token),
    )?;
    let post_state = crate::shared_wire::StateLocus::read_with_budget(
        post_state,
        original.1,
        &mut NativeProtocolPrefixModelBudget(&scope),
        &actual_cancel,
        &mut |units| scope.work(units),
        &mut |name, kind| {
            let at = match name {
                Some(name) => scope.joined_pointer(&[&pointer, "/post_state/"], Some(name))?,
                None => scope.joined_pointer(&[&pointer, "/post_state"], None)?,
            };
            Ok(NativeProtocolPrefixRefusal::StepWire(
                crate::TemporalCounterexampleReadRefusal::MalformedWire {
                    cause: match kind {
                        crate::shared_wire::WireDefectKind::Missing => "missing-member",
                        crate::shared_wire::WireDefectKind::UnknownMember => "unknown-member",
                        crate::shared_wire::WireDefectKind::WrongKind => "wrong-value-kind",
                        _ => "invalid-value",
                    },
                    pointer: at,
                },
            ))
        },
    );
    scope.poll()?;
    let post_state = post_state?.into_key();
    let map = value
        .as_object_mut()
        .ok_or(NativeProtocolPrefixRefusal::Fault(
            "admitted protocol wrapper is an object",
        ))?;
    scope.work(24)?;
    let transition = map
        .remove("transition")
        .ok_or(NativeProtocolPrefixRefusal::Fault(
            "admitted protocol wrapper retains transition",
        ))?;
    scope
        .work(12usize.saturating_mul((usize::BITS - map.len().leading_zeros()) as usize * 2 + 1))?;
    let send_record = map.remove("send_record");
    scope.poll()?;
    Ok(crate::ProtocolWireStep {
        pointer,
        transition,
        send_record,
        post_state,
    })
}

/// Admit an authentic directly owned JSON field before pre-prefix retention.
/// The original model/identity/token ownership is verified, with no initial
/// selector, JSON clone, alternate ledger or native-codec certification.
#[implements("FR-895-AC-54", "FR-895-AC-55", "FR-895-AC-57", "FR-895-AC-58")]
pub fn admit_native_protocol_json_ownership<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    value: &Json,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(), NativeProtocolPrefixRefusal> {
    let actual_cancel = verify_native_protocol_owner(system, original, cancel)?;
    let scope = NativeProtocolPrefixScope {
        original,
        cancel: &actual_cancel,
        position: std::cell::Cell::new(0),
        form: std::cell::Cell::new(locus.form),
        source: locus.source,
        refused: std::cell::RefCell::new(None),
    };
    scope.key(fsl_eval::simulation::model::admit_json_payload_ownership(
        value,
        &mut NativeProtocolPrefixModelBudget(&scope),
        &actual_cancel,
    ))
}

/// Charge resource-only recording input work/storage on controls already held
/// by the private original read session/completion owner. The caller retains
/// that association proof; this function grants no native or codec authority.
/// No system, initial state, alternate allowance or context is constructed.
#[implements("FR-895-AC-56", "FR-895-AC-57")]
pub fn admit_recording_read_charge(
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    kind: filament_contract_model::NativeJoinChargeKind,
    amount: u128,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(), NativeProtocolPrefixRefusal> {
    let scope = NativeProtocolPrefixScope {
        original,
        cancel,
        position: std::cell::Cell::new(0),
        form: std::cell::Cell::new(locus.form),
        source: locus.source,
        refused: std::cell::RefCell::new(None),
    };
    scope.charge_at(kind, amount, locus)
}

/// Clone an immutable original recording result under its private read owner's
/// existing controls. The caller retains session/completion association proof;
/// this function grants no native, codec or recording-origin authority.
#[implements("FR-895-AC-57", "FR-895-AC-58")]
pub fn clone_recording_read_json(
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    value: &Json,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<Json, NativeProtocolPrefixRefusal> {
    let scope = NativeProtocolPrefixScope {
        original,
        cancel,
        position: std::cell::Cell::new(0),
        form: std::cell::Cell::new(locus.form),
        source: locus.source,
        refused: std::cell::RefCell::new(None),
    };
    scope.key(clone_recording_json(
        value,
        &mut NativeProtocolPrefixModelBudget(&scope),
        cancel,
    ))
}

#[implements("FR-895-AC-57", "FR-895-AC-58")]
fn clone_recording_json(
    value: &Json,
    budget: &mut dyn filament_exact::IntegerDecimalBudget,
    cancel: &filament_exact::Cancel,
) -> Result<Json, fsl_eval::simulation::model::ModelKeyError> {
    crate::reference_codec::clone_recording_json_with_budget(value, budget, cancel)
}

/// Materialize candidate recording bytes under the private read owner's
/// original controls. Original numbers are ownership hints at exactly the
/// same structural position; they grant no result/native provenance.
///
/// # Errors
/// Preserves the original canonical byte-wire cause, exact hint mismatch
/// pointer and original resource/cancellation failure.
#[implements("FR-895-AC-57", "FR-895-AC-58")]
pub fn materialize_recording_read_json(
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    bytes: &[u8],
    max_bytes: u64,
    original_json: &Json,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<Json, NativeProtocolPrefixRefusal> {
    materialize_recording_read_json_core(
        original,
        cancel,
        bytes,
        max_bytes,
        original_json,
        None,
        locus,
    )
}

/// Materialize mixed recording results with the original ordinary number policy
/// only beneath item positions selected by the private original request owner.
/// Unknown positions and every other path retain strict original-number hints.
/// The callback is representation policy, never evidence or native provenance.
/// Canonical arenas and the common walker use the original controls; ordinary
/// scalar parsing retains its existing policy without new serde allocation hooks.
///
/// # Errors
/// Preserves canonical admission, strict number-hint mismatch, and the original
/// resource, poison and cancellation sources without replacing their allowance.
#[implements("FR-621-AC-33", "FR-621-AC-35")]
pub fn materialize_recording_read_json_with_ordinary_items(
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    bytes: &[u8],
    max_bytes: u64,
    original_json: &Json,
    ordinary_item: &dyn Fn(usize) -> bool,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<Json, NativeProtocolPrefixRefusal> {
    materialize_recording_read_json_core(
        original,
        cancel,
        bytes,
        max_bytes,
        original_json,
        Some(ordinary_item),
        locus,
    )
}

#[implements("FR-895-AC-57", "FR-895-AC-58", "FR-621-AC-35")]
fn materialize_recording_read_json_core(
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    bytes: &[u8],
    max_bytes: u64,
    original_json: &Json,
    ordinary_item: Option<&dyn Fn(usize) -> bool>,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<Json, NativeProtocolPrefixRefusal> {
    let scope = NativeProtocolPrefixScope {
        original,
        cancel,
        position: std::cell::Cell::new(0),
        form: std::cell::Cell::new(locus.form),
        source: locus.source,
        refused: std::cell::RefCell::new(None),
    };
    scope.poll()?;
    let document = filament_canonical::read_with_reservation(
        bytes,
        max_bytes.min(original.1.input_bytes),
        &mut NativeProtocolPrefixReservation(&scope),
    );
    // A typed first denial/poison precedes any generic reader sentinel.
    scope.poll()?;
    let document = document.map_err(NativeProtocolPrefixRefusal::JsonRead)?;
    let result = match ordinary_item {
        Some(ordinary_item) => {
            crate::reference_codec::materialize_recording_document_with_ordinary_items(
                &document,
                original_json,
                &mut NativeProtocolPrefixModelBudget(&scope),
                cancel,
                original.1,
                ordinary_item,
            )
        }
        None => crate::reference_codec::materialize_recording_document_with_budget(
            &document,
            original_json,
            &mut NativeProtocolPrefixModelBudget(&scope),
            cancel,
            original.1,
        ),
    };
    scope.poll()?;
    match result {
        Ok(value) => Ok(value),
        Err(crate::reference_codec::RecordingJsonBuildError::Key(error)) => scope.key(Err(error)),
        Err(crate::reference_codec::RecordingJsonBuildError::NumberHintMismatch { pointer }) => {
            Err(NativeProtocolPrefixRefusal::NumberHintMismatch { pointer })
        }
    }
}

/// Emit an actual borrowed structural node through the original shared native
/// codec under the verified original operation controls. Codec text alone
/// grants no occurrence or result authority.
///
/// # Errors
/// Original owner, identity, work, storage and cancellation refusals.
#[implements("FR-895-AC-56", "FR-895-AC-57")]
pub fn project_native_protocol_node_text<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    node: &filament_exact::NodeKey,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<String, NativeProtocolPrefixRefusal> {
    let actual_cancel = verify_native_protocol_owner(system, original, cancel)?;
    let scope = NativeProtocolPrefixScope {
        original,
        cancel: &actual_cancel,
        position: std::cell::Cell::new(0),
        form: std::cell::Cell::new(locus.form),
        source: locus.source,
        refused: std::cell::RefCell::new(None),
    };
    let bytes = scope.native_wire_bytes(node)?;
    scope.work(bytes.len())?;
    let text = String::from_utf8(bytes).map_err(|_| {
        NativeProtocolPrefixRefusal::Fault("the original structural node writer emits UTF8")
    })?;
    scope.poll()?;
    Ok(text)
}
/// Fund the existing effective-declaration text owner, using its audited plain
/// node/package field table rather than a foreign structural-ID serializer.
#[implements("FR-895-AC-58", "FR-896-AC-12")]
pub(crate) fn project_native_protocol_effective_text<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    original: &ReferenceBudget,
    cancel: &filament_exact::Cancel,
    effective: &filament_exact::EffectiveId,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<String, NativeProtocolPrefixRefusal> {
    let actual_cancel = verify_native_protocol_owner(system, original, cancel)?;
    let scope = NativeProtocolPrefixScope {
        original,
        cancel: &actual_cancel,
        position: std::cell::Cell::new(0),
        form: std::cell::Cell::new(locus.form),
        source: locus.source,
        refused: std::cell::RefCell::new(None),
    };
    let bytes = scope.encoded(|writer| encode_effective_id_text(effective, writer))?;
    scope.work(bytes.len())?;
    let text = String::from_utf8(bytes).map_err(|_| {
        NativeProtocolPrefixRefusal::Fault("the original effective-id writer emits UTF8")
    })?;
    scope.poll()?;
    Ok(text)
}
/// Original protocol witness projection using its existing typed field owner.
/// This only owns wire data; recording coverage and closed absence remain with
/// the actual native assessment and original-session validator.
#[implements("FR-896-AC-12", "FR-895-AC-58", "FR-895-AC-60", "FR-895-AC-61")]
pub(crate) fn project_native_protocol_recording_witness<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    original: &ReferenceBudget,
    cancel: &filament_exact::Cancel,
    record: &crate::SeparatingWitnessRecord,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<Json, NativeProtocolPrefixRefusal> {
    let actual_cancel = verify_native_protocol_owner(system, original, cancel)?;
    let scope = NativeProtocolPrefixScope {
        original,
        cancel: &actual_cancel,
        position: std::cell::Cell::new(0),
        form: std::cell::Cell::new(locus.form),
        source: locus.source,
        refused: std::cell::RefCell::new(None),
    };
    let wire = recording_protocol_witness_wire(record, system, &scope)?;
    let bytes = scope.encoded(|writer| wire.encode_recording_into(writer))?;
    scope.key(crate::reference_codec::written_native_json_with_budget(
        &bytes,
        &mut NativeProtocolPrefixModelBudget(&scope),
        &actual_cancel,
    ))
}

#[implements("FR-896-AC-12", "FR-895-AC-58", "FR-895-AC-60", "FR-895-AC-61")]
fn recording_protocol_witness_wire<M: MemoryModel>(
    record: &crate::SeparatingWitnessRecord,
    system: &ProtocolSystem<'_, M>,
    scope: &NativeProtocolPrefixScope<'_>,
) -> Result<crate::result::ProtocolWitnessWire, NativeProtocolPrefixRefusal> {
    use crate::NativeProtocolPrefixRefusal as P;

    scope.work(1)?;
    if record.quantifier.is_some()
        || record.index.is_some()
        || record.deciding_comparison.is_some()
        || record.operands.is_some()
        || record.decision_path.is_some()
        || !record.value_path.steps.is_empty()
    {
        return Err(P::Fault("recording witness has a foreign family member"));
    }
    let crate::DecidingElement::Protocol(node) = &record.deciding_element else {
        return Err(P::Fault(
            "recording witness lost its original checked deciding node",
        ));
    };
    if !matches!(
        record.value_path.subject,
        filament_semantic_value::value_path::ValuePathSubject::Object(_)
    ) {
        return Err(P::Fault("recording witness lost its caller object root"));
    }
    crate::read_native_protocol_node_key(
        system,
        scope.original,
        scope.cancel,
        node,
        filament_contract_model::NativeJoinLocus {
            source: scope.source,
            form: scope.form.get(),
        },
    )?;
    if let Some(position) = &record.trace_position {
        scope.work(position.as_str().len())?;
        if !position
            .as_str()
            .parse::<u64>()
            .is_ok_and(|value| value.to_string() == position.as_str())
        {
            return Err(P::Fault(
                "recording witness has a noncanonical trace position",
            ));
        }
    }
    let mut copy = |value: &str| {
        scope.work(value.len())?;
        scope.admit(value.len())?;
        let mut text = String::new();
        text.try_reserve_exact(value.len()).map_err(|_| {
            P::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_eval::simulation::EncodingRefusal::Allocation {
                    requested: value.len(),
                },
            ))
        })?;
        text.push_str(value);
        Ok::<_, P>(text)
    };
    let deciding_element = copy(node)?;
    let mut path_funding = |request: filament_exact::ValueFundingRequest| match request {
        filament_exact::ValueFundingRequest::Work { units } => scope.charge(
            filament_contract_model::NativeJoinChargeKind::Work,
            u128::from(units),
        ),
        filament_exact::ValueFundingRequest::Reserve { bytes }
        | filament_exact::ValueFundingRequest::InitializePayload {
            initialized_bytes: bytes,
        } => scope.admit(bytes),
        filament_exact::ValueFundingRequest::InitializeInteger {
            initialized_limbs32,
            ..
        } => {
            let bytes = initialized_limbs32
                .checked_mul(4)
                .ok_or(P::Fault("recording witness path storage bound overflowed"))?;
            scope.admit(bytes)
        }
    };
    let value_path = fsl_foundation::runtime_value_path_wire::RuntimeValuePathWire::project(
        &record.value_path,
        &mut path_funding,
    )
    .map_err(|error| match error {
        fsl_foundation::runtime_value_path_wire::PathProjectionError::Funding(
            filament_exact::ValueFundingError::Policy(error),
        ) => error,
        fsl_foundation::runtime_value_path_wire::PathProjectionError::Funding(
            filament_exact::ValueFundingError::Allocation { requested },
        ) => P::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
            fsl_eval::simulation::EncodingRefusal::Allocation { requested },
        )),
        fsl_foundation::runtime_value_path_wire::PathProjectionError::Funding(
            filament_exact::ValueFundingError::Capacity { requested: _ },
        ) => P::Fault("recording witness path exceeds representable capacity"),
        fsl_foundation::runtime_value_path_wire::PathProjectionError::Wire(_) => {
            P::Fault("recording witness path has no wire spelling")
        }
    })?;
    if !value_path.is_object_root_without_steps() {
        return Err(P::Fault("recording witness path is not an object root"));
    }
    let trace_position = record
        .trace_position
        .as_ref()
        .map(|position| copy(position.as_str()))
        .transpose()?;
    Ok(crate::result::ProtocolWitnessWire::recording(
        deciding_element,
        value_path,
        trace_position,
    ))
}

/// Resolve the caller's actual object-reference triple against this original
/// model. The result is membership only, not occurrence or lifecycle authority.
#[implements("FR-896-AC-12", "FR-895-AC-57")]
pub fn native_protocol_recording_root_matches<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    original: &ReferenceBudget,
    cancel: &filament_exact::Cancel,
    reference: &filament_exact::ObjectReference,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<bool, NativeProtocolPrefixRefusal> {
    let actual_cancel = verify_native_protocol_owner(system, original, cancel)?;
    let scope = NativeProtocolPrefixScope {
        original,
        cancel: &actual_cancel,
        position: std::cell::Cell::new(0),
        form: std::cell::Cell::new(locus.form),
        source: locus.source,
        refused: std::cell::RefCell::new(None),
    };
    scope.work(0)?;
    scope.key(system.model().recording_root_reference_with_budget(
        reference,
        original.1,
        &mut NativeProtocolPrefixModelBudget(&scope),
        &actual_cancel,
    ))
}
