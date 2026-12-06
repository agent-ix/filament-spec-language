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
use crate::{ModelCounterexampleWire, ProtocolCounterexampleWire, ProtocolWire};
use filament_exact::ObjectReference;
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
    reason = "a native successor, its supplied-member mismatch, or the caller's typed refusal"
)]
fn matching_protocol_successor<M: MemoryModel, E>(
    step: &crate::ProtocolWireStep,
    successors: impl IntoIterator<Item = (ProtocolTransition, ProtocolState<M>)>,
    mut transition_wire: impl FnMut(&ProtocolTransition) -> Result<Option<Json>, E>,
    mut send_record_wire: impl FnMut(&ProtocolTransition) -> Result<Option<Json>, E>,
    mut state_key: impl FnMut(&ProtocolState<M>) -> Result<StateKey, E>,
    mut same_value: impl FnMut(&Json, &Json) -> Result<bool, E>,
    mut same_key: impl FnMut(&StateKey, &StateKey) -> Result<bool, E>,
) -> Result<Result<(ProtocolTransition, ProtocolState<M>, StateKey), ProtocolStepMismatch>, E> {
    let mut named_transition = false;
    let mut named_record = false;
    for (transition, next) in successors {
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
