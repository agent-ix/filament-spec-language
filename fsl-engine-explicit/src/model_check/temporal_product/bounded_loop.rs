// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authenticate and close the one selected bounded protocol witness.

use std::rc::Rc;

use filament_checked::model::temporal::{Activation, CaptureSite};
use filament_exact::Value;
use fsl_eval::model_subject::AtomStop;
use fsl_eval::simulation::model::ModelKeyExpansionError;
use fsl_eval::simulation::protocol::{MemoryModel, ProtocolSystem, ProtocolTransition};
use fsl_eval::simulation::ExpansionFailure;
use fsl_eval::temporal::{CheckedProtocolWalk, CompleteLoopObservation, ProtocolWalkError};
use fsl_foundation::eval_storage::LeasedVec;
use fsl_replay_base::model_check::counterexample::TemporalCounterexample;
use fsl_replay_base::model_check::item::ModelCheckItem;
use tl_mltl::discrete::{
    AtomAnswer, DistanceMode, ExecutionStream, TemporalActivationMode, TemporalAtoms,
    TemporalPullLoopAdmission, TemporalPullLoopScope,
};
use tl_mltl::AtomCellKey;
use tl_syntax::formula::discrete::{DiscreteExtent, DiscreteGraphLimits};

use super::super::check::{carried_atom_refusal, stopped_refusal, ProtocolCheckRequest};
use super::super::refusal::{fault, ModelCheckRefusal};
use super::*;

type ProtocolWalk<'a, 'm, M> = CheckedProtocolWalk<'a, 'm, M, ProtocolCheckRequest<'a>>;
type LoopObservation<'a, 'r> =
    CompleteLoopObservation<'a, ProtocolCheckRequest<'r>, ProtocolTransition>;

pub(in crate::model_check) enum BoundedWitnessError {
    Refusal(ModelCheckRefusal),
    Allocation,
}

impl From<ModelCheckRefusal> for BoundedWitnessError {
    fn from(refusal: ModelCheckRefusal) -> Self {
        Self::Refusal(refusal)
    }
}

/// Replay the chosen concrete path under its original checked request. The
/// lasso's graph and fairness remain the responsibility of ProtocolRun.
#[implements("FR-1097-AC-11")]
pub(in crate::model_check) fn close_bounded_protocol_witness<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    request: &ProtocolCheckRequest<'_>,
    counterexample: &TemporalCounterexample<ProtocolTransition>,
    ctx: &mut EvalContext<'_>,
) -> Result<(), BoundedWitnessError> {
    let ModelCheckItem::Clause { clause, letters } = request.item else {
        return Err(fault("bounded-protocol-witness-item").into());
    };
    let prepared = letters
        .prepared_clause()
        .filter(|prepared| std::ptr::eq(prepared.clause(), clause))
        .ok_or_else(|| fault("bounded-protocol-witness-preparation"))?;
    let instance = counterexample
        .over_binding
        .as_ref()
        .ok_or_else(|| fault("bounded-protocol-witness-binding"))?;
    let lasso = counterexample
        .lasso
        .as_ref()
        .filter(|lasso| !lasso.terminal_stutter && lasso.terminal_stutter_delay.is_none())
        .ok_or_else(|| fault("bounded-protocol-witness-loop"))?;
    let mut walk = CheckedProtocolWalk::start(
        request,
        system,
        letters,
        instance,
        counterexample.initial_state,
        ctx,
    )
    .map_err(|error| path_failure(letters, error))?;
    for step in &counterexample.prefix {
        if step.delay.is_some() {
            return Err(fault("bounded-protocol-witness-delay").into());
        }
        walk.advance(&step.transition, &step.post_state, ctx)
            .map_err(|error| path_failure(letters, error))?;
    }
    let binding = TemporalProductBinding {
        instance,
        captures: &[],
        identity: TemporalBindingIdentity::new(0),
        context: TemporalBindingContext {
            stream: ExecutionStream {
                extent: DiscreteExtent::Open { origin: 0 },
                origin: 0,
                cutoff: None,
                active: true,
            },
            distance: DistanceMode::Counted,
            activation: match clause.activation() {
                Activation::Origin => TemporalActivationMode::Origin,
                Activation::Each { .. } => TemporalActivationMode::Each,
            },
        },
        limits: TemporalLimits {
            max_states: request.limits.max_automaton_states,
            max_marks: u64::MAX,
            max_work: u64::MAX,
            max_past_positions: u64::MAX,
        },
        negated: true,
    };
    let product = TemporalProduct::prepare(
        prepared,
        ExecutionRegistryIdentity::new(0),
        PreparedFormulaIdentity::new(0),
        PreparationLimits {
            graph: DiscreteGraphLimits {
                max_nodes: u64::MAX,
                max_atom_slots: u64::MAX,
                max_work: u64::MAX,
            },
            max_work: u64::MAX,
            max_plan_bytes: u64::MAX,
        },
        binding,
        ctx,
    )
    .map_err(|error| visit_failure(letters, error.into(), binding.limits.max_states, ctx))?;
    walk.with_zero_count_loop(lasso.entry, ctx, |proof, ctx| {
        Witness {
            product,
            letters,
            guard: matches!(clause.activation(), Activation::Each { guarded: true }),
            capture_site: clause.capture_site(),
        }
        .close(&walk, lasso.entry, &proof, ctx)
    })
    .map_err(|error| path_failure(letters, error))?
    .ok_or_else(|| fault("bounded-protocol-witness-counted-loop"))?
}

struct Branch {
    state: Rc<TemporalState>,
    entry: Option<Rc<TemporalState>>,
    captures: Option<Rc<[Value]>>,
}

struct Witness<'a, 's, 'm> {
    product: TemporalProduct<'a, 's, 'm>,
    letters: &'a dyn ModelLetters,
    guard: bool,
    capture_site: CaptureSite,
}

impl Witness<'_, '_, '_> {
    fn close<M: MemoryModel>(
        &self,
        walk: &ProtocolWalk<'_, '_, M>,
        entry: usize,
        proof: &LoopObservation<'_, '_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), BoundedWitnessError> {
        let end = walk.edges().len();
        let admitted = proof
            .protocol_admission()
            .ok_or_else(|| fault("bounded-protocol-loop-admission"))?;
        if !std::ptr::eq(admitted.original_request(), proof.original_request())
            || !std::ptr::eq(admitted.ordered_edges(), &walk.edges()[entry..])
        {
            return Err(fault("bounded-protocol-loop-request").into());
        }
        let mut branches = LeasedVec::on_budget(ctx.builder()).map_err(stopped_refusal)?;
        self.open_visit(walk, 0, entry, None, &mut branches, ctx)?;
        for index in 1..end {
            let mut next = LeasedVec::on_budget(ctx.builder()).map_err(stopped_refusal)?;
            for branch in branches.drain() {
                self.open_visit(walk, index, entry, Some(&branch), &mut next, ctx)?;
            }
            branches = next;
        }
        if branches.is_empty() {
            return Err(fault("bounded-protocol-witness-predecessor").into());
        }
        let entry = position(entry)?;
        let end_position = position(end)?;
        let cancel = ctx.bounds().cancel().clone();
        for branch in branches.as_slice() {
            let (authority, instance, observation) = walk
                .observation(end)
                .map_err(|error| path_failure(self.letters, error))?;
            let target = branch
                .entry
                .as_deref()
                .ok_or_else(|| fault("bounded-protocol-loop-target"))?;
            self.product
                .adapter
                .progress_materialized(
                    self.letters,
                    authority,
                    instance,
                    observation,
                    TemporalPositionRead::Progress {
                        captures: branch.captures.as_deref().unwrap_or(&[]),
                    },
                    end_position,
                    ctx,
                    |program, atoms| {
                        let visit = TemporalVisit {
                            position: end_position,
                            progressed: true,
                            counted_edge: false,
                            active: false,
                            closure: TemporalClosure::Loop { target },
                        };
                        let mut source = ClosingSource {
                            atoms,
                            property: program.property_key(),
                            root: self.product.root,
                            binding: self.product.binding.identity,
                            context: self.product.binding.context,
                            target,
                            entry,
                            closing: end_position,
                            proof,
                            admitted: false,
                        };
                        let branches = program.advance_pull_checked_loop(
                            self.product.binding.identity,
                            &branch.state,
                            visit,
                            &mut source,
                            self.product.binding.limits,
                            Some(&CallerCancel(&cancel)),
                        )?;
                        if !source.admitted
                            || branches
                                .iter()
                                .any(|branch| branch.loop_target.as_ref() != Some(target))
                        {
                            return Err(TemporalError::InvalidClosure.into());
                        }
                        Ok(branches)
                    },
                )
                .map_err(|error| {
                    visit_failure(
                        self.letters,
                        progress_failure(error),
                        self.product.binding.limits.max_states,
                        ctx,
                    )
                })?;
        }
        Ok(())
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "the checked path and retained branch have separate owners"
    )]
    fn open_visit<M: MemoryModel>(
        &self,
        walk: &ProtocolWalk<'_, '_, M>,
        index: usize,
        entry: usize,
        previous: Option<&Branch>,
        output: &mut LeasedVec<Branch>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), BoundedWitnessError> {
        let (authority, instance, observation) = walk
            .observation(index)
            .map_err(|error| path_failure(self.letters, error))?;
        let position = position(index)?;
        let counted_edge = index
            .checked_sub(1)
            .and_then(|edge| walk.edges().get(edge))
            .is_none_or(ProtocolTransition::counts);
        let each = self.product.binding.context.activation == TemporalActivationMode::Each;
        let waiting =
            each && previous.is_none_or(|branch| branch.state.is_waiting_for_activation());
        let captures = previous.and_then(|branch| branch.captures.as_deref());
        let cancel = ctx.bounds().cancel().clone();
        let progress = self
            .product
            .adapter
            .progress_materialized(
                self.letters,
                authority,
                instance,
                observation,
                TemporalPositionRead::Liveness {
                    guard: waiting && self.guard,
                    initialize_captures: match self.capture_site {
                        CaptureSite::Never => false,
                        CaptureSite::Origin => previous.is_none(),
                        CaptureSite::Activations => waiting || previous.is_none(),
                    },
                    captures,
                },
                position,
                ctx,
                |program, atoms| {
                    let eligible = atoms.activation_eligible().unwrap_or(true);
                    let mut advance = |active| {
                        let visit = TemporalVisit {
                            position,
                            progressed: true,
                            counted_edge,
                            active,
                            closure: TemporalClosure::Open,
                        };
                        match previous {
                            Some(branch) => program.advance_pull_for_binding_cancellable(
                                self.product.binding.identity,
                                &branch.state,
                                visit,
                                atoms,
                                self.product.binding.limits,
                                &CallerCancel(&cancel),
                            ),
                            None => program.initial_pull_for_binding_cancellable(
                                self.product.root,
                                self.product.binding.identity,
                                self.product.binding.context,
                                visit,
                                atoms,
                                self.product.binding.limits,
                                &CallerCancel(&cancel),
                            ),
                        }
                    };
                    let mut transitions = advance(!each && previous.is_none())?;
                    if waiting && eligible {
                        let activated = advance(true)?;
                        transitions
                            .try_reserve(activated.len())
                            .map_err(|_| TemporalError::Allocation)?;
                        transitions.extend(activated);
                    }
                    Ok(transitions)
                },
            )
            .map_err(|error| {
                visit_failure(
                    self.letters,
                    progress_failure(error),
                    self.product.binding.limits.max_states,
                    ctx,
                )
            })?;
        let captures = progress
            .captures
            .map(|(_, values)| Rc::<[Value]>::from(values));
        for transition in progress.transitions {
            let waiting = transition.state.is_waiting_for_activation();
            let state = Rc::new(transition.state);
            let entry = if index == entry {
                Some(Rc::clone(&state))
            } else {
                previous.and_then(|branch| branch.entry.clone())
            };
            let captures = previous
                .and_then(|branch| branch.captures.clone())
                .or_else(|| {
                    (!waiting || self.capture_site == CaptureSite::Origin)
                        .then(|| captures.clone())
                        .flatten()
                });
            output
                .push(Branch {
                    state,
                    entry,
                    captures,
                })
                .map_err(stopped_refusal)?;
        }
        Ok(())
    }
}

struct ClosingSource<'a, 'read, 'owner, 'r> {
    atoms: &'a mut TemporalPositionAtoms<'read, 'owner>,
    property: tl_mltl::discrete::PreparedPropertyKey,
    root: u64,
    binding: TemporalBindingIdentity,
    context: TemporalBindingContext,
    target: &'a TemporalState,
    entry: u64,
    closing: u64,
    proof: &'a LoopObservation<'a, 'r>,
    admitted: bool,
}

impl TemporalAtoms for ClosingSource<'_, '_, '_, '_> {
    type Error = TemporalRowError;

    fn read(&mut self, key: AtomCellKey) -> Result<AtomAnswer, Self::Error> {
        self.atoms.read(key)
    }
}

impl TemporalPullLoopAdmission for ClosingSource<'_, '_, '_, '_> {
    fn admits(&mut self, scope: &TemporalPullLoopScope<'_>) -> bool {
        let visit = scope.closing_visit();
        let admitted = !self.admitted
            && scope.property() == self.property
            && scope.root() == self.root
            && scope.binding() == self.binding
            && scope.context() == self.context
            && std::ptr::eq(scope.target(), self.target)
            && scope.target_position() == self.entry
            && scope.closing_position() == self.closing
            && visit.progressed
            && !visit.active
            && !scope.counted_edge()
            && u64::try_from(self.proof.ordered_edges().len()).ok()
                == self.closing.checked_sub(self.entry);
        self.admitted = admitted;
        admitted
    }
}

fn position(index: usize) -> Result<u64, ModelCheckRefusal> {
    u64::try_from(index).map_err(|_| fault("bounded-protocol-witness-position"))
}

fn path_failure(letters: &dyn ModelLetters, error: ProtocolWalkError) -> ModelCheckRefusal {
    match error {
        ProtocolWalkError::Binding(error) => carried_atom_refusal(letters.c4_stop(error)),
        ProtocolWalkError::Initial(error) => ModelCheckRefusal::Protocol(error),
        ProtocolWalkError::Key(error) => carried_atom_refusal(error.into()),
        ProtocolWalkError::Storage(stop) => stopped_refusal(stop),
        ProtocolWalkError::Stopped(stop) => carried_atom_refusal(AtomStop::Stopped(*stop)),
        ProtocolWalkError::Expansion(ModelKeyExpansionError::Expansion(error))
        | ProtocolWalkError::Report(error) => ModelCheckRefusal::StateUnobservable(error),
        ProtocolWalkError::Expansion(ModelKeyExpansionError::Key(error)) => {
            ModelCheckRefusal::KeyConstruction(error)
        }
        _ => fault("bounded-protocol-witness-path"),
    }
}

fn visit_failure(
    letters: &dyn ModelLetters,
    error: TemporalProductError,
    max_states: u64,
    ctx: &EvalContext<'_>,
) -> BoundedWitnessError {
    let refusal = match error {
        TemporalProductError::Read(
            TemporalRowError::Observation(error)
            | TemporalRowError::Activation(error)
            | TemporalRowError::Captures(error)
            | TemporalRowError::Read { source: error, .. },
        ) => carried_atom_refusal(letters.c4_stop(error)),
        TemporalProductError::Read(TemporalRowError::Stopped(stop)) => stopped_refusal(stop),
        TemporalProductError::Temporal(TemporalError::StateLimit) => {
            let stop = fsl_foundation::stop_record::StopRecord::search_limit(
                fsl_foundation::Setting::ModelCheckMaxAutomatonStates.name(),
                max_states,
                u128::from(max_states) + 1,
            );
            ModelCheckRefusal::StateUnobservable(ExpansionFailure::Stopped(stop))
        }
        TemporalProductError::Temporal(
            TemporalError::Allocation | TemporalError::PastMemoryLimit,
        )
        | TemporalProductError::Read(TemporalRowError::Allocation(_)) => {
            return BoundedWitnessError::Allocation;
        }
        TemporalProductError::Temporal(TemporalError::Cancelled) => match ctx.poll() {
            Err(stop) => ModelCheckRefusal::StateUnobservable(ExpansionFailure::Stopped(*stop)),
            Ok(()) => fault("bounded-protocol-witness-cancellation"),
        },
        _ => fault("bounded-protocol-witness-progression"),
    };
    refusal.into()
}
