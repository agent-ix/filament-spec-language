// SPDX-License-Identifier: AGPL-3.0-or-later
//! A bounded exact query and its original native model for qualification.

use filament_checked::model::temporal::{CheckedTemporalClauseNode, FormulaNodeId};
#[cfg(feature = "test-support")]
use filament_exact::ValueType;
use filament_exact::{
    length_amount, Integer, Needed, PhysicalStop, Rational, Stop, StorageLease, Value,
};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_foundation::diagnostic::EncodingRefusal;
use ix_trace_rs::implements;

use crate::automaton::BoundedKind;
use crate::context::EvalContext;
use crate::model_subject::{AtomStop, ModelInstance, ModelLetters};
use crate::simulation::model::{
    ClauseOutcome, LettersPreparationError, ModelFinding, ModelSimState, ModelSystem,
    SymbolicSubject, UndefinedContract,
};
use crate::simulation::{
    ExpansionFailure, StateKey, StateKeyError, SubjectSystem, TransitionSystem,
};
use crate::temporal::{AtomReading, UndefinedCause};

use super::expression::ExactKind;
use super::layout::{decimal_selector, FieldSort, StateCopy, StateLayout};

/// An exact numerical family used by a checked model query.
#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExactModelFamily {
    /// A reduced numerator and positive denominator.
    Rational,
    /// A coefficient and a decimal scale.
    Decimal,
}

#[cfg(feature = "test-support")]
impl ExactModelFamily {
    const fn kind(self) -> ExactKind {
        match self {
            Self::Rational => ExactKind::Rational,
            Self::Decimal => ExactKind::Decimal,
        }
    }

    const fn index(self) -> usize {
        match self {
            Self::Rational => 0,
            Self::Decimal => 1,
        }
    }
}

/// Exact-frame use and test-only qualification evidence for a rendered query.
/// Provider admission owns translation authorization.
#[derive(Default)]
pub(super) struct ExactModelFootprint {
    has_exact_fields: bool,
    #[cfg(feature = "test-support")]
    predicate_nodes: [Option<usize>; 2],
}

impl ExactModelFootprint {
    pub(super) fn record_exact_field(&mut self) {
        self.has_exact_fields = true;
    }

    #[cfg(feature = "test-support")]
    pub(super) fn record_predicate(&mut self, kind: &ValueType, node: usize) {
        let family = match kind {
            ValueType::Rational(_) => ExactModelFamily::Rational,
            ValueType::Decimal(_) => ExactModelFamily::Decimal,
            _ => return,
        };
        self.predicate_nodes[family.index()].get_or_insert(node);
    }

    pub(super) fn has_exact_fields(&self) -> bool {
        self.has_exact_fields
    }
}

/// One supported SMT model constant, decoded without approximation.
#[derive(Debug)]
pub enum ExactModelValue {
    /// A Boolean constant, including end and presence flags.
    Bool(bool),
    /// An Int constant, including Decimal representation selectors.
    Int(Integer),
    /// An exact Real numeral represented as a reduced Rational.
    Real(Rational),
}

/// Qualification-only query bytes and the one original model they describe.
pub struct ExactModelQuery<'a> {
    pub(super) bytes: Vec<u8>,
    pub(super) depth: u64,
    pub(super) cover: u64,
    pub(super) shape: BoundedKind,
    pub(super) atom: FormulaNodeId,
    pub(super) node: &'a CheckedTemporalClauseNode,
    pub(super) instance: ModelInstance,
    #[cfg(feature = "test-support")]
    pub(super) footprint: ExactModelFootprint,
    pub(super) layout: StateLayout,
    pub(super) symbolic: SymbolicSubject<'a>,
    pub(super) system: ModelSystem<'a>,
}

/// A verified native step and the complete key of the reached state.
#[derive(Debug)]
pub struct ExactModelStep {
    /// Native operation identity and arguments.
    pub transition: ModelTransition,
    /// Canonical native post-state identity.
    pub post_state: StateKey,
}

/// State-only failure observed on the native prefix, before any formula rejection.
#[derive(Debug)]
pub enum ExactModelUndefined {
    /// The checked state atom actually evaluated undefined.
    Atom {
        /// The live position and exact state key where the read failed.
        position: u64,
        /// The native state's complete identity.
        state: StateKey,
        /// The checked atom.
        atom: FormulaNodeId,
        /// Original undefinedness cause.
        cause: UndefinedCause,
    },
    /// A transition contract actually evaluated undefined.
    Contract {
        /// The live position where the contract failed.
        position: u64,
        /// The native state's complete identity.
        state: StateKey,
        /// The native contract identity and cause.
        contract: UndefinedContract,
    },
}

/// A replay candidate, derived from agreement with the native operations.
#[derive(Debug)]
pub struct ExactModelPrefix {
    /// The chosen original initial row.
    pub initial_state: usize,
    /// The one admitted claim instance.
    pub instance: ModelInstance,
    /// Steps to the definedness failure, cover or actual terminal.
    pub steps: Vec<ExactModelStep>,
    /// A native definedness failure, if it superseded formula rejection.
    pub undefined: Option<ExactModelUndefined>,
    _storage: StorageLease,
}

/// A solver trace could not be recovered as a native bounded candidate.
#[derive(Debug)]
pub enum ExactModelFailure {
    /// An active symbol, live flag or native row disagreed with the query.
    Model {
        /// The first mismatching solver copy.
        position: u64,
    },
    /// The ordinary model's preparation or expansion ended.
    Expansion(ExpansionFailure),
    /// Native storage, work or interruption stopped recovery.
    Stopped(Stop),
    /// Native observation preparation stopped or refused.
    Letters(LettersPreparationError),
    /// A checked atom refused, stopped or was unobservable.
    Atom {
        /// Position of the original checked read.
        position: u64,
        /// Typed native failure or stop from that read.
        cause: AtomStop,
    },
    /// A native contract refused, preserving its source outcome.
    Contract {
        /// Position of the contract observation.
        position: u64,
        /// The native non-undefined outcome.
        cause: std::sync::Arc<ClauseOutcome>,
    },
    /// An earlier rejection needs a native terminal, but the endpoint's
    /// successor set is undecided.
    TerminalContract {
        /// The endpoint whose expansion did not establish terminality.
        position: u64,
        /// The original undecided contract finding.
        finding: Box<ModelFinding>,
    },
    /// Native state identity could not be constructed.
    StateKey(StateKeyError),
    /// An enabled native operation had no canonical identity.
    TransitionKey(EncodingRefusal),
}

impl From<Stop> for ExactModelFailure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl ExactModelQuery<'_> {
    /// The canonical solver input of this exact attempt.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Qualification evidence naming the first rendered state field of this
    /// family in canonical layout order.
    #[cfg(feature = "test-support")]
    pub fn first_exact_field(&self, family: ExactModelFamily) -> Option<(&str, &str)> {
        self.layout
            .objects()
            .iter()
            .zip(&self.symbolic.objects)
            .find_map(|(layout, object)| {
                layout
                    .fields()
                    .iter()
                    .find(|field| field.sort() == &FieldSort::Exact(family.kind()))
                    .map(|field| (object.key.as_str(), field.name()))
            })
    }

    /// Qualification evidence naming the first rendered predicate node of this
    /// family in reader order.
    #[cfg(feature = "test-support")]
    pub fn first_exact_predicate_node(&self, family: ExactModelFamily) -> Option<usize> {
        self.footprint.predicate_nodes[family.index()]
    }

    /// Recover the first native bounded counterexample of the supplied model.
    /// The lookup reads already decoded, distinct model definitions. It accepts
    /// the canonical printed names from this query. A valid short nonterminal
    /// trace yields no candidate. The caller must still use ordinary replay.
    /// # Errors
    /// A malformed live trace or a typed native failure or stop.
    #[implements("FR-315-AC-67", "FR-315-AC-68")]
    pub fn recover<'m>(
        &self,
        lookup: impl Fn(&str) -> Option<&'m ExactModelValue>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<ExactModelPrefix>, ExactModelFailure> {
        let last = self.check_live(&lookup, ctx)?;
        let mut initial = None;
        for (index, state) in self
            .system
            .initial_states(ctx)
            .map_err(ExactModelFailure::Expansion)?
            .iter()
            .enumerate()
        {
            if self.matches_at(0, state, &lookup, ctx)? {
                initial = Some((index, state.clone()));
                break;
            }
        }
        let (initial_state, mut state) = initial.ok_or(ExactModelFailure::Model { position: 0 })?;
        let count = usize::try_from(last).unwrap_or(usize::MAX);
        let capacity = count
            .checked_mul(std::mem::size_of::<ExactModelStep>())
            .ok_or(Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }))?;
        let held = ctx.builder().reserve(length_amount(capacity))?;
        let mut steps = Vec::new();
        steps.try_reserve_exact(count).map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: capacity,
            })
        })?;
        let letters = self
            .system
            .clause_letters_with_context(self.node, ctx)
            .map_err(ExactModelFailure::Letters)?;
        let mut formula_rejected = false;
        let mut eventual_hit = false;
        for position in 0..=last {
            ctx.bounds().poll()?;
            let mut rejected_here = false;
            if !formula_rejected && position <= self.cover {
                let read_failure = |cause| ExactModelFailure::Atom { position, cause };
                let observed = self.system.atom_state(&state);
                letters
                    .begin_position(&observed, ctx)
                    .map_err(read_failure)?;
                match letters
                    .atom(self.atom, &self.instance, &observed, ctx)
                    .map_err(read_failure)?
                {
                    AtomReading::Undefined(cause) => {
                        let state = self.native_key(&state, ctx)?;
                        let undefined = ExactModelUndefined::Atom {
                            position,
                            state,
                            atom: self.atom,
                            cause,
                        };
                        return Ok(Some(self.prefix(
                            initial_state,
                            steps,
                            Some(undefined),
                            held,
                        )));
                    }
                    AtomReading::False if matches!(self.shape, BoundedKind::Always) => {
                        rejected_here = true;
                    }
                    AtomReading::True if matches!(self.shape, BoundedKind::Eventually) => {
                        eventual_hit = true;
                    }
                    AtomReading::False | AtomReading::True => {}
                }
            }
            if formula_rejected && position == self.cover {
                return Ok(Some(self.prefix(initial_state, steps, None, held)));
            }
            ctx.begin_dispatch()?;
            let expanded = self
                .system
                .successors(&state, ctx)
                .map_err(ExactModelFailure::Expansion)?;
            let finding = first_contract_failure(&expanded.findings);
            if let Some(finding) = finding.filter(|_| !formula_rejected) {
                if let Some(contract) = finding.undefined_contract() {
                    let state = self.native_key(&state, ctx)?;
                    let undefined = ExactModelUndefined::Contract {
                        position,
                        state,
                        contract,
                    };
                    return Ok(Some(self.prefix(
                        initial_state,
                        steps,
                        Some(undefined),
                        held,
                    )));
                }
                if let Some(cause) = finding.retained_refused_evaluation() {
                    return Err(ExactModelFailure::Contract { position, cause });
                }
            }
            formula_rejected |= rejected_here
                || (position == self.cover
                    && self.shape == BoundedKind::Eventually
                    && !eventual_hit);
            if formula_rejected && position == self.cover {
                return Ok(Some(self.prefix(initial_state, steps, None, held)));
            }
            if position == last {
                let terminal = expanded.successors.is_empty();
                if terminal && last < self.cover {
                    if let Some(finding) = finding {
                        return Err(ExactModelFailure::TerminalContract {
                            position,
                            finding: Box::new(finding.clone()),
                        });
                    }
                }
                if last < self.depth && !terminal {
                    return Err(ExactModelFailure::Model {
                        position: position + 1,
                    });
                }
                // The first end letter is false. It can refute `always`
                // within its cover, and it closes an unmet `eventually`.
                if terminal && last < self.depth && last < self.cover {
                    formula_rejected |= self.shape == BoundedKind::Always || !eventual_hit;
                }
                if !formula_rejected || (last < self.cover && !terminal) {
                    return Ok(None);
                }
                return Ok(Some(self.prefix(initial_state, steps, None, held)));
            }
            let next = position + 1;
            let (following, step) = self.follow(next, expanded.successors, &lookup, ctx)?;
            state = following;
            steps.push(step);
        }
        Ok(None)
    }

    fn prefix(
        &self,
        initial_state: usize,
        steps: Vec<ExactModelStep>,
        undefined: Option<ExactModelUndefined>,
        held: StorageLease,
    ) -> ExactModelPrefix {
        ExactModelPrefix {
            initial_state,
            instance: self.instance.clone(),
            steps,
            undefined,
            _storage: held,
        }
    }

    fn native_key(
        &self,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<StateKey, ExactModelFailure> {
        self.system
            .encoded_state_key(state, self.system.identity_limits(), ctx)
            .map_err(ExactModelFailure::StateKey)
    }

    fn check_live<'m>(
        &self,
        lookup: &impl Fn(&str) -> Option<&'m ExactModelValue>,
        ctx: &EvalContext<'_>,
    ) -> Result<u64, ExactModelFailure> {
        let mut last = 0;
        let mut ended = false;
        for position in 0..=self.depth {
            ctx.bounds().poll()?;
            match lookup(&format!("h{position}")) {
                Some(ExactModelValue::Bool(true)) if position > 0 => ended = true,
                Some(ExactModelValue::Bool(false)) if !ended => last = position,
                _ => return Err(ExactModelFailure::Model { position }),
            }
            if !ended && !self.complete_row(position, lookup, ctx)? {
                return Err(ExactModelFailure::Model { position });
            }
        }
        Ok(last)
    }

    fn complete_row<'m>(
        &self,
        position: u64,
        lookup: &impl Fn(&str) -> Option<&'m ExactModelValue>,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, Stop> {
        let copy = StateCopy::at(position);
        for object in self.layout.objects() {
            for field in object.fields() {
                ctx.bounds().poll()?;
                let value =
                    |suffix| lookup(&StateLayout::constant_name(&copy, object, field, suffix));
                let sort_agrees = matches!(
                    (field.sort(), value("")),
                    (FieldSort::Bool, Some(ExactModelValue::Bool(_)))
                        | (FieldSort::Int(_), Some(ExactModelValue::Int(_)))
                        | (FieldSort::Exact(_), Some(ExactModelValue::Real(_)))
                );
                if !sort_agrees
                    || (field.is_optional()
                        && !matches!(value(".present"), Some(ExactModelValue::Bool(_))))
                    || (field.sort() == &FieldSort::Exact(ExactKind::Decimal)
                        && !matches!(value(".repr"), Some(ExactModelValue::Int(_))))
                {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn matches_at<'m>(
        &self,
        position: u64,
        state: &ModelSimState,
        lookup: &impl Fn(&str) -> Option<&'m ExactModelValue>,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, Stop> {
        if !state.state().extents.is_empty() {
            return Ok(false);
        }
        let copy = StateCopy::at(position);
        for (object_index, (object, symbol)) in self
            .layout
            .objects()
            .iter()
            .zip(&self.symbolic.objects)
            .enumerate()
        {
            let Some(held) = state
                .state()
                .populations
                .get(&symbol.population)
                .and_then(|objects| objects.get(symbol.key.as_str()))
            else {
                return Ok(false);
            };
            if held.type_identity != symbol.type_key {
                return Ok(false);
            }
            for (index, (field, symbol)) in object.fields().iter().zip(&symbol.fields).enumerate() {
                ctx.bounds().poll()?;
                let expected = held.fields.get(&symbol.key).map(|value| &**value);
                let value =
                    |suffix| lookup(&StateLayout::constant_name(&copy, object, field, suffix));
                if field.is_optional()
                    && !matches!(value(".present"), Some(ExactModelValue::Bool(found)) if *found == expected.is_some())
                {
                    return Ok(false);
                }
                let same = match (expected, value("")) {
                    (None, _) => field.is_optional(),
                    (Some(Value::Boolean(expected)), Some(ExactModelValue::Bool(found))) => {
                        expected == found
                    }
                    (Some(Value::Integer(expected)), Some(ExactModelValue::Int(found))) => {
                        expected == found
                    }
                    (Some(Value::Enum(expected)), Some(ExactModelValue::Int(found))) => {
                        found == &Integer::from(u64::from(expected.rank()))
                    }
                    (Some(Value::Rational(expected)), Some(ExactModelValue::Real(found))) => {
                        expected == found
                    }
                    (Some(Value::Decimal(expected)), Some(ExactModelValue::Real(found))) => {
                        let selector = decimal_selector(
                            &self.symbolic,
                            (object_index, index),
                            expected,
                            ctx.bounds(),
                        )?;
                        matches!((selector, value(".repr")), (Some(row), Some(ExactModelValue::Int(found))) if *found == Integer::from(row))
                            && expected
                                .normalized()
                                .to_rational(ctx.bounds(), ctx.builder())?
                                == *found
                    }
                    _ => false,
                };
                if !same {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn follow<'m>(
        &self,
        position: u64,
        successors: Vec<(ModelTransition, ModelSimState)>,
        lookup: &impl Fn(&str) -> Option<&'m ExactModelValue>,
        ctx: &EvalContext<'_>,
    ) -> Result<(ModelSimState, ExactModelStep), ExactModelFailure> {
        let identity = self.system.identity_limits();
        let mut matching: Option<(Vec<u8>, ExactModelStep, ModelSimState)> = None;
        for (transition, state) in successors {
            if !self.matches_at(position, &state, lookup, ctx)? {
                continue;
            }
            let bytes = self
                .system
                .encoded_transition_key(&transition, identity)
                .map_err(ExactModelFailure::TransitionKey)?;
            let post_state = self.native_key(&state, ctx)?;
            if matching.as_ref().is_none_or(|(previous, step, _)| {
                (bytes.as_slice(), post_state.as_bytes())
                    < (previous.as_slice(), step.post_state.as_bytes())
            }) {
                matching = Some((
                    bytes,
                    ExactModelStep {
                        transition,
                        post_state,
                    },
                    state,
                ));
            }
        }
        let (_, step, state) = matching.ok_or(ExactModelFailure::Model { position })?;
        Ok((state, step))
    }
}

/// Precondition disjuncts are read before postconditions, preserving native
/// order within each class of findings.
fn first_contract_failure(findings: &[ModelFinding]) -> Option<&ModelFinding> {
    findings
        .iter()
        .find(|finding| {
            matches!(
                finding,
                ModelFinding::ContractUndetermined {
                    candidate: None,
                    ..
                }
            )
        })
        .or_else(|| {
            findings
                .iter()
                .find(|finding| matches!(finding, ModelFinding::ContractUndetermined { .. }))
        })
}
