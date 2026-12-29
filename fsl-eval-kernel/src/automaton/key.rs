// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-338 "Canonical translation state" (ADR-018 LA-2, §12): the canonical
//! key of a property-automaton state, and the safety translation of the two
//! items EN-1 decides today, a TP-1 clause `always holds(A)` and FR-124's
//! deadlock-freedom item `always holds(not deadlocked)`.
//!
//! An [`AutomatonStateKey`] is the RFC 8785 canonical UTF-8 octets of
//! `["filament.automaton-state-key/v1", context, state]`, written by
//! `filament-canonical`'s one encoder. `context` is `[root, profile, activation,
//! binding]` ([`StateContext`]); `state` is one closed alternative of the
//! translation's structural algebra. For a safety item it is `["safety",
//! branches]`: the viable elementary configurations of the formula itself,
//! each `[obligations, past, windows, acceptance]`. The key is a function of
//! these facts alone, never of the order states were reached, and no graph
//! index enters it.
//!
//! The safety shape above describes [`SafetyTranslation`]. The general
//! [`PropertyAutomaton::state_key`] encoder uses the same outer discriminator
//! and a context for the automaton kind, subject algebra, lowered formula and
//! activation, followed by the reached translation configuration.
//!
//! Both items here are `G a` over one current atom. Reading a letter expands
//! the carried root: the atom is discharged when it holds and removes the
//! branch otherwise, and `G a` is carried to the next position. So the
//! translation has exactly two states, the carried root ([`SafetyState::
//! Carried`], `["safety",[[[[[],"positive"]],[],[],[]]]]`) and the one
//! rejecting state ([`SafetyState::Rejected`], `["safety",[]]`), which is
//! absorbing. Neither formula has a past, interval or least-fixed-point
//! occurrence, so `past`, `windows` and `acceptance` are empty in every state,
//! and an imported key with a member there resolves in no occurrence of the
//! formula. The other forms of FR-338's algebra (bounded, TP-3 with
//! intervals, Büchi) belong to the EN-1 phases that decide them; a clause of
//! another shape is not translated here.
//!
//! [`SafetyStates`] is the general `["safety", branches]` algebra of any
//! unbounded-profile clause over an ordinary or a protocol subject (the
//! subject selects the past-window and finite `F`/`U` acceptance forms):
//! obligations, past memory, interval windows and
//! acceptance membership (`key_state.rs`), which it writes sorted and admits
//! by resolving every member in the clause's formula.

use filament_canonical::{Limits, Node, NodeRef};
use filament_checked::model::protocol::ProtocolNodeId;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::{
    Activation, CheckedTemporalClause, FormulaNode, FormulaNodeId, TemporalProfile, UnaryTemporal,
};
use filament_exact::NodeKey;
use filament_semantic_value::fairness::PropertyForm;
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::provenance::OccurrenceKey;
use ix_trace_rs::implements;
use std::sync::Arc;

use super::capture_vector::{safety_lanes_enc, CapturedLane};
use super::key_state::{safety_enc, Configuration, FormulaShape, Polarity, Reader};
use crate::{Canonicalizer, Enc};
use fsl_foundation::diagnostic::EncodingRefusal;

/// The discriminator of a key's octet encoding (not a digest domain).
pub const AUTOMATON_STATE_KEY_V1: &str = "filament.automaton-state-key/v1";

/// The root of the derived deadlock-freedom item's context.
const DEADLOCK_FREEDOM: &str = "deadlock-freedom";
const RACE_FREEDOM: &str = "race-freedom";
/// The leading member of an invariant item's root (FR-338, FR-951).
const INVARIANT: &str = "invariant";

/// FR-338's `AutomatonStateKey`: the complete canonical octets of one
/// automaton state under its context. Equality compares complete octets;
/// order is ascending unsigned lexicographic octet order.
///
/// A [`SafetyTranslation`] builds a key by encoding one of its states or by
/// admitting octets against its context. [`PropertyAutomaton::state_key`](super::PropertyAutomaton::state_key)
/// uses the same type for reached bounded, safety and liveness states.
/// [`AutomatonStateKey::imported`]
/// wraps octets read from a certificate as they arrived: such a key is
/// unadmitted, and a checker admits it against its own context before it
/// is used for membership.
#[derive(Clone, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct AutomatonStateKey(pub(super) Arc<[u8]>);

impl std::fmt::Debug for AutomatonStateKey {
    /// The key's octets as text: a key is canonical UTF-8 JSON.
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_tuple("AutomatonStateKey")
            .field(&String::from_utf8_lossy(&self.0))
            .finish()
    }
}

impl AutomatonStateKey {
    /// The octets of a key as a certificate carried them, not yet admitted.
    pub fn imported(octets: Vec<u8>) -> Self {
        Self(Arc::from(octets))
    }

    /// The key's canonical UTF-8 octets.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}

/// The one FR-338 envelope writer used by every automaton representation.
/// Form-specific translators only supply their checked context and typed
/// state algebra; they do not define another byte-key scheme.
#[implements("FR-338-AC-4")]
pub fn canonical_state_key(
    context: &Enc,
    state: Enc,
    max_bytes: u64,
) -> Result<AutomatonStateKey, filament_canonical::Error> {
    canonical_key_value(&canonical_state_key_value(context, state), max_bytes)
}

/// The FR-338 envelope value, shared by the writer and product-key callers.
pub fn canonical_state_key_value(context: &Enc, state: Enc) -> Enc {
    Enc::Array(vec![
        Enc::text(AUTOMATON_STATE_KEY_V1),
        context.clone(),
        state,
    ])
}

/// Encode an already assembled FR-338 key value with the shared bounded
/// canonical writer.
#[implements("FR-338-AC-4")]
pub fn canonical_key_value(
    value: &Enc,
    max_bytes: u64,
) -> Result<AutomatonStateKey, filament_canonical::Error> {
    Canonicalizer::default()
        .to_vec(value, Limits::new(max_bytes))
        .map(|octets| AutomatonStateKey(Arc::from(octets)))
}

/// The root of a [`StateContext`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ContextRoot {
    /// An authored clause, by its checked occurrence: `[node, role,
    /// ordinal]`.
    Clause(OccurrenceKey),
    /// The derived deadlock-freedom item: `["deadlock-freedom"]`.
    DeadlockFreedom,
    /// The derived race-freedom item (FR-224): `["race-freedom"]`.
    RaceFreedom,
    /// An invariant item (FR-951), by its `state`/`state_clause` node and
    /// `claim` occurrence: `["invariant", node, role, ordinal]`.
    Invariant(OccurrenceKey),
    /// A protocol repeat's loop-invariant item, by checked repeat node.
    LoopInvariant(ProtocolNodeId),
    /// A protocol repeat's loop-termination item, by checked repeat node.
    LoopTermination(ProtocolNodeId),
}

/// A context's activation: `"origin"` or `"each"` for a bounded monitor,
/// `"each-when"` for an `on each` activation with a `when` condition under
/// any profile, `"each"` for an unguarded infinite-trace TP-4 `on each`
/// clause, `"infinite"` otherwise.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ContextActivation {
    /// A bounded monitor activated at the origin.
    Origin,
    /// A bounded monitor activated at each position, or an unguarded
    /// infinite-trace TP-4 clause with `on each`.
    Each,
    /// An infinite-trace automaton.
    Infinite,
    /// An `on each` activation with a `when` condition (FR-338 "Guarded `on
    /// each` activation"), under any profile.
    EachWhen,
    /// An `on origin` step-reading clause over an `on each` protocol:
    /// one obligation bound to each started instance.
    EachActivate,
}

impl ContextActivation {
    /// The activation's spelling in a key.
    #[implements("FR-338-AC-27")]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Origin => "origin",
            Self::Each => "each",
            Self::Infinite => "infinite",
            Self::EachWhen => "each-when",
            Self::EachActivate => "each-activate",
        }
    }
}

/// One entry of a context's binding: a parameter node of the item and the
/// complete typed value bound to it.
#[derive(Clone, Debug)]
pub struct ContextBinding {
    /// The parameter's checked node.
    pub parameter: NodeKey,
    /// The value it is bound to, written in FSpec FR-181's typed canonical
    /// form.
    pub value: ContextBindingValue,
}

/// FR-338 distinguishes over-instance keys from ordinary typed arguments.
#[derive(Clone, Debug)]
pub enum ContextBindingValue {
    /// A concrete over instance, identified by its actual authored key.
    Instance(String),
    /// An ordinary argument in the complete FR-181 typed canonical form.
    Value(Enc),
}

impl ContextBinding {
    /// Bind an actual checked over parameter to its concrete instance key.
    pub fn instance(parameter: NodeKey, key: impl Into<String>) -> Self {
        Self {
            parameter,
            value: ContextBindingValue::Instance(key.into()),
        }
    }

    /// Bind an ordinary argument already encoded in FR-181's typed canonical form.
    pub fn value(parameter: NodeKey, value: Enc) -> Self {
        Self {
            parameter,
            value: ContextBindingValue::Value(value),
        }
    }
}

/// FR-338's key context `[root, profile, activation, binding]`. It does not
/// copy the model subject: the certificate request binds the subject.
#[derive(Clone, Debug)]
pub struct StateContext {
    /// The item's root.
    pub root: ContextRoot,
    /// The admitted temporal profile.
    pub profile: TemporalProfile,
    /// The activation.
    pub activation: ContextActivation,
    /// The item's concrete binding, in the item's binding order; `[]` for a
    /// parameter-free item.
    pub binding: Vec<ContextBinding>,
}

impl StateContext {
    /// Encode only the context fields supplied by the caller, under the
    /// canonical identity byte limit. This codec derives no monitor state,
    /// formula admission, occurrence, binding or activation.
    ///
    /// # Errors
    ///
    /// [`KeyRefusal::Canonical`] when the complete context exceeds `max_bytes`.
    #[implements("FR-338-AC-4")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn canonical_bytes(&self, max_bytes: u64) -> Result<Vec<u8>, KeyRefusal> {
        filament_canonical::to_vec(&self.enc(), Limits::new(max_bytes))
            .map_err(|error| KeyRefusal::canonical_error(&error, max_bytes))
    }

    /// The derived deadlock-freedom item's context: `[["deadlock-freedom"],
    /// "filament.temporal.infinite-trace/v1", "infinite", []]`.
    pub fn deadlock_freedom() -> Self {
        Self {
            root: ContextRoot::DeadlockFreedom,
            profile: TemporalProfile::InfiniteTrace,
            activation: ContextActivation::Infinite,
            binding: Vec::new(),
        }
    }

    /// The derived race-freedom item's context: `[["race-freedom"],
    /// "filament.temporal.infinite-trace/v1", "infinite", []]`.
    pub fn race_freedom() -> Self {
        Self {
            root: ContextRoot::RaceFreedom,
            profile: TemporalProfile::InfiniteTrace,
            activation: ContextActivation::Infinite,
            binding: Vec::new(),
        }
    }

    /// An invariant item's context (FR-338, FR-951): `[["invariant", node,
    /// role, ordinal], "filament.temporal.infinite-trace/v1", "infinite",
    /// []]`, with `occurrence` the invariant's `state`/`state_clause` node
    /// and `claim` occurrence. The invariant quantifies over the state's
    /// objects inside its letter, so it binds nothing.
    pub fn invariant(occurrence: OccurrenceKey) -> Self {
        Self {
            root: ContextRoot::Invariant(occurrence),
            profile: TemporalProfile::InfiniteTrace,
            activation: ContextActivation::Infinite,
            binding: Vec::new(),
        }
    }

    /// A protocol repeat's loop-invariant item.
    pub fn loop_invariant(repeat: ProtocolNodeId) -> Self {
        Self {
            root: ContextRoot::LoopInvariant(repeat),
            profile: TemporalProfile::InfiniteTrace,
            activation: ContextActivation::Infinite,
            binding: Vec::new(),
        }
    }

    /// A protocol repeat's loop-termination item.
    pub fn loop_termination(repeat: ProtocolNodeId) -> Self {
        Self {
            root: ContextRoot::LoopTermination(repeat),
            profile: TemporalProfile::InfiniteTrace,
            activation: ContextActivation::Infinite,
            binding: Vec::new(),
        }
    }

    /// The context of `clause` at `occurrence` under `binding`: its profile
    /// and activation are the checked clause's own.
    pub fn clause(
        clause: &CheckedTemporalClause,
        occurrence: OccurrenceKey,
        binding: Vec<ContextBinding>,
    ) -> Self {
        Self::clause_with_property_form(clause, occurrence, binding, None)
    }

    /// The context of an FSL source clause, retaining its checked source
    /// property classification alongside the provider evaluator projection.
    pub fn clause_from_source(
        node: &CheckedTemporalClauseNode,
        occurrence: OccurrenceKey,
        binding: Vec<ContextBinding>,
    ) -> Self {
        let clause = node.clause();
        Self::clause_with_property_form(clause, occurrence, binding, node.clause().property_form())
    }

    fn clause_with_property_form(
        clause: &CheckedTemporalClause,
        occurrence: OccurrenceKey,
        binding: Vec<ContextBinding>,
        property_form: Option<PropertyForm>,
    ) -> Self {
        let profile = clause.profile();
        // An unguarded infinite-trace TP-4 `on each` clause is keyed under
        // "each" (`["each-buchi", phase, branch]`).
        let each_buchi = profile == TemporalProfile::InfiniteTrace
            && clause.activation() == (Activation::Each { guarded: false })
            && is_tp4_with_property_form(clause, property_form);
        let activation = match (profile.is_bounded(), clause.activation()) {
            (_, Activation::Each { guarded: true }) => ContextActivation::EachWhen,
            (false, _) if each_buchi => ContextActivation::Each,
            (false, _) => ContextActivation::Infinite,
            (true, Activation::Origin) => ContextActivation::Origin,
            (true, Activation::Each { .. }) => ContextActivation::Each,
        };
        Self {
            root: ContextRoot::Clause(occurrence),
            profile,
            activation,
            binding,
        }
    }

    /// The context's encoding tree and its canonical octets, which an
    /// admitted key's context must equal.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn encoded(&self, max_bytes: u64) -> Result<(Enc, Vec<u8>), KeyRefusal> {
        let context = self.enc();
        let octets = filament_canonical::to_vec(&context, Limits::new(max_bytes))
            .map_err(|error| KeyRefusal::canonical_error(&error, max_bytes))?;
        Ok((context, octets))
    }

    fn enc(&self) -> Enc {
        let root = match &self.root {
            ContextRoot::Clause(occurrence) => Enc::Array(vec![
                node_enc(occurrence.node()),
                Enc::text(occurrence.origin().role().as_str()),
                Enc::text(occurrence.origin().ordinal().to_string()),
            ]),
            ContextRoot::DeadlockFreedom => Enc::Array(vec![Enc::text(DEADLOCK_FREEDOM)]),
            ContextRoot::RaceFreedom => Enc::Array(vec![Enc::text(RACE_FREEDOM)]),
            ContextRoot::Invariant(occurrence) => Enc::Array(vec![
                Enc::text(INVARIANT),
                node_enc(occurrence.node()),
                Enc::text(occurrence.origin().role().as_str()),
                Enc::text(occurrence.origin().ordinal().to_string()),
            ]),
            ContextRoot::LoopInvariant(repeat) => Enc::Array(vec![
                Enc::text("loop-invariant"),
                Enc::text(repeat.index().to_string()),
            ]),
            ContextRoot::LoopTermination(repeat) => Enc::Array(vec![
                Enc::text("loop-termination"),
                Enc::text(repeat.index().to_string()),
            ]),
        };
        let binding = self
            .binding
            .iter()
            .map(|entry| {
                Enc::Array(vec![
                    node_enc(&entry.parameter),
                    match &entry.value {
                        ContextBindingValue::Instance(key) => {
                            Enc::Array(vec![Enc::text("instance"), Enc::text(key)])
                        }
                        ContextBindingValue::Value(value) => value.clone(),
                    },
                ])
            })
            .collect();
        Enc::Array(vec![
            root,
            Enc::text(self.profile.identity()),
            Enc::text(self.activation.as_str()),
            Enc::Array(binding),
        ])
    }
}

/// FR-322's NodeId object.
fn node_enc(node: &NodeKey) -> Enc {
    Enc::Node(node.clone())
}

/// A state of a [`SafetyTranslation`].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum SafetyState {
    /// The root `G a` is carried: `["safety",[[[[[],"positive"]],[],[],[]]]]`.
    Carried,
    /// The unique rejecting state, `["safety",[]]`; absorbing.
    Rejected,
}

impl SafetyState {
    /// Apply one input letter to a safety state.
    pub fn read(before: Option<Self>, holds: bool) -> Self {
        match before {
            Some(SafetyState::Rejected) => SafetyState::Rejected,
            None | Some(SafetyState::Carried) if holds => SafetyState::Carried,
            None | Some(SafetyState::Carried) => SafetyState::Rejected,
        }
    }

    /// Whether the state rejects.
    pub const fn is_rejecting(self) -> bool {
        matches!(self, Self::Rejected)
    }

    fn enc(self) -> Enc {
        let branches = match self {
            Self::Carried => vec![Enc::Array(vec![
                Enc::Array(vec![root_obligation()]),
                Enc::Array(Vec::new()),
                Enc::Array(Vec::new()),
                Enc::Array(Vec::new()),
            ])],
            Self::Rejected => Vec::new(),
        };
        Enc::Array(vec![Enc::text("safety"), Enc::Array(branches)])
    }
}

/// The root occurrence `[[], "positive"]`.
fn root_obligation() -> Enc {
    Enc::Array(vec![Enc::Array(Vec::new()), Enc::text("positive")])
}

/// What a [`SafetyTranslation`] translates.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SafetyItem {
    /// A TP-1 clause `always holds(A)`, with its `holds` atom.
    ReachableInvariant {
        /// The clause's `holds` atom.
        atom: FormulaNodeId,
    },
    /// FR-124's deadlock-freedom item, `always holds(not deadlocked)`.
    DeadlockFreedom,
    /// FR-224's race-freedom item, `always holds(not raced)`.
    RaceFreedom,
    /// FR-951's invariant item, `always holds(I)`, with `I` the invariant's
    /// letter: its checked body true for every object of the state whose
    /// type conforms to its context type.
    StateInvariant,
    /// FR-730's invariant obligation for one protocol repeat.
    LoopInvariant,
    /// FR-730's termination obligation for one protocol repeat.
    LoopTermination,
}

/// A clause this module does not translate.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("the clause is not a form with a canonical translation: a reachable invariant `always holds(A)` under infinite-trace, or a bounded `eventually[0,u]` or `always[0,u]` over one `holds(A)` on origin")]
pub struct NotTranslated;

/// Why octets are not admitted as a key of a translation's context, or a key
/// could not be encoded (FR-338 admission negatives).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum KeyRefusal {
    /// Canonical encoding or reading stopped under the caller identity budget.
    #[error(transparent)]
    Canonical(#[from] EncodingRefusal),
    /// The octets are not one JSON value within the identity byte budget.
    #[error("the key is not one JSON value within the identity byte budget")]
    Malformed,
    /// The octets are JSON but not their own RFC 8785 encoding.
    #[error("the key is not its own RFC 8785 canonical encoding")]
    NotCanonical,
    /// The outer array is not `[discriminator, context, state]`.
    #[error("the key is not a three-member array")]
    Shape,
    /// The discriminator is not `filament.automaton-state-key/v1`.
    #[error("the key's discriminator is not {AUTOMATON_STATE_KEY_V1}")]
    Discriminator,
    /// The context is not this item's: another clause, profile, activation
    /// or binding.
    #[error("the key's context is not this item's")]
    ForeignContext,
    /// The state's tag is not a state alternative of FR-338's algebra.
    #[error("the state tag {0:?} is not a state alternative")]
    UnknownTag(String),
    /// The state is an alternative of another form than this item's.
    #[error("the state alternative {0:?} is not this item's form")]
    WrongForm(String),
    /// A state member is missing, extra, or of the wrong JSON type.
    #[error("the state has a missing, extra or mistyped member")]
    Members,
    /// An unsigned integer is not a canonical decimal string in the u64
    /// domain.
    #[error("{0:?} is not a canonical unsigned decimal string")]
    Decimal(String),
    /// A set is unsorted or holds a duplicate.
    #[error("a set is unsorted or holds a duplicate")]
    Order,
    /// A member names no occurrence of the item's formula with the matching
    /// operator, polarity and bounds.
    #[error("a member resolves in no occurrence of the item's formula")]
    Unresolved,
    /// The state is well formed but is not a state of this translation.
    #[error("the state is not a state of this item's translation")]
    Unreachable,
    /// The state is well formed and resolves, but is not in FR-338's normal
    /// form: a branch an obligation-free branch subsumes, or acceptance
    /// membership that disagrees with what is carried.
    #[error("the state is not in FR-338's normal form")]
    NonNormal,
    /// The key exceeds the identity byte budget or a bound value has no
    /// typed canonical form.
    #[error("the key has no canonical encoding within the identity byte budget")]
    Encoding,
}

impl KeyRefusal {
    /// Preserve the canonical writer's refusal and the caller's byte limit.
    #[implements("FR-259-AC-7")]
    pub fn canonical_error(error: &filament_canonical::Error, max_bytes: u64) -> Self {
        Self::Canonical(EncodingRefusal::of(
            error,
            IdentityLimits {
                input_bytes: max_bytes,
            },
        ))
    }

    /// Preserve the canonical reader's refusal and the caller's byte limit.
    #[implements("FR-259-AC-7", "FR-259-AC-8")]
    pub fn read_error(error: filament_canonical::ReadError, max_bytes: u64) -> Self {
        match error {
            filament_canonical::ReadError::Limit(limit) => Self::Canonical(EncodingRefusal::Limit(
                fsl_foundation::diagnostic::LimitExceeded::new(
                    fsl_foundation::Setting::IdentityInputBytes,
                    max_bytes,
                    u128::from(limit.required),
                ),
            )),
            filament_canonical::ReadError::Allocation { requested } => {
                Self::Canonical(EncodingRefusal::Allocation { requested })
            }
            _ => Self::Malformed,
        }
    }
}

/// The canonical safety translation of one item under one context
/// (FR-338): the automaton both EN-1 and the core's closure checker read.
#[derive(Clone, Debug)]
pub struct SafetyTranslation {
    item: SafetyItem,
    /// The context, and its canonical octets, which an admitted key's
    /// context must equal.
    context: Enc,
    context_octets: Arc<[u8]>,
    max_bytes: u64,
}

impl SafetyTranslation {
    /// The translation of the deadlock-freedom item.
    ///
    /// # Errors
    ///
    /// [`KeyRefusal::Canonical`] when the context does not encode within the
    /// identity byte budget.
    pub fn deadlock_freedom() -> Result<Self, KeyRefusal> {
        Self::deadlock_freedom_with_limits(IdentityLimits::default())
    }

    /// Construct this translation under the explicit canonical identity allowance.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn deadlock_freedom_with_limits(identity: IdentityLimits) -> Result<Self, KeyRefusal> {
        Self::new_with_limits(
            SafetyItem::DeadlockFreedom,
            &StateContext::deadlock_freedom(),
            identity,
        )
    }

    /// The translation of the race-freedom item.
    ///
    /// # Errors
    ///
    /// [`KeyRefusal::Canonical`] when the context does not encode within the
    /// identity byte budget.
    pub fn race_freedom() -> Result<Self, KeyRefusal> {
        Self::race_freedom_with_limits(IdentityLimits::default())
    }

    /// Construct this translation under the explicit canonical identity allowance.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn race_freedom_with_limits(identity: IdentityLimits) -> Result<Self, KeyRefusal> {
        Self::new_with_limits(
            SafetyItem::RaceFreedom,
            &StateContext::race_freedom(),
            identity,
        )
    }

    /// The translation of the invariant item whose `state`/`state_clause`
    /// node and `claim` occurrence is `occurrence` (FR-338, FR-951).
    ///
    /// # Errors
    ///
    /// [`KeyRefusal::Canonical`] when the context does not encode within the
    /// identity byte budget.
    pub fn state_invariant(occurrence: OccurrenceKey) -> Result<Self, KeyRefusal> {
        Self::state_invariant_with_limits(occurrence, IdentityLimits::default())
    }

    /// Construct this translation under the explicit canonical identity allowance.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn state_invariant_with_limits(
        occurrence: OccurrenceKey,
        identity: IdentityLimits,
    ) -> Result<Self, KeyRefusal> {
        Self::new_with_limits(
            SafetyItem::StateInvariant,
            &StateContext::invariant(occurrence),
            identity,
        )
    }

    /// The safety-state key translation for a protocol repeat's invariant.
    pub fn loop_invariant(repeat: ProtocolNodeId) -> Result<Self, KeyRefusal> {
        Self::loop_invariant_with_limits(repeat, IdentityLimits::default())
    }

    /// Construct this translation under the explicit canonical identity allowance.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn loop_invariant_with_limits(
        repeat: ProtocolNodeId,
        identity: IdentityLimits,
    ) -> Result<Self, KeyRefusal> {
        Self::new_with_limits(
            SafetyItem::LoopInvariant,
            &StateContext::loop_invariant(repeat),
            identity,
        )
    }

    /// The safety-state key translation for a protocol repeat's termination.
    pub fn loop_termination(repeat: ProtocolNodeId) -> Result<Self, KeyRefusal> {
        Self::loop_termination_with_limits(repeat, IdentityLimits::default())
    }

    /// Construct this translation under the explicit canonical identity allowance.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn loop_termination_with_limits(
        repeat: ProtocolNodeId,
        identity: IdentityLimits,
    ) -> Result<Self, KeyRefusal> {
        Self::new_with_limits(
            SafetyItem::LoopTermination,
            &StateContext::loop_termination(repeat),
            identity,
        )
    }

    /// The translation of the TP-1 clause `clause` under `context`.
    ///
    /// # Errors
    ///
    /// [`TranslationRefusal::NotTranslated`] when the clause is not `always
    /// holds(A)` under infinite-trace or `context` names another profile;
    /// [`TranslationRefusal::Key`] when the context does not encode.
    pub fn reachable_invariant(
        clause: &CheckedTemporalClause,
        context: &StateContext,
    ) -> Result<Self, TranslationRefusal> {
        Self::reachable_invariant_with_limits(clause, context, IdentityLimits::default())
    }

    /// Construct this translation under the explicit canonical identity allowance.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn reachable_invariant_with_limits(
        clause: &CheckedTemporalClause,
        context: &StateContext,
        identity: IdentityLimits,
    ) -> Result<Self, TranslationRefusal> {
        let atom =
            invariant_atom(clause).ok_or(TranslationRefusal::NotTranslated(NotTranslated))?;
        if clause.profile() != TemporalProfile::InfiniteTrace
            || context.profile != clause.profile()
            || context.activation != ContextActivation::Infinite
        {
            return Err(TranslationRefusal::NotTranslated(NotTranslated));
        }
        Self::new_with_limits(SafetyItem::ReachableInvariant { atom }, context, identity)
            .map_err(TranslationRefusal::Key)
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn new_with_limits(
        item: SafetyItem,
        context: &StateContext,
        identity: IdentityLimits,
    ) -> Result<Self, KeyRefusal> {
        let max_bytes = identity.input_bytes;
        let (context, context_octets) = context.encoded(max_bytes)?;
        let context_octets: Arc<[u8]> = context_octets.into();
        Ok(Self {
            item,
            // State-key writes reuse the immutable context. `canonical_state_key`
            // clones this value into each envelope; sharing keeps that clone a
            // reference-count bump instead of copying the full context tree.
            context: Enc::shared_admitted(context, Arc::clone(&context_octets)),
            context_octets,
            max_bytes,
        })
    }

    /// What the translation translates.
    pub const fn item(&self) -> SafetyItem {
        self.item
    }

    /// The state after reading a position whose atom is `holds`, from
    /// `before`, or from the initial root obligation when `before` is
    /// `None` (position zero).
    pub fn read(&self, before: Option<SafetyState>, holds: bool) -> SafetyState {
        SafetyState::read(before, holds)
    }

    /// The canonical key of `state` under this translation's context.
    ///
    /// # Errors
    ///
    /// [`KeyRefusal::Canonical`] when the key exceeds the identity byte
    /// budget; no truncated key is produced.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn key(&self, state: SafetyState) -> Result<AutomatonStateKey, KeyRefusal> {
        canonical_state_key(&self.context, state.enc(), self.max_bytes)
            .map_err(|error| KeyRefusal::canonical_error(&error, self.max_bytes))
    }

    /// Admit `octets` as a key of this translation's context, refusing every
    /// FR-338 admission negative before the key is used for membership.
    ///
    /// # Errors
    ///
    /// The first [`KeyRefusal`] the octets meet.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn admit(&self, octets: &[u8]) -> Result<(AutomatonStateKey, SafetyState), KeyRefusal> {
        admit_envelope(&self.context_octets, self.max_bytes, octets, |state| {
            self.state(state)
        })
    }

    /// The safety state `body` encodes. `#[string_edge]`: reads an imported
    /// key's state tag by its wire spelling.
    #[ix_trace_rs::string_edge]
    fn state(&self, body: NodeRef<'_>) -> Result<SafetyState, KeyRefusal> {
        let Node::Array(mut items) = body.node() else {
            return Err(KeyRefusal::Members);
        };
        let tag = match items.next().map(|tag| tag.node()) {
            Some(Node::String(tag)) => tag,
            _ => return Err(KeyRefusal::Members),
        };
        match tag {
            "safety" => {}
            "bounded" | "accept" | "reject" | "buchi" | "guarded-buchi" | "each-buchi" => {
                return Err(KeyRefusal::WrongForm(tag.to_owned()))
            }
            other => return Err(KeyRefusal::UnknownTag(other.to_owned())),
        }
        let [branches] = exactly(items).ok_or(KeyRefusal::Members)?;
        let Node::Array(branches) = branches.node() else {
            return Err(KeyRefusal::Members);
        };
        let mut carried = 0_usize;
        let mut count = 0_usize;
        let mut previous: Option<Vec<u8>> = None;
        for branch in branches {
            ascending(&mut previous, canonical(branch, self.max_bytes)?)?;
            count += 1;
            if self.configuration(branch)? {
                carried += 1;
            }
        }
        match (count, carried) {
            (0, _) => Ok(SafetyState::Rejected),
            (1, 1) => Ok(SafetyState::Carried),
            _ => Err(KeyRefusal::Unreachable),
        }
    }

    /// Check one elementary configuration `[obligations, past, windows,
    /// acceptance]`; whether it is exactly the carried root.
    fn configuration(&self, branch: NodeRef<'_>) -> Result<bool, KeyRefusal> {
        let Node::Array(members) = branch.node() else {
            return Err(KeyRefusal::Members);
        };
        let [obligations, past, windows, acceptance] =
            exactly(members).ok_or(KeyRefusal::Members)?;
        for fact in [past, windows, acceptance] {
            let Node::Array(mut entries) = fact.node() else {
                return Err(KeyRefusal::Members);
            };
            // Neither translated formula has a past, interval or
            // least-fixed-point occurrence for an entry to name.
            if entries.next().is_some() {
                return Err(KeyRefusal::Unresolved);
            }
        }
        let Node::Array(obligations) = obligations.node() else {
            return Err(KeyRefusal::Members);
        };
        let mut previous: Option<Vec<u8>> = None;
        let mut root = false;
        for obligation in obligations {
            ascending(&mut previous, canonical(obligation, self.max_bytes)?)?;
            root |= self.obligation(obligation)?;
        }
        if !root {
            // An obligation-free branch is true; `G a` never reaches it.
            return Err(KeyRefusal::Unreachable);
        }
        Ok(true)
    }

    /// Check one obligation `[o, s]`; it must be the carried root `G a`,
    /// the formula's one signed occurrence a state carries.
    fn obligation(&self, obligation: NodeRef<'_>) -> Result<bool, KeyRefusal> {
        let Node::Array(members) = obligation.node() else {
            return Err(KeyRefusal::Members);
        };
        let members: Vec<NodeRef<'_>> = members.collect();
        let (path, polarity) = match members.as_slice() {
            [path, polarity] => (*path, *polarity),
            // An interval obligation: neither formula has an interval.
            [path, polarity, _, _] => {
                self.path(*path)?;
                self.polarity(*polarity)?;
                return Err(KeyRefusal::Unresolved);
            }
            _ => return Err(KeyRefusal::Members),
        };
        let path = self.path(path)?;
        let positive = self.polarity(polarity)?;
        if path.is_empty() && positive {
            Ok(true)
        } else {
            Err(KeyRefusal::Unresolved)
        }
    }

    /// An occurrence path: canonical decimal operand positions.
    fn path(&self, path: NodeRef<'_>) -> Result<Vec<u64>, KeyRefusal> {
        let Node::Array(steps) = path.node() else {
            return Err(KeyRefusal::Members);
        };
        steps
            .map(|step| match step.node() {
                Node::String(text) => decimal(text),
                _ => Err(KeyRefusal::Members),
            })
            .collect()
    }

    /// A polarity; whether it is positive.
    fn polarity(&self, polarity: NodeRef<'_>) -> Result<bool, KeyRefusal> {
        match polarity.node() {
            Node::String("positive") => Ok(true),
            Node::String("negative") => Ok(false),
            _ => Err(KeyRefusal::Members),
        }
    }
}

/// Admit `octets` as one key under the context whose canonical octets are
/// `context_octets`: every envelope refusal, then `read` of the state body.
pub fn admit_envelope<T>(
    context_octets: &[u8],
    max_bytes: u64,
    octets: &[u8],
    read: impl FnOnce(NodeRef<'_>) -> Result<T, KeyRefusal>,
) -> Result<(AutomatonStateKey, T), KeyRefusal> {
    let document = filament_canonical::read(octets, max_bytes)
        .map_err(|error| KeyRefusal::read_error(error, max_bytes))?;
    if canonical(document.root(), max_bytes)? != octets {
        return Err(KeyRefusal::NotCanonical);
    }
    let Node::Array(items) = document.root().node() else {
        return Err(KeyRefusal::Shape);
    };
    let [discriminator, context, state] = exactly(items).ok_or(KeyRefusal::Shape)?;
    if !matches!(discriminator.node(), Node::String(AUTOMATON_STATE_KEY_V1)) {
        return Err(KeyRefusal::Discriminator);
    }
    if canonical(context, max_bytes)? != context_octets {
        return Err(KeyRefusal::ForeignContext);
    }
    let state = read(state)?;
    Ok((AutomatonStateKey(Arc::from(octets)), state))
}

fn is_tp4_with_property_form(
    clause: &CheckedTemporalClause,
    property_form: Option<PropertyForm>,
) -> bool {
    property_form.map_or_else(
        || {
            FormulaShape::of(clause.formula(), Polarity::Positive)
                .is_some_and(|shape| shape.is_liveness())
        },
        |form| form == PropertyForm::Liveness,
    )
}

/// The formula shape of a clause [`SafetyStates`] translates: an
/// infinite-trace safety clause with no timed interval and within the path
/// bound. A TP-4 clause is keyed by [`BuchiStates`](super::BuchiStates)
/// instead.
fn safety_shape(clause: &CheckedTemporalClause) -> Option<FormulaShape> {
    safety_shape_with_property_form(clause, None)
}

fn safety_shape_with_property_form(
    clause: &CheckedTemporalClause,
    property_form: Option<PropertyForm>,
) -> Option<FormulaShape> {
    if clause.profile() != TemporalProfile::InfiniteTrace
        || is_tp4_with_property_form(clause, property_form)
    {
        return None;
    }
    FormulaShape::of(clause.formula(), Polarity::Positive)
}

/// Whether [`SafetyStates::clause`] translates `clause`, under any context
/// of its profile.
pub fn is_safety_translated(clause: &CheckedTemporalClause) -> bool {
    safety_shape(clause).is_some()
}

/// Whether the source clause's evaluator projection translates as safety,
/// retaining the FSL-owned property-form classification when present.
pub fn is_safety_translated_from_source(node: &CheckedTemporalClauseNode) -> bool {
    let clause = node.clause();
    safety_shape_with_property_form(clause, node.clause().property_form()).is_some()
}

/// The kind of subject a clause ranges over: FR-338 fixes its past-window
/// and acceptance forms by it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SubjectKind {
    /// An ordinary operation subject: every step counts.
    Ordinary,
    /// A protocol subject (ADR-027): steps count by kind.
    Protocol,
}

/// The safety translation of a checked clause whose states carry the whole
/// `["safety", branches]` algebra (FR-338): obligations, past memory, interval
/// windows and acceptance membership, resolved in the clause's own formula.
///
/// [`SafetyTranslation`] is the two-state special case EN-1 decides for
/// `always holds(A)`. This type writes and admits the keys of any
/// configuration set the checked formula can reach, but does not itself
/// decide which sets a run reaches.
#[derive(Clone, Debug)]
pub struct SafetyStates {
    context: Enc,
    context_octets: Vec<u8>,
    max_bytes: u64,
    shape: FormulaShape,
    subject: SubjectKind,
    capture_nodes: Vec<NodeKey>,
}

impl SafetyStates {
    /// Select the protocol-derived `each-activate` context after subject
    /// resolution establishes that an `on origin` clause scopes step reads
    /// to each newly started instance. The original checked clause supplies
    /// the same formula, binding and profile.
    #[implements("FR-338-AC-27")]
    pub fn with_each_activate(mut self) -> Result<Self, KeyRefusal> {
        let Enc::Array(context) = &mut self.context else {
            return Err(KeyRefusal::Shape);
        };
        let activation = context.get_mut(2).ok_or(KeyRefusal::Shape)?;
        *activation = Enc::text(ContextActivation::EachActivate.as_str());
        self.context_octets =
            filament_canonical::to_vec(&self.context, Limits::new(self.max_bytes))
                .map_err(|error| KeyRefusal::canonical_error(&error, self.max_bytes))?;
        Ok(self)
    }

    /// Record the read capture parameter nodes in source declaration order.
    /// The package resolver supplies these structural identities; initializer
    /// expression nodes cannot stand in for capture parameter nodes.
    pub fn with_capture_nodes(mut self, nodes: Vec<NodeKey>) -> Self {
        self.capture_nodes = nodes;
        self
    }

    /// Read capture parameter nodes, in source declaration order.
    pub fn capture_nodes(&self) -> &[NodeKey] {
        &self.capture_nodes
    }

    /// Encode the conjunction of independent capture-reading activations.
    /// A vector is carried on every obligation; alternatives within one
    /// activation stay alternatives rather than becoming separate claims.
    /// Unsupported past/window facts are refused instead of losing capture
    /// identity. A caller can test [`super::capture_vector::capture_lanes_supported`] first.
    #[implements("FR-338-AC-27")]
    pub fn key_lanes(&self, lanes: &[CapturedLane]) -> Result<AutomatonStateKey, KeyRefusal> {
        if lanes.iter().any(|lane| {
            !lane
                .captures
                .values
                .iter()
                .map(|(node, _)| node)
                .eq(self.capture_nodes.iter())
        }) {
            return Err(KeyRefusal::Unresolved);
        }
        let lanes: Vec<_> = lanes
            .iter()
            .map(|lane| CapturedLane {
                branches: lane
                    .branches
                    .iter()
                    .map(|branch| self.shape.capture_configuration(branch))
                    .collect(),
                captures: lane.captures.clone(),
            })
            .collect();
        canonical_state_key(
            &self.context,
            safety_lanes_enc(&lanes, self.max_bytes)?,
            self.max_bytes,
        )
        .map_err(|error| KeyRefusal::canonical_error(&error, self.max_bytes))
    }

    /// Admit a key against activation vectors independently re-derived by
    /// the checker. A different vector is a foreign state of this product.
    #[implements("FR-338-AC-27")]
    pub fn admit_lanes(
        &self,
        octets: &[u8],
        lanes: &[CapturedLane],
    ) -> Result<AutomatonStateKey, KeyRefusal> {
        admit_envelope(&self.context_octets, self.max_bytes, octets, |_| Ok(()))?;
        let expected = self.key_lanes(lanes)?;
        if expected.as_bytes() != octets {
            return Err(KeyRefusal::Unreachable);
        }
        Ok(expected)
    }

    /// The states of the unbounded-profile clause `clause` over a `subject`
    /// under `context`.
    ///
    /// # Errors
    ///
    /// [`TranslationRefusal::NotTranslated`] when the clause is under a
    /// profile other than infinite-trace, is a liveness clause,
    /// holds a timed interval, has more operand paths than the path bound,
    /// or `context` names another profile; [`TranslationRefusal::Key`] when
    /// the context does not encode.
    pub fn clause(
        clause: &CheckedTemporalClause,
        context: &StateContext,
        subject: SubjectKind,
    ) -> Result<Self, TranslationRefusal> {
        Self::clause_with_limits(clause, context, subject, IdentityLimits::default())
    }

    /// Build safety states under the caller's canonical identity allowance.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn clause_with_limits(
        clause: &CheckedTemporalClause,
        context: &StateContext,
        subject: SubjectKind,
        identity: IdentityLimits,
    ) -> Result<Self, TranslationRefusal> {
        Self::clause_with_property_form(clause, context, subject, None, identity)
    }

    /// Build safety states from the paired FSL source clause so its checked
    /// property-form classification remains authoritative.
    pub fn clause_from_source(
        node: &CheckedTemporalClauseNode,
        context: &StateContext,
        subject: SubjectKind,
    ) -> Result<Self, TranslationRefusal> {
        Self::clause_from_source_with_limits(node, context, subject, IdentityLimits::default())
    }

    /// Retain source classification under the caller canonical identity allowance.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn clause_from_source_with_limits(
        node: &CheckedTemporalClauseNode,
        context: &StateContext,
        subject: SubjectKind,
        identity: IdentityLimits,
    ) -> Result<Self, TranslationRefusal> {
        let clause = node.clause();
        Self::clause_with_property_form(
            clause,
            context,
            subject,
            node.clause().property_form(),
            identity,
        )
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn clause_with_property_form(
        clause: &CheckedTemporalClause,
        context: &StateContext,
        subject: SubjectKind,
        property_form: Option<PropertyForm>,
        identity: IdentityLimits,
    ) -> Result<Self, TranslationRefusal> {
        let not_translated = || TranslationRefusal::NotTranslated(NotTranslated);
        if context.profile != clause.profile() {
            return Err(not_translated());
        }
        let shape =
            safety_shape_with_property_form(clause, property_form).ok_or_else(not_translated)?;
        let max_bytes = identity.input_bytes;
        let (context, context_octets) = context
            .encoded(max_bytes)
            .map_err(TranslationRefusal::Key)?;
        Ok(Self {
            context,
            context_octets,
            max_bytes,
            shape,
            subject,
            capture_nodes: Vec::new(),
        })
    }

    /// The maximum canonical state-key byte length for this context.
    pub const fn max_key_bytes(&self) -> u64 {
        self.max_bytes
    }

    /// The canonical key of the state whose viable configurations are
    /// `branches`, in any order and with any set order inside them: every
    /// set is written sorted and duplicate-free.
    ///
    /// # Errors
    ///
    /// [`KeyRefusal::Canonical`] when the key exceeds the identity byte
    /// budget; no truncated key is produced. Any other [`KeyRefusal`] when the
    /// facts, after the earliest-deadline, furthest-extent, offset-union and
    /// obligation-free-subsumption normalization, are a state this context
    /// would refuse.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn key(&self, branches: &[Configuration]) -> Result<AutomatonStateKey, KeyRefusal> {
        let key = canonical_state_key(
            &self.context,
            safety_enc(branches, self.max_bytes)?,
            self.max_bytes,
        )
        .map_err(|error| KeyRefusal::canonical_error(&error, self.max_bytes))?;
        // A key is written only if this context would admit it back.
        self.admit(key.as_bytes())?;
        Ok(key)
    }

    /// Admit `octets` as a safety key of this clause's context, resolving
    /// every member in its formula, and return the configurations it holds.
    ///
    /// # Errors
    ///
    /// The first [`KeyRefusal`] the octets meet.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn admit(
        &self,
        octets: &[u8],
    ) -> Result<(AutomatonStateKey, Vec<Configuration>), KeyRefusal> {
        admit_envelope(&self.context_octets, self.max_bytes, octets, |state| {
            self.state(state)
        })
    }

    /// The configurations `body` encodes. `#[string_edge]`: reads an
    /// imported key's state tag by its wire spelling.
    #[ix_trace_rs::string_edge]
    fn state(&self, body: NodeRef<'_>) -> Result<Vec<Configuration>, KeyRefusal> {
        let Node::Array(mut items) = body.node() else {
            return Err(KeyRefusal::Members);
        };
        let tag = match items.next().map(|tag| tag.node()) {
            Some(Node::String(tag)) => tag,
            _ => return Err(KeyRefusal::Members),
        };
        match tag {
            "safety" => {}
            "bounded" | "accept" | "reject" | "buchi" | "guarded-buchi" | "each-buchi" => {
                return Err(KeyRefusal::WrongForm(tag.to_owned()))
            }
            other => return Err(KeyRefusal::UnknownTag(other.to_owned())),
        }
        let [branches] = exactly(items).ok_or(KeyRefusal::Members)?;
        Reader {
            shape: &self.shape,
            max_bytes: self.max_bytes,
            subject: self.subject,
            boolean_obligations: false,
        }
        .branches(branches)
    }
}

/// Why a clause has no [`SafetyTranslation`].
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TranslationRefusal {
    /// The clause is not a reachable invariant.
    #[error(transparent)]
    NotTranslated(NotTranslated),
    /// The context does not encode.
    #[error(transparent)]
    Key(KeyRefusal),
}

/// The `holds` atom of a TP-1 clause `always holds(A)`.
pub fn invariant_atom(clause: &CheckedTemporalClause) -> Option<FormulaNodeId> {
    let formula = clause.formula();
    let FormulaNode::Unary {
        operator: UnaryTemporal::Always,
        interval: None,
        operand,
    } = formula.nodes().get(formula.root().index())?
    else {
        return None;
    };
    matches!(
        formula.nodes().get(operand.index()),
        Some(FormulaNode::Holds)
    )
    .then_some(*operand)
}

/// The canonical octets of `node`.
#[implements("FR-259-AC-6", "FR-259-AC-7")]
pub fn canonical(node: NodeRef<'_>, max_bytes: u64) -> Result<Vec<u8>, KeyRefusal> {
    filament_canonical::to_vec(&node, Limits::new(max_bytes))
        .map_err(|error| KeyRefusal::canonical_error(&error, max_bytes))
}

/// Exactly `N` items, or `None`.
pub fn exactly<'d, const N: usize>(
    items: impl Iterator<Item = NodeRef<'d>>,
) -> Option<[NodeRef<'d>; N]> {
    let items: Vec<NodeRef<'d>> = items.collect();
    items.try_into().ok()
}

/// Require `next` to sort strictly after the previous set element.
pub fn ascending(previous: &mut Option<Vec<u8>>, next: Vec<u8>) -> Result<(), KeyRefusal> {
    if previous.as_ref().is_some_and(|previous| *previous >= next) {
        return Err(KeyRefusal::Order);
    }
    *previous = Some(next);
    Ok(())
}

/// A canonical unsigned decimal string in `0..=2^64`: the u64 domain plus
/// the one saturation value `b+1` of a counter whose bound is `u64::MAX`.
/// `#[string_edge]`: reads an imported key's decimal string.
#[ix_trace_rs::string_edge]
pub(super) fn decimal_wide(text: &str) -> Result<u128, KeyRefusal> {
    let refuse = || KeyRefusal::Decimal(text.to_owned());
    let canonical =
        text == "0" || (text.bytes().all(|byte| byte.is_ascii_digit()) && !text.starts_with('0'));
    if text.is_empty() || !canonical {
        return Err(refuse());
    }
    match text.parse::<u128>() {
        Ok(value) if value <= u128::from(u64::MAX) + 1 => Ok(value),
        _ => Err(refuse()),
    }
}

/// A canonical unsigned decimal string in the u64 domain: `"0"` or
/// `[1-9][0-9]*`, at most `"18446744073709551615"`. `#[string_edge]`: reads
/// an imported key's decimal string.
#[ix_trace_rs::string_edge]
pub fn decimal(text: &str) -> Result<u64, KeyRefusal> {
    let refuse = || KeyRefusal::Decimal(text.to_owned());
    let canonical =
        text == "0" || (text.bytes().all(|byte| byte.is_ascii_digit()) && !text.starts_with('0'));
    if text.is_empty() || !canonical {
        return Err(refuse());
    }
    text.parse().map_err(|_| refuse())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-338-AC-4")]
    #[test]
    fn supplied_context_fields_have_a_bounded_canonical_codec() {
        let mut context = StateContext {
            root: ContextRoot::DeadlockFreedom,
            profile: TemporalProfile::InfiniteTrace,
            activation: ContextActivation::Infinite,
            binding: Vec::new(),
        };
        let expected =
            br#"[["deadlock-freedom"],"filament.temporal.infinite-trace/v1","infinite",[]]"#;
        let bytes = u64::try_from(expected.len()).unwrap();
        assert_eq!(context.canonical_bytes(bytes).unwrap(), expected);
        let KeyRefusal::Canonical(EncodingRefusal::Limit(limit)) =
            context.canonical_bytes(bytes - 1).unwrap_err()
        else {
            panic!("typed limit")
        };
        assert_eq!(limit.configured_bound(), bytes - 1);
        assert_eq!(limit.actual(), u128::from(bytes));
        // Encoding supplies no admission or profile/activation inference.
        context.activation = ContextActivation::Origin;
        assert_eq!(
            context.canonical_bytes(1024).unwrap(),
            br#"[["deadlock-freedom"],"filament.temporal.infinite-trace/v1","origin",[]]"#,
        );
    }

    #[test]
    fn decimal_strings_are_canonical_and_in_the_u64_domain() {
        assert_eq!(decimal("0"), Ok(0));
        assert_eq!(decimal("18446744073709551615"), Ok(u64::MAX));
        for refused in ["", "01", "-1", "+1", "18446744073709551616", "1e3", " 1"] {
            assert_eq!(
                decimal(refused),
                Err(KeyRefusal::Decimal(refused.to_owned())),
                "{refused:?}"
            );
        }
    }
    #[trace("FR-259-AC-5", "FR-259-AC-8")]
    #[test]
    fn canonical_allocation_refusals_retain_requested_bytes() {
        let expected = KeyRefusal::Canonical(EncodingRefusal::Allocation { requested: 4096 });
        assert_eq!(
            KeyRefusal::canonical_error(
                &filament_canonical::Error::Allocation { requested: 4096 },
                12
            ),
            expected
        );
        assert_eq!(
            KeyRefusal::read_error(
                filament_canonical::ReadError::Allocation { requested: 4096 },
                12
            ),
            expected
        );
        assert_eq!(
            KeyRefusal::read_error(filament_canonical::read(b"?", 12).unwrap_err(), 12),
            KeyRefusal::Malformed
        );
    }

    #[test]
    fn oversized_identity_leaf_refuses_before_large_materialization() {
        use filament_exact::{NodeKey, PathSegment};

        let (bounds, storage) = crate::timed::test_context();
        let path = (0..512)
            .map(|_| PathSegment::Text("n".repeat(4096)))
            .collect();
        let node = NodeKey::construct("p".to_owned(), path, 0, &bounds, &storage)
            .expect("the node key is valid");
        let value = Enc::Node(node);
        let canonicalizer = Canonicalizer::default();
        let measured = allocation_counter::measure(|| {
            assert!(canonicalizer.written(&value, Limits::new(16)).is_none());
        });

        assert!(
            measured.bytes_max < 256 * 1024,
            "oversized identity materialized before refusing: {} bytes",
            measured.bytes_max
        );
    }
}
