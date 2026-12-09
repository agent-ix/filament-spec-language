// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned safety keys, state reading and formula-aware admission.
use super::super::shape::invariant_atom;
use super::algebra::{
    normal, safety_enc, Configuration, ConfigurationOps, FormulaShape, Obligation, Polarity,
    Reader, Window,
};
use super::context::{
    self, admit_envelope, ascending, canonical, canonical_state_key, decimal, exactly, text,
    AutomatonStateKey, ContextActivation, KeyRefusal, NotTranslated, StateContext, SubjectKind,
    TranslationRefusal,
};
use filament_canonical::{Node, NodeRef};
use filament_checked::model::protocol::ProtocolNodeId;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::{CheckedTemporalClause, TemporalProfile};
use filament_semantic_value::fairness::PropertyForm;
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::automaton::CapturedLane;
pub(super) use fsl_eval::automaton::{SafetyItem, SafetyState};
use ix_trace_rs::implements;
use serde_json::Value as Enc;

#[derive(Clone, Debug)]
pub(crate) struct Safety {
    item: SafetyItem,
    /// The context, and its canonical octets, which an admitted key's
    /// context must equal.
    context: filament_canonical::Document,
    context_octets: Vec<u8>,
    max_bytes: u64,
}

impl Safety {
    /// The translation of the deadlock-freedom item.
    ///
    /// # Errors
    ///
    /// [`KeyRefusal::Encoding`] when the context does not encode within the
    /// identity byte budget.
    pub(crate) fn deadlock_freedom() -> Result<Self, KeyRefusal> {
        Self::new(SafetyItem::DeadlockFreedom, &context::deadlock_freedom())
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(crate) fn deadlock_freedom_with_limits(
        identity: IdentityLimits,
    ) -> Result<Self, KeyRefusal> {
        Self::new_with_limits(
            SafetyItem::DeadlockFreedom,
            &context::deadlock_freedom(),
            identity,
        )
    }

    /// The translation of the race-freedom item.
    ///
    /// # Errors
    ///
    /// [`KeyRefusal::Encoding`] when the context does not encode within the
    /// identity byte budget.
    pub(crate) fn race_freedom() -> Result<Self, KeyRefusal> {
        Self::new(SafetyItem::RaceFreedom, &context::race_freedom())
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(crate) fn race_freedom_with_limits(identity: IdentityLimits) -> Result<Self, KeyRefusal> {
        Self::new_with_limits(SafetyItem::RaceFreedom, &context::race_freedom(), identity)
    }

    /// The translation of the invariant item whose `state`/`state_clause`
    /// node and `claim` occurrence is `occurrence` (FR-338, FR-951).
    ///
    /// # Errors
    ///
    /// [`KeyRefusal::Encoding`] when the context does not encode within the
    /// identity byte budget.
    pub(crate) fn state_invariant(occurrence: OccurrenceKey) -> Result<Self, KeyRefusal> {
        Self::new(SafetyItem::StateInvariant, &context::invariant(occurrence))
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(crate) fn state_invariant_with_limits(
        occurrence: OccurrenceKey,
        identity: IdentityLimits,
    ) -> Result<Self, KeyRefusal> {
        Self::new_with_limits(
            SafetyItem::StateInvariant,
            &context::invariant(occurrence),
            identity,
        )
    }

    /// The safety-state key translation for a protocol repeat's invariant.
    pub(crate) fn loop_invariant(repeat: ProtocolNodeId) -> Result<Self, KeyRefusal> {
        Self::new(SafetyItem::LoopInvariant, &context::loop_invariant(repeat))
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(crate) fn loop_invariant_with_limits(
        repeat: ProtocolNodeId,
        identity: IdentityLimits,
    ) -> Result<Self, KeyRefusal> {
        Self::new_with_limits(
            SafetyItem::LoopInvariant,
            &context::loop_invariant(repeat),
            identity,
        )
    }

    /// The safety-state key translation for a protocol repeat's termination.
    pub(crate) fn loop_termination(repeat: ProtocolNodeId) -> Result<Self, KeyRefusal> {
        Self::new(
            SafetyItem::LoopTermination,
            &context::loop_termination(repeat),
        )
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(crate) fn loop_termination_with_limits(
        repeat: ProtocolNodeId,
        identity: IdentityLimits,
    ) -> Result<Self, KeyRefusal> {
        Self::new_with_limits(
            SafetyItem::LoopTermination,
            &context::loop_termination(repeat),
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
    #[implements("FR-338-AC-4", "FR-338-AC-7")]
    pub(crate) fn reachable_invariant(
        clause: &CheckedTemporalClause,
        context: &StateContext,
    ) -> Result<Self, TranslationRefusal> {
        let atom =
            invariant_atom(clause).ok_or(TranslationRefusal::NotTranslated(NotTranslated))?;
        if clause.profile() != TemporalProfile::InfiniteTrace
            || context.profile != clause.profile()
            || context.activation != ContextActivation::Infinite
        {
            return Err(TranslationRefusal::NotTranslated(NotTranslated));
        }
        Self::new(SafetyItem::ReachableInvariant { atom }, context).map_err(TranslationRefusal::Key)
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(crate) fn reachable_invariant_with_limits(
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

    #[implements("FR-338-AC-4", "FR-338-AC-7")]
    fn new(item: SafetyItem, context: &StateContext) -> Result<Self, KeyRefusal> {
        Self::new_with_limits(item, context, IdentityLimits::default())
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn new_with_limits(
        item: SafetyItem,
        context: &StateContext,
        identity: IdentityLimits,
    ) -> Result<Self, KeyRefusal> {
        let max_bytes = identity.input_bytes;
        let (context, context_octets) = context::encoded(context, max_bytes)?;
        Ok(Self {
            item,
            context,
            context_octets,
            max_bytes,
        })
    }

    /// What the translation translates.
    pub(crate) const fn item(&self) -> SafetyItem {
        self.item
    }

    /// The state after reading a position whose atom is `holds`, from
    /// `before`, or from the initial root obligation when `before` is
    /// `None` (position zero).
    pub(crate) fn read(&self, before: Option<SafetyState>, holds: bool) -> SafetyState {
        read_state(before, holds)
    }

    /// The canonical key of `state` under this translation's context.
    ///
    /// # Errors
    ///
    /// [`KeyRefusal::Encoding`] when the key exceeds the identity byte
    /// budget; no truncated key is produced.
    #[implements("FR-338-AC-4", "FR-338-AC-7")]
    #[implements("FR-259-AC-7")]
    pub(crate) fn key(&self, state: SafetyState) -> Result<AutomatonStateKey, KeyRefusal> {
        canonical_state_key(&self.context, state_encoding(state), self.max_bytes)
            .map_err(|error| super::context::canonical_error(&error, self.max_bytes))
    }

    /// Admit `octets` as a key of this translation's context, refusing every
    /// FR-338 admission negative before the key is used for membership.
    ///
    /// # Errors
    ///
    /// The first [`KeyRefusal`] the octets meet.
    #[implements("FR-338-AC-5")]
    #[implements("FR-259-AC-7")]
    pub(crate) fn admit(
        &self,
        octets: &[u8],
    ) -> Result<(AutomatonStateKey, SafetyState), KeyRefusal> {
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

fn safety_shape(clause: &CheckedTemporalClause) -> Option<FormulaShape> {
    safety_shape_with_property_form(clause, None)
}

fn safety_shape_with_property_form(
    clause: &CheckedTemporalClause,
    property_form: Option<PropertyForm>,
) -> Option<FormulaShape> {
    if clause.profile() != TemporalProfile::InfiniteTrace
        || context::is_tp4_with_property_form(clause, property_form)
    {
        return None;
    }
    FormulaShape::of(clause.formula(), Polarity::Positive)
}

pub(crate) fn is_safety_translated(clause: &CheckedTemporalClause) -> bool {
    safety_shape(clause).is_some()
}

pub(crate) fn is_safety_translated_from_source(node: &CheckedTemporalClauseNode) -> bool {
    let clause = node.clause().evaluator_view();
    safety_shape_with_property_form(&clause, fsl_semantics::source::temporal_property_form(node))
        .is_some()
}

#[derive(Clone, Debug)]
pub(crate) struct SafetyKeys {
    context: filament_canonical::Document,
    context_octets: Vec<u8>,
    max_bytes: u64,
    shape: FormulaShape,
    subject: SubjectKind,
}

impl SafetyKeys {
    /// Encode independently rebuilt activation lanes as a conjunction.
    #[implements("FR-338-AC-27")]
    pub(crate) fn key_lanes(
        &self,
        lanes: &[CapturedLane],
    ) -> Result<AutomatonStateKey, KeyRefusal> {
        let mut combined = vec![vec![Vec::new(), Vec::new(), Vec::new(), Vec::new()]];
        for lane in lanes {
            let bytes = lane.captures.key_bytes(self.max_bytes)?;
            let cv: Enc = serde_json::from_slice(&bytes).map_err(|_| KeyRefusal::Malformed)?;
            let carried = lane
                .branches
                .iter()
                .map(|branch| capture_configuration(branch, &self.shape))
                .collect::<Result<Vec<_>, _>>()?;
            let alternatives = normal(&carried, self.max_bytes)?;
            let mut next = Vec::new();
            for before in &combined {
                for branch in &alternatives {
                    if u64::try_from(next.len()).unwrap_or(u64::MAX) >= self.max_bytes
                        || u64::try_from(before[0].len().saturating_add(branch.obligations.len()))
                            .unwrap_or(u64::MAX)
                            > self.max_bytes
                    {
                        return Err(KeyRefusal::Encoding);
                    }
                    if branch.obligations.is_empty()
                        || !branch.past.is_empty()
                        || !branch.windows.is_empty()
                        || !branch.acceptance.is_empty()
                    {
                        return Err(KeyRefusal::Unresolved);
                    }
                    let Enc::Array(members) = branch.checker_enc(self.max_bytes)? else {
                        return Err(KeyRefusal::Members);
                    };
                    let mut joined = before.clone();
                    for (index, member) in members.into_iter().enumerate() {
                        let Enc::Array(entries) = member else {
                            return Err(KeyRefusal::Members);
                        };
                        for mut entry in entries {
                            if index == 0 {
                                entry
                                    .as_array_mut()
                                    .ok_or(KeyRefusal::Members)?
                                    .push(cv.clone());
                            }
                            joined[index].push(entry);
                        }
                    }
                    next.push(joined);
                }
            }
            combined = next;
        }
        let mut branches = Vec::new();
        for members in combined {
            let members = members
                .into_iter()
                .map(|entries| capture_set(entries, self.max_bytes))
                .collect::<Result<Vec<_>, _>>()?;
            branches.push(Enc::Array(members));
        }
        let state = Enc::Array(vec![text("safety"), capture_set(branches, self.max_bytes)?]);
        canonical_state_key(&self.context, state, self.max_bytes)
            .map_err(|error| super::context::canonical_error(&error, self.max_bytes))
    }

    /// Admit the closed capture-vector shape before exploration. Its values
    /// are checked against independently re-derived activations by the run.
    #[implements("FR-338-AC-27")]
    pub(crate) fn admit_lanes(&self, octets: &[u8]) -> Result<(), KeyRefusal> {
        admit_envelope(&self.context_octets, self.max_bytes, octets, |_| Ok(()))?;
        let mut key: Enc = serde_json::from_slice(octets).map_err(|_| KeyRefusal::Malformed)?;
        let state = key
            .as_array_mut()
            .and_then(|key| key.get_mut(2))
            .ok_or(KeyRefusal::Members)?;
        let members = state.as_array_mut().ok_or(KeyRefusal::Members)?;
        if members.len() != 2 || members[0].as_str() != Some("safety") {
            return Err(KeyRefusal::Members);
        }
        let branches = members[1].as_array_mut().ok_or(KeyRefusal::Members)?;
        for branch in branches.iter_mut() {
            let members = branch.as_array_mut().ok_or(KeyRefusal::Members)?;
            if members.len() != 4 {
                return Err(KeyRefusal::Members);
            }
            let obligations = members[0].as_array_mut().ok_or(KeyRefusal::Members)?;
            for obligation in obligations.iter_mut() {
                let parts = obligation.as_array_mut().ok_or(KeyRefusal::Members)?;
                if !matches!(parts.len(), 3 | 5) {
                    return Err(KeyRefusal::Members);
                }
                let vector = parts.pop().ok_or(KeyRefusal::Members)?;
                let vector = vector.as_array().ok_or(KeyRefusal::Members)?;
                if vector.len() != 3
                    || vector[0].as_str() != Some("captures")
                    || !vector[1].is_array()
                {
                    return Err(KeyRefusal::Members);
                }
                if !vector[2].is_null() {
                    let bound = vector[2].as_array().ok_or(KeyRefusal::Members)?;
                    if bound.len() != 3
                        || bound[0].as_str() != Some("instance")
                        || !matches!(bound[2].as_str(), Some("live" | "removed"))
                    {
                        return Err(KeyRefusal::Members);
                    }
                    decimal(bound[1].as_str().ok_or(KeyRefusal::Members)?)?;
                }
            }
            // Obligations from different vectors can have equal formula
            // occurrences. Validate their formula shape once after erasure.
            let entries = std::mem::take(obligations);
            members[0] = capture_set(entries, self.max_bytes)?;
        }
        // Validate each stripped branch separately: branches with different
        // capture vectors can erase to the same formula branch.
        for branch in branches.iter() {
            let state = Enc::Array(vec![text("safety"), Enc::Array(vec![branch.clone()])]);
            let plain = canonical_state_key(&self.context, state, self.max_bytes)
                .map_err(|error| super::context::canonical_error(&error, self.max_bytes))?;
            self.admit(plain.as_bytes())?;
        }
        Ok(())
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
    #[implements("FR-338-AC-4", "FR-338-AC-7")]
    pub(crate) fn clause(
        clause: &CheckedTemporalClause,
        context: &StateContext,
        subject: SubjectKind,
    ) -> Result<Self, TranslationRefusal> {
        Self::clause_with_property_form(clause, context, subject, None, IdentityLimits::default())
    }

    /// Build safety states from the paired FSL source clause so its checked
    /// property-form classification remains authoritative.
    #[implements("FR-338-AC-4", "FR-338-AC-7")]
    pub(crate) fn clause_from_source(
        node: &CheckedTemporalClauseNode,
        context: &StateContext,
        subject: SubjectKind,
    ) -> Result<Self, TranslationRefusal> {
        let clause = node.clause().evaluator_view();
        Self::clause_with_property_form(
            &clause,
            context,
            subject,
            fsl_semantics::source::temporal_property_form(node),
            IdentityLimits::default(),
        )
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(crate) fn clause_with_limits(
        clause: &CheckedTemporalClause,
        context: &StateContext,
        subject: SubjectKind,
        identity: IdentityLimits,
    ) -> Result<Self, TranslationRefusal> {
        Self::clause_with_property_form(clause, context, subject, None, identity)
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
        let (context, context_octets) =
            context::encoded(context, max_bytes).map_err(TranslationRefusal::Key)?;
        Ok(Self {
            context,
            context_octets,
            max_bytes,
            shape,
            subject,
        })
    }

    /// The maximum canonical state-key byte length for this context.
    pub(crate) const fn max_key_bytes(&self) -> u64 {
        self.max_bytes
    }

    /// The canonical key of the state whose viable configurations are
    /// `branches`, in any order and with any set order inside them: every
    /// set is written sorted and duplicate-free.
    ///
    /// # Errors
    ///
    /// [`KeyRefusal::Encoding`] when the key exceeds the identity byte
    /// budget; no truncated key is produced. Any other [`KeyRefusal`] when the
    /// facts, after the earliest-deadline, furthest-extent, offset-union and
    /// obligation-free-subsumption normalization, are a state this context
    /// would refuse.
    #[implements("FR-338-AC-4", "FR-338-AC-7")]
    #[implements("FR-259-AC-7")]
    pub(crate) fn key(&self, branches: &[Configuration]) -> Result<AutomatonStateKey, KeyRefusal> {
        let key = canonical_state_key(
            &self.context,
            safety_enc(branches, self.max_bytes)?,
            self.max_bytes,
        )
        .map_err(|error| super::context::canonical_error(&error, self.max_bytes))?;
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
    #[implements("FR-338-AC-5")]
    #[implements("FR-259-AC-7")]
    pub(crate) fn admit(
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

/// Open lower shifts are obligations of this activation. The raw monitor
/// stores their delay before the next letter, while the certificate's
/// interval is measured from the last observed position.
#[implements("FR-338-AC-27")]
fn capture_configuration(
    branch: &Configuration,
    shape: &FormulaShape,
) -> Result<Configuration, KeyRefusal> {
    let mut carried = branch.clone();
    carried.obligations.retain(|obligation| match obligation {
        Obligation::Current(occurrence) | Obligation::Interval { occurrence, .. } => {
            shape.capture_future(occurrence)
        }
    });
    for window in std::mem::take(&mut carried.windows) {
        match window {
            Window::Shift(occurrence, delay) => {
                if shape.capture_shift(&occurrence) {
                    carried.obligations.push(Obligation::Interval {
                        occurrence,
                        lower: delay.checked_add(1).ok_or(KeyRefusal::Unresolved)?,
                        upper: None,
                    });
                }
            }
            _ => return Err(KeyRefusal::Unresolved),
        }
    }
    Ok(carried)
}

fn capture_set(entries: Vec<Enc>, max_bytes: u64) -> Result<Enc, KeyRefusal> {
    let mut ordered = entries
        .into_iter()
        .map(|entry| {
            filament_canonical::to_vec(&entry, filament_canonical::Limits::new(max_bytes))
                .map(|bytes| (bytes, entry))
                .map_err(|error| super::context::canonical_error(&error, max_bytes))
        })
        .collect::<Result<Vec<_>, _>>()?;
    ordered.sort_by(|a, b| a.0.cmp(&b.0));
    ordered.dedup_by(|a, b| a.0 == b.0);
    Ok(Enc::Array(
        ordered.into_iter().map(|(_, entry)| entry).collect(),
    ))
}

fn read_state(before: Option<SafetyState>, holds: bool) -> SafetyState {
    match before {
        Some(SafetyState::Rejected) => SafetyState::Rejected,
        None | Some(SafetyState::Carried) if holds => SafetyState::Carried,
        None | Some(SafetyState::Carried) => SafetyState::Rejected,
    }
}
fn state_encoding(state: SafetyState) -> Enc {
    let branches = match state {
        SafetyState::Carried => vec![Enc::Array(vec![
            Enc::Array(vec![Enc::Array(vec![
                Enc::Array(Vec::new()),
                text("positive"),
            ])]),
            Enc::Array(Vec::new()),
            Enc::Array(Vec::new()),
            Enc::Array(Vec::new()),
        ])],
        SafetyState::Rejected => Vec::new(),
    };
    Enc::Array(vec![text("safety"), Enc::Array(branches)])
}
