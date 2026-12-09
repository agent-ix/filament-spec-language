// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned claim context derivation and canonical envelope admission.

use super::algebra::{FormulaShape, Polarity};
use filament_canonical::{Limits, Node, NodeRef};
use filament_checked::model::protocol::ProtocolNodeId;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::{Activation, CheckedTemporalClause, TemporalProfile};
use filament_semantic_value::fairness::PropertyForm;
use filament_semantic_value::provenance::OccurrenceKey;
pub(super) use fsl_eval::automaton::{
    AutomatonStateKey, ContextActivation, ContextBinding, ContextRoot, KeyRefusal, NotTranslated,
    StateContext, SubjectKind, TranslationRefusal, AUTOMATON_STATE_KEY_V1,
};
use ix_trace_rs::implements;
use serde_json::Value as Enc;

pub(super) fn text(value: impl Into<String>) -> Enc {
    Enc::String(value.into())
}

#[implements("FR-338-AC-4", "FR-338-AC-5")]
pub(super) fn derived(root: ContextRoot) -> StateContext {
    StateContext {
        root,
        profile: TemporalProfile::InfiniteTrace,
        activation: ContextActivation::Infinite,
        binding: Vec::new(),
    }
}
pub(super) fn deadlock_freedom() -> StateContext {
    derived(ContextRoot::DeadlockFreedom)
}
pub(super) fn race_freedom() -> StateContext {
    derived(ContextRoot::RaceFreedom)
}
pub(super) fn invariant(occurrence: OccurrenceKey) -> StateContext {
    derived(ContextRoot::Invariant(occurrence))
}
pub(super) fn loop_invariant(repeat: ProtocolNodeId) -> StateContext {
    derived(ContextRoot::LoopInvariant(repeat))
}
pub(super) fn loop_termination(repeat: ProtocolNodeId) -> StateContext {
    derived(ContextRoot::LoopTermination(repeat))
}

#[implements("FR-338-AC-4", "FR-338-AC-5")]
pub(crate) fn clause(
    clause: &CheckedTemporalClause,
    occurrence: OccurrenceKey,
    binding: Vec<ContextBinding>,
) -> StateContext {
    clause_with_property_form(clause, occurrence, binding, None)
}

#[implements("FR-338-AC-4", "FR-338-AC-5")]
pub(crate) fn clause_from_source(
    node: &CheckedTemporalClauseNode,
    occurrence: OccurrenceKey,
    binding: Vec<ContextBinding>,
) -> StateContext {
    let clause = node.clause().evaluator_view();
    clause_with_property_form(
        &clause,
        occurrence,
        binding,
        fsl_semantics::source::temporal_property_form(node),
    )
}

#[implements("FR-338-AC-4", "FR-338-AC-5")]
pub(super) fn clause_with_property_form(
    clause: &CheckedTemporalClause,
    occurrence: OccurrenceKey,
    binding: Vec<ContextBinding>,
    property_form: Option<PropertyForm>,
) -> StateContext {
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
    StateContext {
        root: ContextRoot::Clause(occurrence),
        profile,
        activation,
        binding,
    }
}
pub(super) fn is_tp4_with_property_form(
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
#[implements("FR-259-AC-7")]
pub(super) fn encoded(
    context: &StateContext,
    max_bytes: u64,
) -> Result<(filament_canonical::Document, Vec<u8>), KeyRefusal> {
    let octets = context.canonical_bytes(max_bytes)?;
    let value = filament_canonical::read(&octets, max_bytes)
        .map_err(|error| read_error(error, max_bytes))?;
    Ok((value, octets))
}

#[implements("FR-338-AC-4", "FR-338-AC-7")]
pub(super) fn canonical_state_key(
    context: &filament_canonical::Document,
    state: Enc,
    max_bytes: u64,
) -> Result<AutomatonStateKey, filament_canonical::Error> {
    use filament_canonical::{Encode, Error, Sink, Writer};

    struct Encoding<'a> {
        context: NodeRef<'a>,
        state: &'a Enc,
    }

    impl Encode for Encoding<'_> {
        fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
            writer.begin_array()?;
            writer.string(AUTOMATON_STATE_KEY_V1)?;
            self.context.encode_into(writer)?;
            self.state.encode_into(writer)?;
            writer.end_array()
        }
    }

    filament_canonical::to_vec(
        &Encoding {
            context: context.root(),
            state: &state,
        },
        Limits::new(max_bytes),
    )
    .map(AutomatonStateKey::imported)
}

#[implements("FR-338-AC-5")]
#[implements("FR-259-AC-7")]
pub(super) fn admit_envelope<T>(
    context_octets: &[u8],
    max_bytes: u64,
    octets: &[u8],
    read: impl FnOnce(NodeRef<'_>) -> Result<T, KeyRefusal>,
) -> Result<(AutomatonStateKey, T), KeyRefusal> {
    let document = filament_canonical::read(octets, max_bytes)
        .map_err(|error| read_error(error, max_bytes))?;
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
    Ok((AutomatonStateKey::imported(octets.to_vec()), state))
}

#[implements("FR-259-AC-7")]
pub(super) fn canonical(node: NodeRef<'_>, max_bytes: u64) -> Result<Vec<u8>, KeyRefusal> {
    filament_canonical::to_vec(&node, Limits::new(max_bytes))
        .map_err(|error| canonical_error(&error, max_bytes))
}

pub(super) fn exactly<'d, const N: usize>(
    items: impl Iterator<Item = NodeRef<'d>>,
) -> Option<[NodeRef<'d>; N]> {
    let items: Vec<NodeRef<'d>> = items.collect();
    items.try_into().ok()
}

pub(super) fn ascending(previous: &mut Option<Vec<u8>>, next: Vec<u8>) -> Result<(), KeyRefusal> {
    if previous.as_ref().is_some_and(|previous| *previous >= next) {
        return Err(KeyRefusal::Order);
    }
    *previous = Some(next);
    Ok(())
}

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

pub(super) fn decimal(text: &str) -> Result<u64, KeyRefusal> {
    let refuse = || KeyRefusal::Decimal(text.to_owned());
    let canonical =
        text == "0" || (text.bytes().all(|byte| byte.is_ascii_digit()) && !text.starts_with('0'));
    if text.is_empty() || !canonical {
        return Err(refuse());
    }
    text.parse().map_err(|_| refuse())
}

/// Preserve canonical reader allocation and configured identity denials.
#[implements("FR-259-AC-7", "FR-259-AC-8")]
pub(super) fn read_error(error: filament_canonical::ReadError, max_bytes: u64) -> KeyRefusal {
    use fsl_eval::simulation::EncodingRefusal;
    match error {
        filament_canonical::ReadError::Limit(limit) => KeyRefusal::Canonical(
            EncodingRefusal::Limit(fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::IdentityInputBytes,
                max_bytes,
                u128::from(limit.required),
            )),
        ),
        filament_canonical::ReadError::Allocation { requested } => {
            KeyRefusal::Canonical(EncodingRefusal::Allocation { requested })
        }
        _ => KeyRefusal::Malformed,
    }
}

#[implements("FR-259-AC-7")]
pub(super) fn canonical_error(error: &filament_canonical::Error, max_bytes: u64) -> KeyRefusal {
    KeyRefusal::Canonical(fsl_eval::simulation::EncodingRefusal::of(
        error,
        filament_semantic_value::identity_limits::IdentityLimits {
            input_bytes: max_bytes,
        },
    ))
}
