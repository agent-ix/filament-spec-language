// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned EN-5 finite-prefix semantics and FR-338 key derivation.
//! No producer monitor, translation, counter or key derivation is called.

use std::collections::BTreeMap;

use filament_checked::model::temporal::{
    CheckedFormula, CheckedInterval, FormulaNode, FormulaNodeId, TemporalProfile, UnaryTemporal,
};
use filament_semantic_value::bound::TemporalUpper;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::automaton::{AutomatonStateKey, ContextActivation, StateContext};
use ix_trace_rs::implements;
use serde_json::{json, Value};

/// Local checker storage, never a certificate member or producer state id.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Handle(usize);

/// The observation's finite-prefix verdict; open values carry their rank.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Verdict {
    Open { remaining: u64 },
    Accept,
    Reject,
}

/// Failures distinguished by the existing proof and witness boundaries.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub(super) enum MonitorError {
    #[error("formula or context is outside the bounded EN-5 fragment")]
    Unsupported,
    #[error("checker monitor exceeded {limit} states")]
    StateLimit { limit: u64 },
    #[error("unknown checker monitor state")]
    UnknownState,
    #[error("monitor key exceeded its canonical identity limit")]
    Key,
}

#[derive(Clone, Copy, Debug)]
enum Shape {
    Eventually(u64),
    Always(u64),
    EventuallyAlways,
}

/// Stored facts only. An inner bit `d` denotes a selected G obligation
/// with `d` future positions still to read, for 1 <= d <= 10.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum State {
    Flat(Verdict),
    Nested {
        outer: Option<u64>,
        inner: u16,
        settled: bool,
    },
}

#[derive(Debug)]
pub(super) struct BoundedMonitor {
    shape: Shape,
    atom: FormulaNodeId,
    context: Vec<u8>,
    property_context: Option<Vec<u8>>,
    states: Vec<State>,
    known: BTreeMap<State, Handle>,
    max_states: u64,
}

/// Read only the admitted checked syntax. The nested profile is deliberately
/// the single FR-186-AC-3 shape, not a general temporal interpreter.
#[implements("FR-1051-AC-25", "FR-201-AC-11")]
fn shape(formula: &CheckedFormula) -> Option<(Shape, FormulaNodeId)> {
    let root = formula.root();
    match formula.nodes().get(root.index())? {
        FormulaNode::Holds => Some((Shape::Eventually(0), root)),
        FormulaNode::Unary {
            operator,
            interval: Some(CheckedInterval::Steps(window)),
            operand,
        } if window.lower() == 0 => {
            let TemporalUpper::Finite(upper) = window.upper() else {
                return None;
            };
            match (operator, formula.nodes().get(operand.index())?) {
                (UnaryTemporal::Eventually, FormulaNode::Holds) => {
                    Some((Shape::Eventually(upper), *operand))
                }
                (UnaryTemporal::Always, FormulaNode::Holds) => {
                    Some((Shape::Always(upper), *operand))
                }
                (
                    UnaryTemporal::Eventually,
                    FormulaNode::Unary {
                        operator: UnaryTemporal::Always,
                        interval: Some(CheckedInterval::Steps(inner)),
                        operand: atom,
                    },
                ) if upper == 100
                    && inner.lower() == 0
                    && inner.upper() == TemporalUpper::Finite(10)
                    && matches!(formula.nodes().get(atom.index()), Some(FormulaNode::Holds)) =>
                {
                    Some((Shape::EventuallyAlways, *atom))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

impl BoundedMonitor {
    #[implements("FR-1051-AC-25", "FR-201-AC-11")]
    pub(super) fn supports(formula: &CheckedFormula, profile: TemporalProfile) -> bool {
        profile == TemporalProfile::EventPositionFalseExtension && shape(formula).is_some()
    }

    #[implements("FR-1051-AC-25", "FR-338-AC-4", "FR-201-AC-11", "FR-202-AC-16")]
    pub(super) fn new(
        formula: &CheckedFormula,
        context: &StateContext,
        max_states: u64,
    ) -> Result<Self, MonitorError> {
        if context.profile != TemporalProfile::EventPositionFalseExtension
            || context.activation != ContextActivation::Origin
        {
            return Err(MonitorError::Unsupported);
        }
        let (shape, atom) = shape(formula).ok_or(MonitorError::Unsupported)?;
        let context = context
            .canonical_bytes(IdentityLimits::default().input_bytes)
            .map_err(|_| MonitorError::Key)?;
        let property_context = matches!(shape, Shape::EventuallyAlways)
            .then(|| nested_context(atom))
            .transpose()?;
        if max_states == 0 {
            return Err(MonitorError::StateLimit { limit: 0 });
        }
        Ok(Self {
            shape,
            atom,
            context,
            property_context,
            states: Vec::new(),
            known: BTreeMap::new(),
            max_states,
        })
    }

    pub(super) fn atom(&self) -> FormulaNodeId {
        self.atom
    }

    #[implements("FR-1051-AC-25", "FR-201-AC-13")]
    pub(super) fn horizon(&self) -> u64 {
        match self.shape {
            Shape::Eventually(horizon) | Shape::Always(horizon) => horizon,
            Shape::EventuallyAlways => 110,
        }
    }

    #[implements("FR-1051-AC-25", "FR-201-AC-13")]
    pub(super) fn start(&mut self, holds: bool) -> Result<Handle, MonitorError> {
        let next = match self.shape {
            Shape::Eventually(horizon) | Shape::Always(horizon) => {
                State::Flat(self.read_flat(horizon, holds))
            }
            // Before position zero all 101 possible G starting positions
            // are available. No such pre-read counter enters a state key.
            Shape::EventuallyAlways => read_nested(Some(101), 0, false, holds),
        };
        self.intern(next)
    }

    #[implements("FR-1051-AC-25", "FR-201-AC-13")]
    pub(super) fn step(&mut self, from: Handle, holds: bool) -> Result<Handle, MonitorError> {
        let next = match self.get(from)? {
            State::Flat(Verdict::Open { remaining }) => State::Flat(self.read_flat(
                remaining.checked_sub(1).ok_or(MonitorError::UnknownState)?,
                holds,
            )),
            decided @ State::Flat(_) => decided,
            State::Nested {
                outer,
                inner,
                settled,
            } => read_nested(outer, inner, settled, holds),
        };
        self.intern(next)
    }

    #[implements("FR-1051-AC-25", "FR-201-AC-13")]
    fn read_flat(&self, remaining: u64, holds: bool) -> Verdict {
        match self.shape {
            Shape::Eventually(_) if holds => Verdict::Accept,
            Shape::Eventually(_) if remaining == 0 => Verdict::Reject,
            Shape::Always(_) if !holds => Verdict::Reject,
            Shape::Always(_) if remaining == 0 => Verdict::Accept,
            Shape::Eventually(_) | Shape::Always(_) => Verdict::Open { remaining },
            Shape::EventuallyAlways => unreachable!("flat read requires a flat formula"),
        }
    }

    fn get(&self, state: Handle) -> Result<State, MonitorError> {
        self.states
            .get(state.0)
            .copied()
            .ok_or(MonitorError::UnknownState)
    }

    #[implements("FR-201-AC-11")]
    fn intern(&mut self, state: State) -> Result<Handle, MonitorError> {
        if let Some(handle) = self.known.get(&state) {
            return Ok(*handle);
        }
        // Reserve the pre-observation state as well as every reached subset.
        // No history, storage or numbering is taken from a producer.
        let used = u64::try_from(self.states.len()).unwrap_or(u64::MAX);
        if used.saturating_add(1) >= self.max_states {
            return Err(MonitorError::StateLimit {
                limit: self.max_states,
            });
        }
        let handle = Handle(self.states.len());
        self.states.push(state);
        self.known.insert(state, handle);
        Ok(handle)
    }

    #[implements("FR-1051-AC-25", "FR-201-AC-13")]
    pub(super) fn state(&self, state: Handle) -> Result<Verdict, MonitorError> {
        Ok(match self.get(state)? {
            State::Flat(verdict) => verdict,
            State::Nested { settled: true, .. } => Verdict::Accept,
            State::Nested {
                outer: None,
                inner: 0,
                ..
            } => Verdict::Reject,
            State::Nested { outer, inner, .. } => {
                let inner_rank = (1_u64..=10)
                    .filter(|d| inner & (1 << d) != 0)
                    .max()
                    .unwrap_or(0);
                Verdict::Open {
                    remaining: (outer.unwrap_or(0) * 11).max(inner_rank),
                }
            }
        })
    }

    #[implements("FR-1051-AC-25")]
    pub(super) fn rank(&self, state: Handle) -> Result<u64, MonitorError> {
        Ok(match self.state(state)? {
            Verdict::Open { remaining } => remaining,
            Verdict::Accept | Verdict::Reject => 0,
        })
    }

    #[implements("FR-201-AC-13")]
    pub(super) fn terminal(&self, state: Handle) -> Result<Verdict, MonitorError> {
        Ok(match self.state(state)? {
            Verdict::Open { .. } => Verdict::Reject,
            decided => decided,
        })
    }

    #[implements("FR-338-AC-4", "FR-1051-AC-25")]
    pub(super) fn unread_key(&self) -> Result<AutomatonStateKey, MonitorError> {
        // FR-201's undefined pre-read locus is the bounded root sentinel,
        // including for a qualified nested formula; it is not a reached subset.
        self.flat_key(Verdict::Open {
            remaining: self.horizon(),
        })
    }

    #[implements("FR-338-AC-4", "FR-1051-AC-25")]
    pub(super) fn decision_key(&self, accepted: bool) -> Result<AutomatonStateKey, MonitorError> {
        if self.property_context.is_some() {
            envelope(
                &self.context,
                &json!(["qualified-formula-state/v1", ["decided", accepted]]),
            )
        } else {
            self.flat_key(if accepted {
                Verdict::Accept
            } else {
                Verdict::Reject
            })
        }
    }

    #[implements("FR-338-AC-4", "FR-1051-AC-25")]
    pub(super) fn key(&self, state: Handle) -> Result<AutomatonStateKey, MonitorError> {
        let State::Nested {
            outer,
            inner,
            settled,
        } = self.get(state)?
        else {
            return self.flat_key(self.state(state)?);
        };
        let context = self
            .property_context
            .as_deref()
            .ok_or(MonitorError::UnknownState)?;
        let mut members = Vec::new();
        let mut member = |counters: Value| -> Result<(), MonitorError> {
            let key = envelope(context, &json!(["property-state/v1", [], counters, [], []]))?;
            let text = String::from_utf8(key.as_bytes().to_vec()).map_err(|_| MonitorError::Key)?;
            members.push(text);
            Ok(())
        };
        if let Some(remaining) = outer {
            member(json!([["4", "deadline", true, remaining.to_string()]]))?;
        }
        for remaining in 1_u64..=10 {
            if inner & (1 << remaining) != 0 {
                member(json!([["2", "extent", true, remaining.to_string()]]))?;
            }
        }
        if settled {
            member(json!([]))?;
        }
        members.sort();
        envelope(
            &self.context,
            &json!(["qualified-formula-state/v1", members]),
        )
    }

    #[implements("FR-338-AC-4", "FR-1051-AC-25")]
    fn flat_key(&self, verdict: Verdict) -> Result<AutomatonStateKey, MonitorError> {
        let body = match verdict {
            Verdict::Accept => json!(["accept"]),
            Verdict::Reject => json!(["reject"]),
            Verdict::Open { remaining } => {
                let counter = match self.shape {
                    Shape::Always(_) => "extent",
                    Shape::Eventually(_) | Shape::EventuallyAlways => "deadline",
                };
                json!([
                    "bounded",
                    ["origin", remaining.to_string()],
                    [[
                        [],
                        [],
                        [[[], "positive", counter, remaining.to_string()]],
                        []
                    ]]
                ])
            }
        };
        envelope(&self.context, &body)
    }
}

#[implements("FR-186-AC-3", "FR-1051-AC-25")]
fn read_nested(outer: Option<u64>, inner: u16, settled: bool, holds: bool) -> State {
    let aged = if holds { inner >> 1 } else { 0 };
    let settled = settled || aged & 1 != 0;
    let inner = (aged & !1) | if holds && outer.is_some() { 1 << 10 } else { 0 };
    let outer = outer
        .and_then(|distance| distance.checked_sub(1))
        .filter(|distance| *distance > 0);
    State::Nested {
        outer,
        inner,
        settled,
    }
}

/// FR-338 fixes this six-node table for the single admitted nested shape.
/// All letter and node indexes below follow that table, not an engine arena.
#[implements("FR-338-AC-4", "FR-1051-AC-25")]
fn nested_context(atom: FormulaNodeId) -> Result<Vec<u8>, MonitorError> {
    let value = json!([
        "property-automaton-context/v1",
        "bounded",
        "ordinary",
        [atom.index().to_string()],
        [
            [
                ["0", ["atom", "0"]],
                ["1", ["not", "0"]],
                ["2", ["future", "always", ["closed", "0", "10"], null, "0"]],
                [
                    "3",
                    ["future", "eventually", ["closed", "0", "10"], null, "1"]
                ],
                [
                    "4",
                    ["future", "eventually", ["closed", "0", "100"], null, "2"]
                ],
                ["5", ["future", "always", ["closed", "0", "100"], null, "3"]]
            ],
            [false, false, true, true, true, true],
            ["0", "1", "2", "3", "4", "5"]
        ],
        ["property-state/v1", ["4"], [], [], []],
        [null, null, null, null, null]
    ]);
    canonical(&value)
}

#[implements("FR-338-AC-4")]
fn canonical(value: &Value) -> Result<Vec<u8>, MonitorError> {
    filament_canonical::to_vec(
        value,
        filament_canonical::Limits::new(IdentityLimits::default().input_bytes),
    )
    .map_err(|_| MonitorError::Key)
}

/// Assemble already canonical context and body bytes with the fixed envelope.
/// This function derives no semantic member from either input.
#[implements("FR-338-AC-4")]
fn envelope(context: &[u8], body: &Value) -> Result<AutomatonStateKey, MonitorError> {
    const PREFIX: &[u8] = b"[\"filament.automaton-state-key/v1\",";
    let body = canonical(body)?;
    let size = PREFIX
        .len()
        .checked_add(context.len())
        .and_then(|n| n.checked_add(body.len()))
        .and_then(|n| n.checked_add(2))
        .ok_or(MonitorError::Key)?;
    if u64::try_from(size).map_err(|_| MonitorError::Key)? > IdentityLimits::default().input_bytes {
        return Err(MonitorError::Key);
    }
    let mut bytes = Vec::with_capacity(size);
    bytes.extend_from_slice(PREFIX);
    bytes.extend_from_slice(context);
    bytes.push(b',');
    bytes.extend_from_slice(&body);
    bytes.push(b']');
    Ok(AutomatonStateKey::imported(bytes))
}

#[cfg(test)]
mod tests;
