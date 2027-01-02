// SPDX-License-Identifier: AGPL-3.0-or-later
//! Project reached TL facts to the checked EN-1 certificate vocabulary.

use filament_checked::model::temporal::{
    BinaryTemporal, CheckedFormula, CheckedInterval, FormulaNode, UnaryTemporal,
};
use fsl_eval::automaton::{
    BuchiPhase, BuchiState, BuchiStates, Configuration, DistanceBucket, HistoryAssertion,
    HistoryAssertionOwner, HistoryBuchiState, HistoryDebt, HistoryMembership, HistoryOperand,
    KeyRefusal, Obligation, Occurrence, PastMemory, PastOperator, Polarity, Window,
};
use fsl_foundation::diagnostic::EncodingRefusal;
use ix_trace_rs::implements;
use tl_mltl::discrete::{
    HistoryBand, HistoryTransform, LiveAcceptance, LiveAssertion, LiveOccurrence, LivePastMemory,
    LivePhase, TemporalLiveState,
};

/// The source paths used to project one checked program. This object exists
/// only for an evidence request.
pub(super) struct LivenessProof<'a> {
    formula: &'a CheckedFormula,
    paths: Vec<Vec<CheckedPath>>,
    nested_interval: Vec<bool>,
    counted: bool,
    guarded: bool,
    mixed_history: bool,
    keys: &'a BuchiStates,
}

struct CheckedPath {
    steps: Vec<u64>,
    positive: bool,
    under_past: bool,
}

impl<'a> LivenessProof<'a> {
    pub(super) fn prepare(
        formula: &'a CheckedFormula,
        keys: &'a BuchiStates,
        counted: bool,
        guarded: bool,
    ) -> Result<Self, KeyRefusal> {
        let nodes = formula.nodes();
        let mut paths = Vec::new();
        reserve(&mut paths, nodes.len())?;
        paths.resize_with(nodes.len(), Vec::new);
        let mut nested_interval = Vec::new();
        reserve(&mut nested_interval, nodes.len())?;
        nested_interval.resize(nodes.len(), false);
        for (index, node) in nodes.iter().enumerate().rev() {
            for operand in node.operands() {
                let child = nodes.get(operand.index()).ok_or(KeyRefusal::Unresolved)?;
                nested_interval[index] |= nested_interval[operand.index()]
                    || matches!(
                        child,
                        FormulaNode::Unary {
                            interval: Some(_),
                            ..
                        } | FormulaNode::Binary {
                            interval: Some(_),
                            ..
                        }
                    );
            }
        }
        let mut stack = Vec::new();
        push(
            &mut stack,
            (
                formula.root(),
                CheckedPath {
                    steps: Vec::new(),
                    positive: false,
                    under_past: false,
                },
            ),
        )?;
        let mut mixed_history = false;
        let mut path_count = 0u64;
        while let Some((node, path)) = stack.pop() {
            let path_size = u64::try_from(path.steps.len()).map_err(|_| KeyRefusal::Encoding)?;
            path_count = path_count
                .checked_add(path_size)
                .and_then(|size| size.checked_add(1))
                .ok_or(KeyRefusal::Encoding)?;
            if path_count > keys.max_key_bytes() {
                return Err(KeyRefusal::Encoding);
            }
            let formula = nodes.get(node.index()).ok_or(KeyRefusal::Unresolved)?;
            mixed_history |= path.under_past && is_future(formula);
            let under_past = path.under_past || past_operator(formula).is_some();
            for (index, operand) in formula.operands().enumerate() {
                let mut child = Vec::new();
                reserve(
                    &mut child,
                    path.steps
                        .len()
                        .checked_add(1)
                        .ok_or(KeyRefusal::Encoding)?,
                )?;
                child.extend_from_slice(&path.steps);
                child.push(u64::try_from(index).map_err(|_| KeyRefusal::Encoding)?);
                let flips = matches!(formula, FormulaNode::Not(_))
                    || (index == 0 && matches!(formula, FormulaNode::Implies(..)));
                push(
                    &mut stack,
                    (
                        operand,
                        CheckedPath {
                            steps: child,
                            positive: path.positive ^ flips,
                            under_past,
                        },
                    ),
                )?;
            }
            push(&mut paths[node.index()], path)?;
        }
        Ok(Self {
            formula,
            paths,
            nested_interval,
            counted,
            guarded,
            mixed_history,
            keys,
        })
    }

    #[implements("FR-338-AC-7")]
    pub(super) fn key(
        &self,
        state: &TemporalLiveState,
        catalog: &[LiveAcceptance],
    ) -> Result<fsl_eval::automaton::AutomatonStateKey, KeyRefusal> {
        let proof = state.proof_view();
        let phase = match proof.phase {
            LivePhase::Origin => None,
            LivePhase::Waiting => Some(BuchiPhase::Waiting),
            LivePhase::Active => Some(BuchiPhase::Active),
        };
        if !proof.correlations.is_empty() || proof.accepting.len() != catalog.len() {
            // A model proof comes from complete Boolean C4 readings.
            return Err(KeyRefusal::Members);
        }
        let mut branch = Configuration::default();
        let mut assertions = Vec::new();
        let mut acceptance = Vec::new();
        for fact in proof.assertions {
            for occurrence in self.occurrences(fact.occurrence, fact.history.is_some())? {
                let debt = self.future_debt(fact, occurrence.clone())?;
                if let Some(owner) = fact.history {
                    for past in self.occurrences(owner.past, true)? {
                        if owns_operand(&past, owner.operand, &occurrence) {
                            push(
                                &mut assertions,
                                HistoryAssertion {
                                    owner: HistoryAssertionOwner {
                                        past,
                                        operand: u64::from(owner.operand),
                                    },
                                    debt: debt.clone(),
                                },
                            )?;
                        }
                    }
                } else {
                    match debt {
                        HistoryDebt::Obligation(debt) => push(&mut branch.obligations, debt)?,
                        HistoryDebt::Window(window) => push(&mut branch.windows, window)?,
                    }
                }
            }
        }
        for (&set, &member) in catalog.iter().zip(proof.accepting) {
            if !member {
                continue;
            }
            match set {
                LiveAcceptance::Activation => {}
                LiveAcceptance::Least(occurrence) => {
                    for occurrence in self.occurrences(occurrence, false)? {
                        push(&mut branch.acceptance, occurrence)?;
                    }
                }
                LiveAcceptance::HistoryLeast { occurrence, owner } => {
                    for occurrence in self.occurrences(occurrence, true)? {
                        for past in self.occurrences(owner.past, true)? {
                            if owns_operand(&past, owner.operand, &occurrence) {
                                push(
                                    &mut acceptance,
                                    HistoryMembership {
                                        owner: HistoryAssertionOwner {
                                            past,
                                            operand: u64::from(owner.operand),
                                        },
                                        occurrence: occurrence.clone(),
                                    },
                                )?;
                            }
                        }
                    }
                }
            }
        }
        for (occurrence, memory) in proof.history {
            let (index, _) = self.source_node(occurrence.source)?;
            for path in &self.paths[index] {
                let polarity = if path.positive {
                    Polarity::Positive
                } else {
                    Polarity::Negative
                };
                let checked = Occurrence::new(path.steps.clone(), polarity);
                push(
                    &mut branch.past,
                    self.past_memory(*occurrence, checked, memory)?,
                )?;
            }
        }
        if self.mixed_history {
            self.keys.history_key(&HistoryBuchiState {
                phase,
                branch,
                assertions,
                acceptance,
            })
        } else {
            if !assertions.is_empty() || !acceptance.is_empty() {
                return Err(KeyRefusal::Members);
            }
            let state = match (phase, self.guarded) {
                (Some(phase), true) => BuchiState::Guarded(phase, branch),
                (Some(phase), false) => BuchiState::Each(phase, branch),
                (None, _) => BuchiState::Elementary(branch),
            };
            self.keys.key(&state)
        }
    }

    fn source_node(&self, source: u64) -> Result<(usize, &FormulaNode), KeyRefusal> {
        let nodes = self.formula.nodes();
        let distance = usize::try_from(source).map_err(|_| KeyRefusal::Unresolved)?;
        let index = nodes
            .len()
            .checked_sub(1)
            .and_then(|last| last.checked_sub(distance))
            .ok_or(KeyRefusal::Unresolved)?;
        Ok((index, &nodes[index]))
    }

    fn occurrences(
        &self,
        source: LiveOccurrence,
        historical: bool,
    ) -> Result<impl Iterator<Item = Occurrence> + '_, KeyRefusal> {
        let (index, _) = self.source_node(source.source)?;
        let polarity = if source.positive {
            Polarity::Positive
        } else {
            Polarity::Negative
        };
        Ok(self.paths[index]
            .iter()
            .filter(move |path| path.positive == source.positive || (historical && path.under_past))
            .map(move |path| Occurrence::new(path.steps.clone(), polarity)))
    }

    fn future_debt(
        &self,
        fact: &LiveAssertion,
        occurrence: Occurrence,
    ) -> Result<HistoryDebt, KeyRefusal> {
        let (index, node) = self.source_node(fact.occurrence.source)?;
        let (lower, upper) = interval(node)?;
        let interval = fact.interval;
        let Some(end) = interval.end else {
            return Ok(if interval.start == 0 {
                HistoryDebt::Obligation(Obligation::Current(occurrence))
            } else {
                HistoryDebt::Window(Window::Shift(occurrence, interval.start))
            });
        };
        let least = matches!(
            node,
            FormulaNode::Unary {
                operator: UnaryTemporal::Eventually,
                ..
            } | FormulaNode::Binary {
                operator: BinaryTemporal::Until,
                ..
            }
        ) == fact.occurrence.positive;
        let common = lower == 0 && !self.nested_interval[index];
        if !upper.is_some_and(|upper| end <= upper) || interval.start > lower {
            return Err(KeyRefusal::Unresolved);
        }
        let window = if common && least {
            Window::Deadline(occurrence, end)
        } else if common {
            Window::Extent(occurrence, end)
        } else {
            Window::Offsets(occurrence, vec![(interval.start, end)])
        };
        Ok(HistoryDebt::Window(window))
    }

    fn past_memory(
        &self,
        source: LiveOccurrence,
        occurrence: Occurrence,
        memory: &LivePastMemory,
    ) -> Result<PastMemory, KeyRefusal> {
        let (_, node) = self.source_node(source.source)?;
        let operator = past_operator(node).ok_or(KeyRefusal::Unresolved)?;
        let (lower, upper) = interval(node)?;
        let dual = !source.positive;
        let path = occurrence.path;
        match memory {
            LivePastMemory::Latest { age } => {
                let expired = u128::from(upper.ok_or(KeyRefusal::Unresolved)?) + 1;
                Ok(PastMemory::Age {
                    path,
                    operator,
                    age: age.map_or(expired, u128::from),
                })
            }
            LivePastMemory::Window {
                tail: Some(tail), ..
            } if lower == 0 => {
                let recurrence = matches!(operator, PastOperator::Since | PastOperator::Triggered);
                let value = *tail ^ (recurrence && operator == PastOperator::Triggered);
                Ok(PastMemory::Flag {
                    path,
                    operator,
                    value,
                })
            }
            LivePastMemory::Window { bands, tail } if self.counted => {
                let invert = matches!(
                    operator,
                    PastOperator::Historically | PastOperator::Triggered
                );
                let mut buckets = Vec::new();
                for band in bands {
                    let transform = match band.transform {
                        HistoryTransform::Carry => [false, true],
                        HistoryTransform::Reject => [false, false],
                        HistoryTransform::Witness => [true, true],
                    };
                    let transform = if invert {
                        [!transform[1], !transform[0]]
                    } else {
                        transform
                    };
                    self.reserve_range(&mut buckets, band)?;
                    buckets.extend(
                        (band.youngest..=band.oldest).map(|distance| DistanceBucket {
                            distance,
                            transform,
                        }),
                    );
                }
                Ok(PastMemory::DistanceHistory {
                    path,
                    buckets,
                    tail: tail.map(|value| value ^ invert),
                })
            }
            LivePastMemory::Window { bands, tail } => {
                let mut operands = Vec::new();
                for (index, _) in node.operands().enumerate() {
                    let mut operand_path = path.clone();
                    push(
                        &mut operand_path,
                        u64::try_from(index).map_err(|_| KeyRefusal::Encoding)?,
                    )?;
                    let mut offsets = Vec::new();
                    for band in bands {
                        let bits = band.operands.ok_or(KeyRefusal::Unresolved)?;
                        if bits[index] != dual {
                            self.reserve_range(&mut offsets, band)?;
                            let first = band.youngest.checked_add(1).ok_or(KeyRefusal::Encoding)?;
                            let last = band.oldest.checked_add(1).ok_or(KeyRefusal::Encoding)?;
                            offsets.extend(first..=last);
                        }
                    }
                    push(
                        &mut operands,
                        HistoryOperand {
                            path: operand_path,
                            offsets,
                        },
                    )?;
                }
                Ok(match tail {
                    Some(tail) => PastMemory::ShiftHistory {
                        path,
                        operands,
                        tail: *tail ^ (operator == PastOperator::Triggered),
                    },
                    None => PastMemory::History { path, operands },
                })
            }
            LivePastMemory::Previous { .. } => Err(KeyRefusal::Unresolved),
        }
    }

    fn reserve_range<T>(&self, values: &mut Vec<T>, band: &HistoryBand) -> Result<(), KeyRefusal> {
        let len = u128::from(band.oldest) - u128::from(band.youngest) + 1;
        if len + values.len() as u128 > u128::from(self.keys.max_key_bytes()) {
            return Err(KeyRefusal::Encoding);
        }
        reserve(
            values,
            usize::try_from(len).map_err(|_| KeyRefusal::Encoding)?,
        )
    }
}

fn owns_operand(past: &Occurrence, operand: u8, occurrence: &Occurrence) -> bool {
    occurrence.path.starts_with(&past.path)
        && occurrence.path.get(past.path.len()) == Some(&u64::from(operand))
}

fn is_future(node: &FormulaNode) -> bool {
    matches!(
        node,
        FormulaNode::Unary {
            operator: UnaryTemporal::Eventually | UnaryTemporal::Always,
            ..
        } | FormulaNode::Binary {
            operator: BinaryTemporal::Until | BinaryTemporal::Release,
            ..
        }
    )
}

fn past_operator(node: &FormulaNode) -> Option<PastOperator> {
    match node {
        FormulaNode::Unary {
            operator: UnaryTemporal::Once,
            ..
        } => Some(PastOperator::Once),
        FormulaNode::Unary {
            operator: UnaryTemporal::Historically,
            ..
        } => Some(PastOperator::Historically),
        FormulaNode::Binary {
            operator: BinaryTemporal::Since,
            ..
        } => Some(PastOperator::Since),
        FormulaNode::Binary {
            operator: BinaryTemporal::Triggered,
            ..
        } => Some(PastOperator::Triggered),
        _ => None,
    }
}

fn interval(node: &FormulaNode) -> Result<(u64, Option<u64>), KeyRefusal> {
    let interval = match node {
        FormulaNode::Unary { interval, .. } | FormulaNode::Binary { interval, .. } => {
            interval.as_ref()
        }
        _ => return Err(KeyRefusal::Unresolved),
    };
    match interval {
        None => Ok((0, None)),
        Some(CheckedInterval::Timed(_)) => Err(KeyRefusal::Unresolved),
        Some(CheckedInterval::Steps(interval)) => {
            let upper = match interval.upper() {
                filament_semantic_value::bound::TemporalUpper::Finite(upper) => Some(upper),
                filament_semantic_value::bound::TemporalUpper::Open => None,
            };
            Ok((interval.lower(), upper))
        }
    }
}

fn reserve<T>(values: &mut Vec<T>, additional: usize) -> Result<(), KeyRefusal> {
    values.try_reserve(additional).map_err(|_| {
        KeyRefusal::Canonical(EncodingRefusal::Allocation {
            requested: additional.saturating_mul(std::mem::size_of::<T>()),
        })
    })
}

fn push<T>(values: &mut Vec<T>, value: T) -> Result<(), KeyRefusal> {
    reserve(values, 1)?;
    values.push(value);
    Ok(())
}
