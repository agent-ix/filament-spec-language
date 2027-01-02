// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reconstruct before-origin operand assertions from the checked formula.

use std::collections::BTreeMap;

use super::super::formula::{FutureKind, PastKind};
use super::{
    invariant, AutomatonError, AutomatonNodeId, Config, Next, Node, PendingInterval, Translator,
    VirtualRun, Window,
};

type Owner = (AutomatonNodeId, u64);
type Debts = BTreeMap<Owner, Next>;

pub(super) fn virtual_seeds(
    translator: &Translator,
    origin: &Config,
) -> Result<Vec<Config>, AutomatonError> {
    translator.poll_live()?;
    let boundary = Boundary::new(translator)?;
    let mut seeds = vec![origin.clone()];
    for &id in &translator.order {
        let Node::Past {
            kind,
            window: Window::Closed { lower, upper },
            ..
        } = translator.ir.node(id)?
        else {
            continue;
        };
        // The origin letter supplies the only sample of a zero-width
        // window. A stationary pure history is seeded during translation.
        if upper == 0 || !boundary.needs_samples(id)? {
            continue;
        }
        let stationary = boundary.steady_before(id)?;
        let mut age = u128::from(upper).min(stationary);
        let mut through = upper;
        let mut alternatives: Vec<_> = seeds.into_iter().map(|seed| (seed, Vec::new())).collect();
        while age != 0 {
            translator.poll_live()?;
            let mut expanded = Vec::new();
            let choices = boundary.operands(id, age)?;
            let youngest = u64::try_from(age).map_err(|_| invariant("virtual-sample-age"))?;
            for (seed, retained) in alternatives {
                for (guard, witness, debts) in &choices {
                    translator.reserve_live(&mut expanded, 1)?;
                    let mut seed = seed.clone();
                    merge(&mut seed.history, debts);
                    let mut retained = retained.clone();
                    translator.reserve_live(&mut retained, 1)?;
                    retained.push(VirtualRun {
                        youngest,
                        oldest: through,
                        guard: *guard,
                        witness: *witness,
                    });
                    expanded.push((seed, retained));
                }
            }
            alternatives = expanded;
            age -= 1;
            through = youngest - 1;
        }
        let past = translator.past(kind, Window::Closed { lower, upper });
        seeds = alternatives
            .into_iter()
            .map(|(mut seed, mut runs)| {
                runs.reverse();
                seed.memory.insert(id, past.seed_closed(&runs));
                seed
            })
            .collect();
    }
    Ok(seeds)
}

struct Boundary<'a> {
    translator: &'a Translator,
    stable_age: Vec<u128>,
    booleans: Vec<Option<bool>>,
}

impl<'a> Boundary<'a> {
    fn new(translator: &'a Translator) -> Result<Self, AutomatonError> {
        let mut stable_age = vec![1_u128; translator.ir.len()];
        let mut booleans: Vec<Option<bool>> = vec![None; translator.ir.len()];
        for &id in &translator.order {
            translator.poll_live()?;
            let node = translator.ir.node(id)?;
            let children = super::Ir::operands(node).into_iter().flatten();
            let span = children
                .map(|child| stable_age[child.index()])
                .max()
                .unwrap_or(1);
            let added = match node {
                Node::Future {
                    window: Window::Closed { upper, .. },
                    ..
                } => u128::from(upper) + 1,
                Node::Future {
                    window: Window::From { lower },
                    ..
                } => u128::from(lower) + 1,
                _ => 0,
            };
            stable_age[id.index()] = span
                .checked_add(added)
                .ok_or_else(|| invariant("virtual-span"))?;
            let value = |operand: AutomatonNodeId| booleans[operand.index()];
            let virtual_value = match node {
                Node::Constant(value) => Some(value),
                Node::Atom(_) => Some(false),
                Node::Not(operand) => value(operand).map(|truth| !truth),
                Node::And(left, right) => match (value(left), value(right)) {
                    (Some(false), _) | (_, Some(false)) => Some(false),
                    (Some(true), value) | (value, Some(true)) => value,
                    _ => None,
                },
                Node::Or(left, right) => match (value(left), value(right)) {
                    (Some(true), _) | (_, Some(true)) => Some(true),
                    (Some(false), value) | (value, Some(false)) => value,
                    _ => None,
                },
                Node::Past { .. } | Node::Future { .. } => None,
            };
            booleans[id.index()] = translator.constants[id.index()].or(virtual_value);
        }
        Ok(Self {
            translator,
            stable_age,
            booleans,
        })
    }

    fn steady_before(&self, id: AutomatonNodeId) -> Result<u128, AutomatonError> {
        self.stable_age
            .get(id.index())
            .copied()
            .ok_or_else(|| invariant("virtual-span-node"))
    }

    fn needs_samples(&self, recurrence: AutomatonNodeId) -> Result<bool, AutomatonError> {
        let Node::Past { left, right, .. } = self.translator.ir.node(recurrence)? else {
            return Err(invariant("virtual-history-node"));
        };
        Ok(left
            .into_iter()
            .chain([right])
            .any(|operand| self.booleans[operand.index()].is_none()))
    }

    fn operands(
        &self,
        recurrence: AutomatonNodeId,
        age: u128,
    ) -> Result<Vec<(bool, bool, Debts)>, AutomatonError> {
        let Node::Past { kind, .. } = self.translator.ir.node(recurrence)? else {
            return Err(invariant("virtual-history-node"));
        };
        if kind == PastKind::Once {
            return Ok(self
                .sample((recurrence, 0), age)?
                .into_iter()
                .map(|(witness, debts)| (true, witness, debts))
                .collect());
        }
        let guards = self.sample((recurrence, 0), age)?;
        let witnesses = self.sample((recurrence, 1), age)?;
        let mut readings = Vec::new();
        for (guard, guard_debts) in guards {
            for (witness, witness_debts) in &witnesses {
                self.translator.reserve_live(&mut readings, 1)?;
                let mut debts = guard_debts.clone();
                merge(&mut debts, witness_debts);
                readings.push((guard, *witness, debts));
            }
        }
        Ok(readings)
    }

    fn sample(&self, owner: Owner, age: u128) -> Result<Vec<(bool, Debts)>, AutomatonError> {
        let plan = self
            .translator
            .history_samples
            .iter()
            .find(|plan| (plan.recurrence, plan.operand) == owner)
            .ok_or_else(|| invariant("virtual-history-operand-plan"))?;
        let mut readings = Vec::new();
        for (truth, signed) in [(false, plan.truth.1), (true, plan.truth.0)] {
            let assertions = self.assertion(owner, signed, age)?;
            self.translator.reserve_live(&mut readings, assertions.len())?;
            readings.extend(assertions.into_iter().map(|debts| (truth, debts)));
        }
        Ok(readings)
    }

    fn assertion(
        &self,
        owner: Owner,
        signed: AutomatonNodeId,
        age: u128,
    ) -> Result<Vec<Debts>, AutomatonError> {
        self.translator.poll_live()?;
        if age == 0 {
            let next = Next {
                must: [signed].into(),
                ..Next::default()
            };
            return Ok(vec![BTreeMap::from([(owner, next)])]);
        }
        if let Some(value) = self.booleans[signed.index()] {
            return Ok(if value {
                vec![Debts::new()]
            } else {
                Vec::new()
            });
        }
        match self.translator.ir.node(signed)? {
            Node::And(left, right) => {
                let left = self.assertion(owner, left, age)?;
                let right = self.assertion(owner, right, age)?;
                conjoin(self.translator, left, &right)
            }
            Node::Or(left, right) => {
                let mut cases = self.assertion(owner, left, age)?;
                let right = self.assertion(owner, right, age)?;
                self.translator.reserve_live(&mut cases, right.len())?;
                cases.extend(right);
                Ok(cases)
            }
            Node::Past { .. } => self.past_assertion(signed, age, true),
            Node::Not(past) => self.past_assertion(past, age, false),
            Node::Future {
                kind,
                window,
                left,
                right,
            } => self.future_assertion(owner, signed, kind, window, left, right, age),
            Node::Constant(_) | Node::Atom(_) => Err(invariant("virtual-atom-has-fixed-truth")),
        }
    }

    fn past_assertion(
        &self,
        recurrence: AutomatonNodeId,
        age: u128,
        required: bool,
    ) -> Result<Vec<Debts>, AutomatonError> {
        let Node::Past { kind, window, .. } = self.translator.ir.node(recurrence)? else {
            return Err(invariant("virtual-past-assertion"));
        };
        let youngest = u128::from(window.lower());
        let stationary = self
            .steady_before(recurrence)?
            .saturating_sub(age)
            .max(youngest);
        let mut distance = match window {
            Window::From { .. } => stationary,
            Window::Closed { upper, .. } => stationary.min(u128::from(upper)),
        };
        let mut cases = vec![(false, Debts::new())];
        loop {
            self.translator.poll_live()?;
            let at = age
                .checked_add(distance)
                .ok_or_else(|| invariant("virtual-past-distance"))?;
            let samples = self.operands(recurrence, at)?;
            let mut extended = Vec::new();
            for (older, inherited) in cases {
                for (guard, witness, sampled) in &samples {
                    self.translator.reserve_live(&mut extended, 1)?;
                    let mut debts = inherited.clone();
                    merge(&mut debts, sampled);
                    let carried = older && (kind == PastKind::Once || *guard);
                    extended.push((*witness || carried, debts));
                }
            }
            cases = extended;
            if distance == youngest {
                break;
            }
            distance -= 1;
        }
        Ok(cases
            .into_iter()
            .filter_map(|(truth, debts)| (truth == required).then_some(debts))
            .collect())
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "operator shape and source anchor are independent"
    )]
    fn future_assertion(
        &self,
        owner: Owner,
        signed: AutomatonNodeId,
        kind: FutureKind,
        window: Window,
        left: Option<AutomatonNodeId>,
        right: AutomatonNodeId,
        age: u128,
    ) -> Result<Vec<Debts>, AutomatonError> {
        let node = self.translator.ir.core(signed);
        let mut age = age.min(self.steady_before(signed)?);
        let mut lower = window.lower();
        let mut upper = match window {
            Window::Closed { upper, .. } => Some(upper),
            Window::From { .. } => None,
        };
        let skip = lower.min(u64::try_from(age - 1).unwrap_or(u64::MAX));
        lower -= skip;
        upper = upper.map(|upper| upper - skip);
        age -= u128::from(skip);
        let mut partial = vec![Debts::new()];
        let mut settled = Vec::new();
        loop {
            self.translator.poll_live()?;
            if partial.is_empty() {
                return Ok(settled);
            }
            if lower == 0 {
                let witness = self.assertion(owner, right, age)?;
                if kind.is_eventuality() {
                    let witnessed = conjoin(self.translator, partial.clone(), &witness)?;
                    self.translator.reserve_live(&mut settled, witnessed.len())?;
                    settled.extend(witnessed);
                    if let Some(guard) = left {
                        partial = conjoin(self.translator, partial, &self.assertion(owner, guard, age)?)?;
                    }
                } else {
                    partial = conjoin(self.translator, partial, &witness)?;
                    if let Some(release) = left {
                        let released = conjoin(
                            self.translator,
                            partial.clone(),
                            &self.assertion(owner, release, age)?,
                        )?;
                        self.translator.reserve_live(&mut settled, released.len())?;
                        settled.extend(released);
                    }
                }
            }
            if upper == Some(0) {
                if !kind.is_eventuality() {
                    self.translator.reserve_live(&mut settled, partial.len())?;
                    settled.extend(partial);
                }
                return Ok(settled);
            }
            if age == 1 {
                self.translator.reserve_live(&mut settled, partial.len())?;
                for mut branch in partial {
                    self.translator.poll_live()?;
                    branch
                        .entry(owner)
                        .or_default()
                        .intervals
                        .insert(PendingInterval { node, lower, upper });
                    settled.push(branch);
                }
                return Ok(settled);
            }
            age -= 1;
            lower = lower.saturating_sub(1);
            upper = upper.map(|remaining| remaining - 1);
        }
    }
}

fn conjoin(translator: &Translator, left: Vec<Debts>, right: &[Debts]) -> Result<Vec<Debts>, AutomatonError> {
    let mut branches = Vec::new();
    for held in left {
        for extra in right {
            translator.reserve_live(&mut branches, 1)?;
            let mut combined = held.clone();
            merge(&mut combined, extra);
            branches.push(combined);
        }
    }
    Ok(branches)
}

fn merge(debts: &mut Debts, extra: &Debts) {
    for (&owner, added) in extra {
        let owned = debts.entry(owner).or_default();
        owned.must.extend(&added.must);
        owned.intervals.extend(&added.intervals);
    }
}
