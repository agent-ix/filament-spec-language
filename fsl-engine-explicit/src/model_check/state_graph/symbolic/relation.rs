// SPDX-License-Identifier: AGPL-3.0-or-later

use std::fmt::Write as _;

use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    native_ir::{NativeFieldLayout, NativeFrameAction, NativeFrameObject, NativeModelIr},
    ModelSimState, ModelSystem,
};
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;

use super::solver::Solver;
use super::terms::{and, bv, integer_domain, state, Formula, MAX_VALUE, VALUE_BITS};

const ACTION_BITS: u8 = 8;
const DISTANCE_BITS: u8 = 16;

pub(super) struct Relation<'a> {
    pub(super) fields: &'a [NativeFieldLayout],
    pub(super) actions: Vec<Action<'a>>,
    presence_bit: usize,
    domains: Vec<u8>,
}

pub(super) struct Action<'a> {
    pub(super) operation: &'a str,
    writes: Option<usize>,
    conditions: Vec<Formula>,
}

/// The relaxed shortest distance to each field value, for every root.
pub(super) struct Frontier {
    distances: Vec<Vec<Vec<Option<usize>>>>,
    initial: usize,
    depth: usize,
}

impl Frontier {
    pub(super) fn query(&self) -> String {
        and(self.distances.iter().enumerate().map(|(index, root)| {
            let lower = smt_distance(root, self.depth);
            let relation = if self.initial == index { "=" } else { "bvuge" };
            format!("({relation} {lower} {})", bv(self.depth, DISTANCE_BITS))
        }))
    }

    pub(super) fn contains(&self, row: &[u8]) -> bool {
        self.distances.iter().enumerate().all(|(index, root)| {
            self.lower_bound(root, row).is_some_and(|lower| {
                if self.initial == index {
                    lower == self.depth
                } else {
                    lower >= self.depth
                }
            })
        })
    }

    pub(super) fn distance_from_initial(&self, row: &[u8]) -> Option<usize> {
        self.lower_bound(self.distances.get(self.initial)?, row)
    }

    fn lower_bound(&self, root: &[Vec<Option<usize>>], row: &[u8]) -> Option<usize> {
        if root.len() != row.len() {
            return None;
        }
        Some(
            root.iter()
                .zip(row)
                .map(|(field, &value)| {
                    field
                        .get(usize::from(value))
                        .copied()
                        .flatten()
                        .unwrap_or(self.depth + 1)
                })
                .sum(),
        )
    }
}

impl<'a> Relation<'a> {
    pub(super) fn lower(
        ir: &'a NativeModelIr,
        limits: ModelCheckLimits,
        max_candidates: u64,
    ) -> Option<Self> {
        let [object] = ir.layout.objects.as_slice() else {
            return None;
        };
        let [variant] = object.variants.as_slice() else {
            return None;
        };
        let fields = variant.fields.as_slice();
        if fields.is_empty()
            || fields.len() > 32
            || ir.operations.is_empty()
            || ir.operations.len() > 128
        {
            return None;
        }
        let mut states = 1_u64;
        let mut domains = Vec::new();
        for field in fields {
            let (lower, upper) = integer_domain(&field.domain)?;
            if field.optional || lower != 0 || upper > MAX_VALUE {
                return None;
            }
            states = states.checked_mul(u64::from(upper) + 1)?;
            domains.push(upper);
        }
        if usize::try_from(states).ok()? > limits.limits.max_states {
            return None;
        }
        let indices: Vec<_> = fields.iter().map(|field| field.index).collect();
        // Invariant findings do not remove successors on the concrete route.
        // An invariant with an unsupported or partial expression still bars
        // this total fragment.
        for invariant in &ir.invariants {
            Formula::lower(invariant, &indices)?;
        }
        let mut candidates = 0_u64;
        let mut operations = std::collections::BTreeSet::new();
        let mut actions = Vec::new();
        for operation in &ir.operations {
            if operation.receiver_variant != variant.declaration
                || !operation.parameters.is_empty()
                || !operations.insert(&operation.operation_text)
            {
                return None;
            }
            let writes = match operation.frame.as_slice() {
                [] => None,
                [NativeFrameAction::WriteField {
                    object: NativeFrameObject::Receiver(0),
                    field,
                    ..
                }] => Some(indices.iter().position(|index| index == field)?),
                _ => return None,
            };
            candidates += writes.map_or(1, |field| u64::from(domains[field]) + 1);
            let conditions = operation
                .preconditions
                .iter()
                .chain(&operation.postconditions)
                .map(|clause| Formula::lower(clause, &indices))
                .collect::<Option<Vec<_>>>()?;
            actions.push(Action {
                operation: &operation.operation_text,
                writes,
                conditions,
            });
        }
        if candidates > max_candidates
            || usize::try_from(states.checked_mul(candidates)?).ok()?
                > limits.limits.max_transitions
        {
            return None;
        }
        Some(Self {
            fields,
            actions,
            domains,
            presence_bit: object.presence_bit,
        })
    }

    pub(super) fn row(
        &self,
        state: &ModelSimState,
        system: &ModelSystem<'_>,
        ctx: &EvalContext<'_>,
    ) -> Option<Vec<u8>> {
        let packed = system.pack_state(state, ctx).ok()??;
        packed
            .with_row_bytes(|row| {
                if (row.get(self.presence_bit / 8)? >> (self.presence_bit % 8)) & 1 == 0 {
                    return None;
                }
                self.fields
                    .iter()
                    .zip(&self.domains)
                    .map(|(field, upper)| {
                        let mut value = 0;
                        for bit in 0..field.bit_width {
                            let offset = field.bit_offset.checked_add(usize::from(bit))?;
                            let set = (row.get(offset / 8)? >> (offset % 8)) & 1;
                            value |= set.checked_shl(u32::from(bit))?;
                        }
                        (value <= *upper).then_some(value)
                    })
                    .collect()
            })
            .ok()?
    }

    pub(super) fn declare_state(&self, solver: &mut Solver, depth: usize) {
        for (field, upper) in self.domains.iter().enumerate() {
            let symbol = state(depth, field);
            solver.write(format_args!(
                "(declare-const {symbol} (_ BitVec {VALUE_BITS}))\n(assert (bvule {symbol} {}))\n",
                bv(upper, VALUE_BITS)
            ));
        }
    }

    pub(super) fn step(&self, solver: &mut Solver, depth: usize) {
        self.declare_state(solver, depth + 1);
        solver.write(format_args!(
            "(declare-const a{depth} (_ BitVec {ACTION_BITS}))\n(assert (or"
        ));
        for (index, action) in self.actions.iter().enumerate() {
            let case = and(std::iter::once(choice(depth, index)).chain(
                action
                    .conditions
                    .iter()
                    .map(|clause| clause.smt(depth, depth + 1)),
            ));
            solver.write(format_args!(" {case}"));
        }
        solver.write(format_args!(" false))\n"));
        for field in 0..self.fields.len() {
            let unchanged = and(self
                .actions
                .iter()
                .enumerate()
                .filter(|(_, action)| action.writes == Some(field))
                .map(|(index, _)| format!("(not {})", choice(depth, index))));
            solver.write(format_args!(
                "(assert (=> {unchanged} (= {} {})))\n",
                state(depth, field),
                state(depth + 1, field)
            ));
        }
    }

    /// Every concrete transition changes at most one field. Ignoring other
    /// fields produces a superset of that field's updates. The sum of the
    /// local shortest distances is consequently a lower bound on the number
    /// of concrete steps from a root to any state.
    pub(super) fn frontier(&self, roots: &[Vec<u8>], initial: usize, depth: usize) -> Frontier {
        let distances = roots
            .iter()
            .map(|root| {
                root.iter()
                    .zip(&self.domains)
                    .enumerate()
                    .map(|(field, (&root, &upper))| self.distances(field, root, upper))
                    .collect()
            })
            .collect();
        Frontier {
            distances,
            initial,
            depth,
        }
    }

    fn distances(&self, field: usize, initial: u8, upper: u8) -> Vec<Option<usize>> {
        let actions: Vec<_> = self
            .actions
            .iter()
            .filter(|action| action.writes == Some(field))
            .collect();
        let mut distances = vec![None; usize::from(upper) + 1];
        let mut pending = std::collections::VecDeque::from([(initial, 0)]);
        distances[usize::from(initial)] = Some(0);
        while let Some((before, distance)) = pending.pop_front() {
            for after in 0..=upper {
                if distances[usize::from(after)].is_none()
                    && actions.iter().any(|action| {
                        action
                            .conditions
                            .iter()
                            .all(|term| term.permits(field, before, after))
                    })
                {
                    distances[usize::from(after)] = Some(distance + 1);
                    pending.push_back((after, distance + 1));
                }
            }
        }
        distances
    }
}

fn smt_distance(root: &[Vec<Option<usize>>], depth: usize) -> String {
    let mut sum = String::from("(bvadd");
    for (field, distances) in root.iter().enumerate() {
        let mut term = bv(depth + 1, DISTANCE_BITS);
        for (value, distance) in distances.iter().enumerate().rev() {
            if let Some(distance) = distance {
                term = format!(
                    "(ite (= {} {}) {} {term})",
                    state(depth, field),
                    bv(value, VALUE_BITS),
                    bv(distance, DISTANCE_BITS),
                );
            }
        }
        let _ = write!(sum, " {term}");
    }
    let _ = write!(sum, " {})", bv(0, DISTANCE_BITS));
    sum
}

pub(super) fn choice(depth: usize, index: usize) -> String {
    format!("(= a{depth} {})", bv(index, ACTION_BITS))
}

pub(super) fn row_matches(depth: usize, row: &[u8]) -> String {
    and(row
        .iter()
        .enumerate()
        .map(|(field, value)| format!("(= {} {})", state(depth, field), bv(value, VALUE_BITS))))
}
