// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned model reads from original checked declarations.

use filament_checked::model::function::CheckedFunctions;
use filament_exact::{Cancel, Integer, Rational};
use fsl_replay::{
    HybridBox, HybridFired, HybridInitialHull, HybridInterval, HybridReplayMeter, HybridTri,
};
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{CheckedHybridModel, CompareOp, HybridTerm};
use ix_trace_rs::implements;
use std::time::Instant;

use super::definedness::{self, Def};
use super::expression::{self, Reads};
use super::interval;
use super::resources::{Resources, Stop};
use super::source::{Cursor, Head, Instruction, Source};
use super::structure;

pub(crate) struct Reader<'g, 'r> {
    functions: Option<&'g CheckedFunctions>,
    pub(super) source: Source<'g>,
    pub(super) model: &'g CheckedHybridModel,
    pub(super) resources: Resources<'r>,
    admitted: Vec<bool>,
}

fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
}
fn reads(bx: &[HybridInterval]) -> Reads<'_> {
    Reads {
        current: bx,
        activation: &[],
        captures: &[],
    }
}

impl<'g, 'r> Reader<'g, 'r> {
    pub(crate) fn new(
        graph: &'g SourceCheckedGraph,
        model: &'g CheckedHybridModel,
        meter: &'r mut HybridReplayMeter,
        cancel: &'r Cancel,
        deadline: Option<Instant>,
    ) -> Result<Self, Stop> {
        Self::with_functions(
            Some(graph.checked().functions()),
            model,
            meter,
            cancel,
            deadline,
        )
    }

    pub(crate) fn with_functions(
        functions: Option<&'g CheckedFunctions>,
        model: &'g CheckedHybridModel,
        meter: &'r mut HybridReplayMeter,
        cancel: &'r Cancel,
        deadline: Option<Instant>,
    ) -> Result<Self, Stop> {
        let mut reader = Self {
            functions,
            source: Source::with_functions(functions),
            model,
            resources: Resources {
                meter,
                cancel,
                deadline,
            },
            admitted: Vec::with_capacity(model.modes.len()),
        };
        let scratch = reader.source.scratch();
        // Preserve original eager expansion/refusal order without retaining an
        // expanded model: initial entries, then each mode's declarations.
        for initial in &model.initial {
            reader.validate(&initial.condition)?;
        }
        for mode in &model.modes {
            reader.validate(&mode.invariant)?;
            for rate in &mode.rates {
                reader.validate(rate)?;
            }
            for transition in &mode.transitions {
                reader.validate(&transition.guard)?;
                for reset in &transition.resets {
                    reader.validate(&reset.value)?;
                }
            }
            let mut admitted = true;
            for rate in &mode.rates {
                let cursor = reader.source.root(rate);
                if !structure::features(&mut reader.source, cursor, &reader.resources)?.plain() {
                    admitted = false;
                    break;
                }
            }
            if admitted {
                let root = reader.source.root(&mode.invariant);
                for conjunct in structure::conjuncts(&mut reader.source, root, &reader.resources)? {
                    if let Some((_, bound, op)) =
                        structure::bound(&mut reader.source, conjunct, &reader.resources)?
                    {
                        if op != CompareOp::Ne
                            && !structure::features(&mut reader.source, bound, &reader.resources)?
                                .plain()
                        {
                            admitted = false;
                            break;
                        }
                    }
                }
            }
            reader.admitted.push(admitted);
        }
        reader.source.release(scratch);
        Ok(reader)
    }

    fn validate(&mut self, term: &'g HybridTerm) -> Result<(), Stop> {
        self.source
            .validate(self.source.root(term), &self.resources)
    }

    /// Install the caller's already-computed original solver deadline after
    /// preparation. This changes neither the meter nor the cancellation token.
    pub(crate) fn set_deadline(&mut self, deadline: Option<Instant>) {
        self.resources.deadline = deadline;
    }

    pub(crate) fn probe(
        &mut self,
        claim: &'g fsl_semantics::check::CheckedHybridClaim,
        certificate: &fsl_replay::HybridCertificate,
        coverage: &fsl_replay::HybridProofCoverage,
    ) -> Result<fsl_replay::HybridProbeOutcome, Stop> {
        super::probe::flowpipe(
            self.model,
            self.functions,
            claim,
            certificate,
            coverage,
            &mut self.resources,
        )
    }

    pub(crate) fn variables(&self) -> usize {
        self.model.variables.len()
    }
    pub(crate) fn modes(&self) -> usize {
        self.model.modes.len()
    }
    pub(crate) fn transitions(&self, mode: usize) -> usize {
        self.model.modes[mode].transitions.len()
    }
    pub(crate) fn target(&self, mode: usize, transition: usize) -> usize {
        self.model.modes[mode].transitions[transition].target.get()
    }
    pub(crate) fn initial_entries(&self) -> usize {
        self.model.initial.len()
    }
    pub(crate) fn initial_mode(&self, entry: usize) -> usize {
        self.model.initial[entry].mode.get()
    }

    fn num(&mut self, cursor: Cursor<'g>, bx: &[HybridInterval]) -> Result<HybridInterval, Stop> {
        Ok(expression::read(
            &mut self.source,
            cursor,
            &reads(bx),
            &zero(),
            &mut self.resources,
        )?
        .number())
    }

    fn defined(&mut self, cursor: Cursor<'g>, bx: &[HybridInterval]) -> Result<Def, Stop> {
        definedness::read(
            &mut self.source,
            cursor,
            &reads(bx),
            &zero(),
            &mut self.resources,
        )
    }

    fn reading(
        &mut self,
        cursor: Cursor<'g>,
        bx: &[HybridInterval],
    ) -> Result<(HybridTri, Def), Stop> {
        definedness::reading(
            &mut self.source,
            cursor,
            &reads(bx),
            &zero(),
            &mut self.resources,
        )
    }

    /// One unit for each effective narrowing bound, in source conjunct order.
    pub(super) fn contract(
        &mut self,
        conditions: &[Cursor<'g>],
        bx: HybridBox,
    ) -> Result<Option<HybridBox>, Stop> {
        let scratch = self.source.scratch();
        let result = self.contract_inner(conditions, bx);
        self.source.release(scratch);
        result
    }

    #[implements("FSpec-FR-652-AC-10")]
    fn contract_inner(
        &mut self,
        conditions: &[Cursor<'g>],
        mut bx: HybridBox,
    ) -> Result<Option<HybridBox>, Stop> {
        let mut conjuncts = Vec::new();
        for condition in conditions {
            conjuncts.extend(structure::conjuncts(
                &mut self.source,
                *condition,
                &self.resources,
            )?);
        }
        for conjunct in conjuncts {
            let Some((variable, bound, op)) =
                structure::bound(&mut self.source, conjunct, &self.resources)?
            else {
                continue;
            };
            if variable >= bx.len() || op == CompareOp::Ne {
                continue;
            }
            let value = self.num(bound, &bx)?;
            let limit = match op {
                CompareOp::Eq => value,
                CompareOp::Lt | CompareOp::Le => HybridInterval {
                    lower: None,
                    upper: value.upper,
                },
                CompareOp::Gt | CompareOp::Ge => HybridInterval {
                    lower: value.lower,
                    upper: None,
                },
                CompareOp::Ne => unreachable!("non-narrowing relation was skipped"),
            };
            let Some(meet) = interval::intersect(&bx[variable], &limit) else {
                return Ok(None);
            };
            bx[variable] = meet;
        }
        Ok(Some(bx))
    }

    #[implements("FSpec-FR-193-AC-11")]
    pub(crate) fn initial_hull(&mut self, entry: usize) -> Result<Option<HybridInitialHull>, Stop> {
        let initial = &self.model.initial[entry];
        let condition = self.source.root(&initial.condition);
        let invariant = self
            .source
            .root(&self.model.modes[initial.mode.get()].invariant);
        let Some(hull) = self.contract(
            &[condition, invariant],
            vec![interval::whole(); self.variables()],
        )?
        else {
            return Ok(None);
        };
        let defined =
            self.defined(condition, &hull)?.is_yes() && self.defined(invariant, &hull)?.is_yes();
        Ok(Some(HybridInitialHull { hull, defined }))
    }

    #[implements("FSpec-FR-193-AC-11")]
    pub(crate) fn satisfies_initial(
        &mut self,
        entry: usize,
        point: &[Rational],
    ) -> Result<bool, Stop> {
        let bx = point
            .iter()
            .cloned()
            .map(interval::point)
            .collect::<Vec<_>>();
        let initial = &self.model.initial[entry];
        let condition = self.source.root(&initial.condition);
        let invariant = self
            .source
            .root(&self.model.modes[initial.mode.get()].invariant);
        let (condition, condition_def) = self.reading(condition, &bx)?;
        let (invariant, invariant_def) = self.reading(invariant, &bx)?;
        Ok(condition == HybridTri::True
            && invariant == HybridTri::True
            && condition_def.is_yes()
            && invariant_def.is_yes())
    }

    #[implements("FSpec-FR-652-AC-15")]
    pub(crate) fn invariant(
        &mut self,
        mode: usize,
        bx: &HybridBox,
    ) -> Result<(HybridTri, bool), Stop> {
        let cursor = self.source.root(&self.model.modes[mode].invariant);
        let (truth, definition) = self.reading(cursor, bx)?;
        Ok((truth, definition.is_yes()))
    }

    pub(crate) fn contract_invariant(
        &mut self,
        mode: usize,
        bx: HybridBox,
    ) -> Result<Option<HybridBox>, Stop> {
        self.contract(&[self.source.root(&self.model.modes[mode].invariant)], bx)
    }

    pub(crate) fn rates(
        &mut self,
        mode: usize,
        bx: &HybridBox,
    ) -> Result<Vec<HybridInterval>, Stop> {
        let mut result = Vec::with_capacity(self.model.modes[mode].rates.len());
        for rate in &self.model.modes[mode].rates {
            result.push(self.num(self.source.root(rate), bx)?);
        }
        Ok(result)
    }

    pub(crate) fn flow_defined(&mut self, mode: usize, bx: &HybridBox) -> Result<bool, Stop> {
        let mode = &self.model.modes[mode];
        for term in mode.rates.iter().chain(std::iter::once(&mode.invariant)) {
            if !self.defined(self.source.root(term), bx)?.is_yes() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn condition_strict(&mut self, root: Cursor<'g>, bx: &HybridBox) -> Result<bool, Stop> {
        let mut pending = vec![root];
        while let Some(cursor) = pending.pop() {
            let Head::Node(_, instruction) = self.source.head(cursor, &self.resources)? else {
                return Ok(false);
            };
            match &instruction {
                Instruction::Register(_) => return Ok(false),
                Instruction::Compare(_, left, right) => {
                    let left = expression::raw(
                        &mut self.source,
                        *left,
                        &reads(bx),
                        &zero(),
                        &self.resources,
                    )?
                    .number();
                    let right = expression::raw(
                        &mut self.source,
                        *right,
                        &reads(bx),
                        &zero(),
                        &self.resources,
                    )?
                    .number();
                    if interval::contains_zero(&interval::arithmetic(
                        fsl_semantics::check::ArithmeticOp::Sub,
                        &left,
                        &right,
                    )) {
                        return Ok(false);
                    }
                }
                _ => {}
            }
            // Original strict-condition traversal visits the last operand
            // first; retain that order for the first resource stop.
            pending.extend(structure::children(instruction));
        }
        Ok(true)
    }

    fn strictly_decided(
        &mut self,
        root: Cursor<'g>,
        bx: &HybridBox,
        taken_only: bool,
    ) -> Result<bool, Stop> {
        let scratch = self.source.scratch();
        let result = self.strictly_decided_inner(root, bx, taken_only);
        self.source.release(scratch);
        result
    }

    #[implements("FSpec-FR-652-AC-10", "FSpec-FR-652-AC-15")]
    fn strictly_decided_inner(
        &mut self,
        root: Cursor<'g>,
        bx: &HybridBox,
        taken_only: bool,
    ) -> Result<bool, Stop> {
        self.resources.unit()?;
        let mut pending = vec![root];
        while let Some(cursor) = pending.pop() {
            let Head::Node(_, instruction) = self.source.head(cursor, &self.resources)? else {
                return Ok(false);
            };
            match instruction {
                Instruction::Register(_) => return Ok(false),
                Instruction::Conditional(condition, yes, no) => {
                    if !self.condition_strict(condition, bx)? {
                        return Ok(false);
                    }
                    if taken_only {
                        match expression::raw(
                            &mut self.source,
                            condition,
                            &reads(bx),
                            &zero(),
                            &self.resources,
                        )?
                        .truth()
                        {
                            HybridTri::True => pending.push(yes),
                            HybridTri::False => pending.push(no),
                            HybridTri::Unknown => return Ok(false),
                        }
                    } else {
                        pending.extend([yes, no]);
                    }
                }
                instruction => pending.extend(structure::children(instruction)),
            }
        }
        Ok(true)
    }

    pub(crate) fn rates_strictly_decided(
        &mut self,
        mode: usize,
        bx: &HybridBox,
        taken_only: bool,
    ) -> Result<bool, Stop> {
        for rate in &self.model.modes[mode].rates {
            if !self.strictly_decided(self.source.root(rate), bx, taken_only)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    #[implements("FSpec-FR-652-AC-10")]
    pub(crate) fn picard_holds(
        &mut self,
        mode: usize,
        bx: &HybridBox,
        ap: &HybridBox,
        h: &Rational,
    ) -> Result<bool, Stop> {
        if !self.flow_defined(mode, ap)? {
            return Ok(false);
        }
        let rates = self.rates(mode, ap)?;
        let region = crate::box_arithmetic::box_tube(bx, h, &rates);
        if self.admitted[mode] {
            return Ok(self
                .contract_invariant(mode, region)?
                .is_none_or(|contracted| crate::box_arithmetic::box_within(&contracted, ap)));
        }
        if !self.rates_strictly_decided(mode, ap, false)? {
            return Ok(false);
        }
        Ok(crate::box_arithmetic::box_within(&region, ap))
    }

    #[implements("FSpec-FR-652-AC-10")]
    pub(crate) fn next_box(
        &mut self,
        mode: usize,
        bx: &HybridBox,
        ap: &HybridBox,
        h: &Rational,
    ) -> Result<Option<HybridBox>, Stop> {
        let rates = self.rates(mode, ap)?;
        self.contract_invariant(mode, crate::box_arithmetic::box_advance(bx, h, &rates))
    }

    pub(crate) fn guard_defined(
        &mut self,
        mode: usize,
        transition: usize,
        bx: &HybridBox,
    ) -> Result<bool, Stop> {
        Ok(self
            .defined(
                self.source
                    .root(&self.model.modes[mode].transitions[transition].guard),
                bx,
            )?
            .is_yes())
    }

    pub(crate) fn guard_reading(
        &mut self,
        mode: usize,
        transition: usize,
        bx: &HybridBox,
    ) -> Result<HybridTri, Stop> {
        Ok(self
            .reading(
                self.source
                    .root(&self.model.modes[mode].transitions[transition].guard),
                bx,
            )?
            .0)
    }

    pub(crate) fn resets_defined(
        &mut self,
        mode: usize,
        transition: usize,
        bx: &HybridBox,
    ) -> Result<bool, Stop> {
        for reset in &self.model.modes[mode].transitions[transition].resets {
            if !self.defined(self.source.root(&reset.value), bx)?.is_yes() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    #[implements("FSpec-FR-193-AC-13")]
    pub(crate) fn fire(
        &mut self,
        mode: usize,
        transition: usize,
        bx: &HybridBox,
    ) -> Result<Option<HybridFired>, Stop> {
        let transition = &self.model.modes[mode].transitions[transition];
        let guard = self.source.root(&transition.guard);
        let Some(guarded) = self.contract(&[guard], bx.clone())? else {
            return Ok(None);
        };
        if expression::read(
            &mut self.source,
            guard,
            &reads(&guarded),
            &zero(),
            &mut self.resources,
        )?
        .truth()
            == HybridTri::False
        {
            return Ok(None);
        }
        let mut post = guarded.clone();
        for (index, slot) in post.iter_mut().enumerate() {
            let mut image = None;
            for reset in &transition.resets {
                if reset.variable.get() != index {
                    continue;
                }
                let value = self.num(self.source.root(&reset.value), &guarded)?;
                let part = match reset.relation {
                    CompareOp::Eq => value,
                    CompareOp::Lt | CompareOp::Le => HybridInterval {
                        lower: None,
                        upper: value.upper,
                    },
                    CompareOp::Gt | CompareOp::Ge => HybridInterval {
                        lower: value.lower,
                        upper: None,
                    },
                    CompareOp::Ne => interval::whole(),
                };
                image = Some(match image {
                    None => part,
                    Some(previous) => {
                        let Some(meet) = interval::intersect(&previous, &part) else {
                            return Ok(None);
                        };
                        meet
                    }
                });
            }
            if let Some(image) = image {
                *slot = image;
            }
        }
        Ok(self
            .contract_invariant(transition.target.get(), post)?
            .map(|post| HybridFired { guarded, post }))
    }

    pub(crate) fn narrowed_time(
        &mut self,
        mode: usize,
        transition: usize,
        first: &HybridBox,
        starts: &(Rational, Rational),
        horizon: &Rational,
    ) -> Result<Option<Option<HybridInterval>>, Stop> {
        let scratch = self.source.scratch();
        let result = self.narrowed_time_inner(mode, transition, first, starts, horizon);
        self.source.release(scratch);
        result
    }

    #[implements("FR-1019-AC-8")]
    fn narrowed_time_inner(
        &mut self,
        mode: usize,
        transition: usize,
        first: &HybridBox,
        starts: &(Rational, Rational),
        horizon: &Rational,
    ) -> Result<Option<Option<HybridInterval>>, Stop> {
        let mode = &self.model.modes[mode];
        let guard = self.source.root(&mode.transitions[transition].guard);
        for conjunct in structure::conjuncts(&mut self.source, guard, &self.resources)? {
            let Some((variable, bound, CompareOp::Eq)) =
                structure::bound(&mut self.source, conjunct, &self.resources)?
            else {
                continue;
            };
            if !structure::features(&mut self.source, bound, &self.resources)?.closed()
                || variable >= mode.rates.len()
            {
                continue;
            }
            let rate = self.source.root(&mode.rates[variable]);
            let features = structure::features(&mut self.source, rate, &self.resources)?;
            if !features.plain() {
                continue;
            }
            let mut fixed = true;
            for index in 0..self.variables() {
                let rate_cursor = self.source.root(&mode.rates[index]);
                if features.variables.contains(&index)
                    && !structure::literal_zero(&mut self.source, rate_cursor, &self.resources)?
                {
                    fixed = false;
                    break;
                }
            }
            if !fixed {
                continue;
            }
            let value = self.num(rate, first)?;
            if interval::contains_zero(&value) {
                continue;
            }
            let bound = self.num(bound, first)?;
            let numerator = interval::arithmetic(
                fsl_semantics::check::ArithmeticOp::Sub,
                &bound,
                &first[variable],
            );
            let quotient = interval::divide(&numerator, &value);
            let shifted = interval::arithmetic(
                fsl_semantics::check::ArithmeticOp::Add,
                &quotient,
                &HybridInterval {
                    lower: Some(starts.0.clone()),
                    upper: Some(starts.1.clone()),
                },
            );
            return Ok(Some(interval::intersect(
                &shifted,
                &HybridInterval {
                    lower: Some(zero()),
                    upper: Some(horizon.clone()),
                },
            )));
        }
        Ok(None)
    }

    #[implements("FSpec-FR-193-AC-13")]
    pub(crate) fn reset_point(
        &mut self,
        mode: usize,
        transition: usize,
        pre: &[Rational],
    ) -> Result<Option<Vec<Rational>>, Stop> {
        let bx = pre.iter().cloned().map(interval::point).collect::<Vec<_>>();
        let mut post = pre.to_vec();
        for reset in &self.model.modes[mode].transitions[transition].resets {
            let cursor = self.source.root(&reset.value);
            if reset.relation != CompareOp::Eq || !self.defined(cursor, &bx)?.is_yes() {
                return Ok(None);
            }
            let value = self.num(cursor, &bx)?;
            match (value.lower, value.upper) {
                (Some(lower), Some(upper)) if lower == upper => post[reset.variable.get()] = lower,
                _ => return Ok(None),
            }
        }
        Ok(Some(post))
    }

    #[implements("FSpec-FR-193-AC-13")]
    pub(crate) fn reset_box(
        &mut self,
        mode: usize,
        transition: usize,
        pre: &HybridBox,
    ) -> Result<Option<HybridBox>, Stop> {
        let mut post = pre.clone();
        for reset in &self.model.modes[mode].transitions[transition].resets {
            let cursor = self.source.root(&reset.value);
            if reset.relation != CompareOp::Eq || !self.defined(cursor, pre)?.is_yes() {
                return Ok(None);
            }
            let value = self.num(cursor, pre)?;
            // reset_box accepts an interval; reset_point requires a point.
            post[reset.variable.get()] = value;
        }
        Ok(Some(post))
    }

    /// Candidate flow coefficients, with original cancellation/deadline
    /// provenance retained even though coefficient arithmetic is uncharged.
    pub(crate) fn polynomial_solution(
        &mut self,
        mode: usize,
        start: &[Rational],
    ) -> Result<Option<Vec<Vec<Rational>>>, Stop> {
        let rates = self.model.modes[mode]
            .rates
            .iter()
            .map(|rate| self.source.root(rate))
            .collect::<Vec<_>>();
        super::flow::solution(&mut self.source, &rates, start, &self.resources)
    }

    pub(crate) fn guard_instants(
        &mut self,
        mode: usize,
        transition: usize,
        solution: &[Vec<Rational>],
    ) -> Result<Option<Vec<Rational>>, Stop> {
        let guard = self
            .source
            .root(&self.model.modes[mode].transitions[transition].guard);
        super::flow::guard_instants(&mut self.source, guard, solution, &self.resources)
    }

    pub(crate) fn boundary_face(
        &mut self,
        mode: usize,
        variable: usize,
        upper: bool,
        bx: &HybridBox,
    ) -> Result<bool, Stop> {
        let scratch = self.source.scratch();
        let result = self.boundary_face_inner(mode, variable, upper, bx);
        self.source.release(scratch);
        result
    }

    #[implements("FSpec-FR-652-AC-7")]
    fn boundary_face_inner(
        &mut self,
        mode: usize,
        variable: usize,
        upper: bool,
        bx: &HybridBox,
    ) -> Result<bool, Stop> {
        let mode = &self.model.modes[mode];
        let invariant = self.source.root(&mode.invariant);
        for conjunct in structure::conjuncts(&mut self.source, invariant, &self.resources)? {
            let Some((index, bound, op)) =
                structure::bound(&mut self.source, conjunct, &self.resources)?
            else {
                continue;
            };
            let direction = if upper {
                matches!(op, CompareOp::Le | CompareOp::Lt | CompareOp::Eq)
            } else {
                matches!(op, CompareOp::Ge | CompareOp::Gt | CompareOp::Eq)
            };
            if index != variable || !direction {
                continue;
            }
            let features = structure::features(&mut self.source, bound, &self.resources)?;
            if !features.plain() {
                continue;
            }
            let mut moving = false;
            for index in 0..bx.len() {
                let rate = self.source.root(&mode.rates[index]);
                if features.variables.contains(&index)
                    && !structure::literal_zero(&mut self.source, rate, &self.resources)?
                {
                    moving = true;
                    break;
                }
            }
            if moving {
                continue;
            }
            let bound = self.num(bound, bx)?;
            let covered = if upper {
                matches!((&bx[variable].upper, &bound.upper), (Some(face), Some(limit)) if face >= limit)
            } else {
                matches!((&bx[variable].lower, &bound.lower), (Some(face), Some(limit)) if face <= limit)
            };
            if covered {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
