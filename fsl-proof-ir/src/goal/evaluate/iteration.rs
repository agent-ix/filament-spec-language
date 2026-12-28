// SPDX-License-Identifier: AGPL-3.0-or-later
//! Suspend and resume the native collection iterator at checked body edges.

use filament_exact::{Bounds, CollectionValue, StorageBudget, StorageLease, Value, ValueArc};
use fsl_eval_kernel::collections::{
    Absorbed, Finished, Flow, Iteration, Shape, Spec, ValueCollectionHalt,
};

use crate::law::CollectionVisit;
use crate::term::{storage as memory, Instruction, LawId};

pub(super) struct State<'program, 'source> {
    pub(super) instruction: &'program Instruction<'source>,
    pub(super) law: LawId,
    spec: Spec<'source>,
    native: Iteration,
    kept: StorageLease,
}

pub(super) enum Step<'program, 'source> {
    Visit(State<'program, 'source>, Value),
    Complete(Value),
}

impl<'program, 'source> State<'program, 'source> {
    pub(super) fn start(
        instruction: &'program Instruction<'source>,
        law: LawId,
        spec: Spec<'source>,
        source: ValueArc<CollectionValue>,
        scope: (&Bounds, &StorageBudget),
    ) -> Result<Self, ValueCollectionHalt> {
        Ok(Self {
            instruction,
            law,
            spec,
            native: Iteration::start(&spec, source, None, false, &scope)?,
            kept: scope.1.reserve(0)?,
        })
    }

    pub(super) fn advance(
        mut self,
        predicate: Option<bool>,
        scope: (&Bounds, &StorageBudget),
    ) -> Result<Step<'program, 'source>, ValueCollectionHalt> {
        if self.native.awaiting != predicate.is_some() {
            return Err(ValueCollectionHalt::Fault("proof-iteration-result-stage"));
        }
        if let Some(holds) = predicate {
            if holds && self.spec.shape() == Shape::Query(CollectionVisit::Filter) {
                memory::reserve(&mut self.native.sources, 1, &mut self.kept, scope.1)?;
            }
            let absorbed = self
                .native
                .absorb(&self.spec, Value::Boolean(holds), |_, _| {
                    Err(ValueCollectionHalt::Fault("proof-iteration-sum-unexpected"))
                })?;
            if let Absorbed::Exit { found } = absorbed {
                return Ok(Step::Complete(Value::Boolean(found)));
            }
        }
        match self.native.next(&scope)? {
            Flow::Visit { element, .. } => Ok(Step::Visit(self, element)),
            Flow::Exhausted => {
                let Finished { value, .. } = self.native.finish(&self.spec, false, &scope)?;
                Ok(Step::Complete(value))
            }
        }
    }
}
