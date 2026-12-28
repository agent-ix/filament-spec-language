// SPDX-License-Identifier: AGPL-3.0-or-later
//! Suspend and resume the native collection iterator at checked body edges.

use filament_exact::{
    Bounds, CollectionValue, DecimalLoss, StorageBudget, StorageLease, Value, ValueArc,
};
use fsl_eval_kernel::collections::{
    sum_exact, Absorbed, Finished, Flow, Iteration, Shape, Spec, ValueCollectionHalt,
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
    Observed(State<'program, 'source>, DecimalLoss),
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
        result: Option<Value>,
        scope: (&Bounds, &StorageBudget),
    ) -> Result<Step<'program, 'source>, ValueCollectionHalt> {
        if self.native.awaiting != result.is_some() {
            return Err(ValueCollectionHalt::Fault("proof-iteration-result-stage"));
        }
        if let Some(result) = result {
            match self.spec.shape() {
                Shape::Query(CollectionVisit::Map) => {
                    memory::reserve(&mut self.native.results, 1, &mut self.kept, scope.1)?;
                    memory::reserve(&mut self.native.sources, 1, &mut self.kept, scope.1)?;
                }
                Shape::Query(CollectionVisit::Filter) if matches!(result, Value::Boolean(true)) => {
                    memory::reserve(&mut self.native.sources, 1, &mut self.kept, scope.1)?;
                }
                _ => {}
            }
            let mut observation = None;
            let absorbed = self.native.absorb(&self.spec, result, |total, summand| {
                let (value, loss) = sum_exact(self.spec.value_type(), total, summand, &scope)
                    .ok_or(ValueCollectionHalt::Fault("proof-iteration-sum-type"))??;
                observation = loss;
                Ok::<_, ValueCollectionHalt>(value)
            })?;
            if let Some(loss) = observation {
                return Ok(Step::Observed(self, loss));
            }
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
