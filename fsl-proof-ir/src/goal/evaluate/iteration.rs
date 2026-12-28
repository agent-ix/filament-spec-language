// SPDX-License-Identifier: AGPL-3.0-or-later
//! Suspend and resume the native collection iterator at checked body edges.

use filament_exact::{
    Bounds, CardinalityBound, CollectionType, CollectionValue, StorageBudget, StorageLease, Value,
    ValueArc, ValueType,
};
use filament_semantic_value::loss::ValueLoss;
use filament_semantic_value::quantity::UnitScope;
use fsl_eval_kernel::collections::{
    flatten, sum_step, Absorbed, Finished, Flow, Iteration, Shape, Spec, ValueCollectionHalt,
};

use crate::law::{CatalogLaw, CollectionVisit};
use crate::term::{storage as memory, Instruction, LawId};

pub(super) struct State<'program, 'source> {
    pub(super) instruction: &'program Instruction<'source>,
    pub(super) law: LawId,
    spec: Spec<'source>,
    ieee_sum_profile: bool,
    units: Option<UnitScope<'source>>,
    native: Iteration,
    flat_map: Option<(&'source CollectionType, &'source ValueType)>,
    kept: StorageLease,
}

pub(super) enum Step<'program, 'source> {
    Visit(State<'program, 'source>, Option<Value>, Value),
    Observed(State<'program, 'source>, ValueLoss),
    Unavailable(usize),
    Complete(Value),
}

impl<'program, 'source> State<'program, 'source> {
    pub(super) fn start(
        instruction: &'program Instruction<'source>,
        (law, catalog): (LawId, &CatalogLaw<'source>),
        spec: Spec<'source>,
        source: ValueArc<CollectionValue>,
        flat_map: Option<(&'source CollectionType, &'source ValueType)>,
        seed: Option<Value>,
        scope: (&Bounds, &StorageBudget),
    ) -> Result<Self, ValueCollectionHalt> {
        let reduce = spec.shape() == Shape::Fold && seed.is_none();
        Ok(Self {
            instruction,
            law,
            spec,
            ieee_sum_profile: catalog.has_ieee_sum_profile(),
            units: catalog.sum_units(),
            native: Iteration::start(&spec, source, seed, reduce, &scope)?,
            flat_map,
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
                let (value, loss) = sum_step(
                    self.spec.value_type(),
                    total,
                    summand,
                    self.ieee_sum_profile,
                    self.units.as_mut(),
                    &scope,
                )?;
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
        match self.native.next(&self.spec, &scope)? {
            Flow::Unavailable { position } => Ok(Step::Unavailable(position)),
            Flow::Visit { element, .. } => {
                let accumulator = if self.spec.shape() == Shape::Fold {
                    Some(
                        self.native
                            .accumulator()
                            .ok_or(ValueCollectionHalt::Fault("fold-accumulator-missing"))?
                            .checked_copy(scope.0, scope.1)?,
                    )
                } else {
                    None
                };
                Ok(Step::Visit(self, accumulator, element))
            }
            Flow::Exhausted => {
                let value = if let Some((outer, body)) = self.flat_map {
                    // Form the map first. Its collection kind determines the checked
                    // order and duplicate handling before any inner elements are copied.
                    let mapped_bound = outer.bound().map(|bound| {
                        if outer.kind().is_unique() && bound.minimum() > 1 {
                            CardinalityBound::new(1, bound.maximum()).expect("nonempty map bounds")
                        } else {
                            bound
                        }
                    });
                    let mapped_type = ValueType::collection(
                        CollectionType::new(
                            outer.kind(),
                            body.checked_copy(scope.0, scope.1)?,
                            mapped_bound,
                        ),
                        scope.0,
                        scope.1,
                    )?;
                    let mapped = Spec::new(self.spec.shape(), &mapped_type);
                    // Finishing moves the results into Exact, which charges their
                    // capacity. No positions are kept beyond this map.
                    self.native.sources = Vec::new();
                    drop(self.kept);
                    let Finished {
                        value: Value::Collection(mapped),
                        ..
                    } = self.native.finish(&mapped, false, &scope)?
                    else {
                        return Err(ValueCollectionHalt::Fault("proof-flat-map-result-type"));
                    };
                    flatten(self.spec.value_type(), &mapped, &scope)?
                } else {
                    self.native.finish(&self.spec, false, &scope)?.value
                };
                Ok(Step::Complete(value))
            }
        }
    }
}
