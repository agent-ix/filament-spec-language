// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked identity and read-only observation of one named integer sum.

use filament_checked::key::DeclarationKey;
use filament_checked::model::{observation::Observation, state_clause::CheckedStateClause};
use filament_checked::node::{NodeKind, Visit};
use filament_checked::CheckedNode;
use filament_exact::{Integer, Value, ValueLimits, ValueType};
use filament_semantic_value::declaration::FieldRef;

use crate::execution::{PrepareFailure, PrepareSteps};
use crate::value::IntegerColumn;

use super::{Machine, NodeSource};

#[derive(Clone, Copy)]
pub(super) struct Shape<'a, N> {
    pub(super) source: N,
    pub(super) read: N,
    pub(super) population: &'a DeclarationKey,
    pub(super) field: &'a FieldRef,
}

pub(super) fn shape<'a, N: NodeSource<'a>>(node: N) -> Option<Shape<'a, N>> {
    let NodeKind::Query {
        visit: Visit::Sum,
        slot,
        source,
        body,
        ..
    } = node.kind()
    else {
        return None;
    };
    let source = node.at(*source);
    let named = match source.kind() {
        NodeKind::AllInstances { population } => source.at(*population),
        _ => source,
    };
    let NodeKind::NamedPopulation { population, .. } = named.kind() else {
        return None;
    };
    let read = node.at(*body);
    let NodeKind::Attribute {
        reference,
        field,
        optional: false,
        ..
    } = read.kind()
    else {
        return None;
    };
    (matches!(read.at(*reference).kind(), NodeKind::Local(binder) if binder == slot)
        && matches!(read.value_type(), ValueType::Integer | ValueType::Int(_)))
    .then_some(Shape {
        source,
        read,
        population,
        field,
    })
}

/// A checked, bounded current-state sum with a required binder attribute.
#[derive(Clone, Copy)]
pub struct NamedSumSite<'a> {
    clause: &'a CheckedStateClause,
    sum: CheckedNode<'a>,
    shape: Shape<'a, CheckedNode<'a>>,
    maximum: u64,
}

impl<'a> NamedSumSite<'a> {
    /// Admit the checked sum selected by the shared Plan walker.
    ///
    /// # Errors
    /// The independent preparation stop, if the bound scan is denied.
    pub fn admit(
        clause: &'a CheckedStateClause,
        sum: CheckedNode<'a>,
        meter: &mut PrepareSteps<'_>,
    ) -> Result<Option<Self>, PrepareFailure> {
        meter.visit_node()?;
        if clause.observation() != Observation::Current
            || clause.operation().is_some()
            || !std::ptr::eq(clause.body(), sum.body())
            || !matches!(sum.value_type(), ValueType::Integer | ValueType::Int(_))
        {
            return Ok(None);
        }
        let Some(shape) = shape(sum) else {
            return Ok(None);
        };
        if matches!(
            clause.read_observations().get(shape.read.location()),
            Some(Observation::Pre | Observation::Post)
        ) {
            return Ok(None);
        }
        let mut maximum = None;
        for bound in clause.population_bounds() {
            meter.visit_node()?;
            if &bound.population == shape.population {
                maximum = Some(maximum.map_or(bound.maximum, |old: u64| old.min(bound.maximum)));
            }
        }
        Ok(maximum.map(|maximum| Self {
            clause,
            sum,
            shape,
            maximum,
        }))
    }

    /// The checked sum, including its exact result domain and source location.
    pub fn sum(self) -> CheckedNode<'a> {
        self.sum
    }

    /// The checked collection operand of the sum.
    pub fn source(self) -> CheckedNode<'a> {
        self.shape.source
    }

    /// The checked attribute supplying each summand.
    pub fn read(self) -> CheckedNode<'a> {
        self.shape.read
    }

    pub(in super::super) fn matches_clause(self, clause: &CheckedStateClause) -> bool {
        std::ptr::eq(self.clause, clause)
    }
}

/// Synchronous diagnostic callbacks for at most one targeted sum occurrence.
/// The borrowed column and integer belong to the native invocation. The
/// observer must use its own limits, cancellation and reporting storage.
pub trait NamedSumObserver {
    /// The exact body and node ran, but its current view was ineligible.
    fn ineligible(&self);

    /// Inspect the projected column before the independent native fold runs.
    fn projected(&self, column: IntegerColumn<'_>, domain: &ValueType, native_limits: &ValueLimits);

    /// Observe the same occurrence's native integer after it was retained.
    /// The enclosing clause can still stop after this callback.
    fn settled(&self, value: &Integer);
}

#[derive(Clone, Copy)]
pub(in super::super) struct NamedSumObservation<'a> {
    pub(in super::super) site: NamedSumSite<'a>,
    pub(in super::super) observer: &'a dyn NamedSumObserver,
}

impl<'a, N: NodeSource<'a>> Machine<'a, '_, '_, N> {
    pub(super) fn observe_named_sum(&mut self, node: N, rows: &[Value]) -> bool {
        let Some(observation) = self.named_sum_observation else {
            return false;
        };
        let Some(checked) = node.checked_node() else {
            return false;
        };
        let site = observation.site;
        if self.observed_named_sum
            || !std::ptr::eq(site.sum.body(), checked.body())
            || site.sum.id() != checked.id()
        {
            return false;
        }
        self.observed_named_sum = true;
        let field = self.current_named_field(node).filter(|_| {
            u64::try_from(rows.len()).is_ok_and(|len| len <= site.maximum)
                && self
                    .checked_population_bounds
                    .as_ref()
                    .is_some_and(|bounds| {
                        bounds.covers((site.shape.population, site.maximum), None)
                    })
        });
        let Some(field) = field else {
            observation.observer.ineligible();
            return false;
        };
        observation.observer.projected(
            IntegerColumn::named_field(rows, self.objects, self.world.types(), field),
            node.value_type(),
            self.ctx.bounds().limits(),
        );
        // The one hit is carried by this iteration, even if an outer iteration
        // or call reaches the same checked node again before the clause exits.
        true
    }
}
