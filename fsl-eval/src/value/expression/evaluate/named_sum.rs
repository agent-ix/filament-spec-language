// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked identity and read-only observation of one named integer sum.

use filament_checked::key::DeclarationKey;
use filament_checked::model::{observation::Observation, state_clause::CheckedStateClause};
use filament_checked::node::{NodeKind, Visit};
use filament_checked::CheckedNode;
use filament_exact::{Integer, Value, ValueLimits, ValueType};
#[cfg(feature = "test-support")]
use filament_exact::{Cancel, ObjectReference, StorageBudget, StorageClass, StorageLease};
use filament_semantic_value::declaration::FieldRef;
#[cfg(feature = "test-support")]
use filament_semantic_value::declaration::TypeEnvironment;
#[cfg(feature = "test-support")]
use fsl_semantics::model::object_environment::ObjectEnvironment;

use crate::execution::{PrepareFailure, PrepareSteps};
use crate::value::IntegerColumn;

#[cfg(feature = "test-support")]
use super::{attribute_slot, first_reference};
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

/// An immutable, optional lookup projection of one complete current view.
///
/// The projection borrows the exact checked occurrence and observation, so
/// a new view (including one with different field overrides) cannot use it.
/// It confers no field admission or authority to evaluate the sum.
#[cfg(feature = "test-support")]
pub struct PreparedNamedPopulation<'a> {
    site: NamedSumSite<'a>,
    objects: &'a ObjectEnvironment,
    types: &'a TypeEnvironment,
    rows: Vec<PreparedRow<'a>>,
    _lease: StorageLease,
}

#[cfg(feature = "test-support")]
struct PreparedRow<'a> {
    reference: &'a ObjectReference,
    slot: attribute_slot::ResolvedSlot<'a, 'a>,
}

#[cfg(feature = "test-support")]
impl<'a> PreparedNamedPopulation<'a> {
    /// Bytes reserved for the retained private slot table.
    pub fn retained_slot_bytes(&self) -> u64 {
        self._lease.bytes()
    }

    pub(in super::super) fn prepare(
        site: NamedSumSite<'a>,
        objects: &'a ObjectEnvironment,
        types: &'a TypeEnvironment,
        workspace_bytes: u64,
        cancel: &Cancel,
    ) -> Option<Self> {
        if cancel.cause().is_some() {
            return None;
        }
        let population = site.shape.population.node.as_str();
        if objects.references_are_unresolved()
            || objects.population_completeness().get(population) != Some(&true)
        {
            return None;
        }
        let members = objects.population_members_by_declaration(population)?;
        if members.is_empty() || u64::try_from(members.len()).ok()? > site.maximum {
            return None;
        }
        let bytes = u64::try_from(
            members
                .len()
                .checked_mul(core::mem::size_of::<PreparedRow<'_>>())?,
        )
        .ok()?;
        if bytes > workspace_bytes || cancel.cause().is_some() {
            return None;
        }
        let storage = StorageBudget::new(StorageClass::Workspace, workspace_bytes);
        let lease = storage.reserve(bytes).ok()?;
        if cancel.cause().is_some() {
            return None;
        }
        let mut rows: Vec<PreparedRow<'_>> = Vec::new();
        rows.try_reserve_exact(members.len()).ok()?;
        for reference in members {
            if cancel.cause().is_some() || rows.last().is_some_and(|row| row.reference >= reference)
            {
                return None;
            }
            // The Exact structural ordering/equality share the admitted
            // reference ordering and do not need a temporary traversal Vec.
            let slot = attribute_slot::resolve_slot(
                types,
                objects,
                reference,
                site.shape.field,
                |environment, requested| {
                    first_reference(environment, requested)
                        .filter(|candidate| *candidate == requested)
                },
            )
            .ok()?;
            if !slot.is_present_integer() {
                return None;
            }
            rows.push(PreparedRow { reference, slot });
        }
        cancel.cause().is_none().then_some(Self {
            site,
            objects,
            types,
            rows,
            _lease: lease,
        })
    }
}

#[derive(Clone, Copy)]
pub(in super::super) enum NamedSumObservation<'a> {
    Diagnostic {
        site: NamedSumSite<'a>,
        observer: &'a dyn NamedSumObserver,
    },
    #[cfg(feature = "test-support")]
    Prepared {
        view: &'a PreparedNamedPopulation<'a>,
        hits: &'a std::cell::Cell<usize>,
    },
}

impl<'a> NamedSumObservation<'a> {
    pub(in super::super) fn site(self) -> NamedSumSite<'a> {
        match self {
            Self::Diagnostic { site, .. } => site,
            #[cfg(feature = "test-support")]
            Self::Prepared { view, .. } => view.site,
        }
    }
}

impl<'a, N: NodeSource<'a>> Machine<'a, '_, '_, N> {
    #[cfg(feature = "test-support")]
    pub(super) fn prepared_named_slot(
        &mut self,
        node: N,
        objects: &'a ObjectEnvironment,
        reference: &ObjectReference,
    ) -> Option<attribute_slot::ResolvedSlot<'a, 'a>> {
        let cursor = self.prepared_named_cursor.as_mut()?;
        let NamedSumObservation::Prepared { view, hits } = self.named_sum_observation? else {
            return None;
        };
        let checked = node.checked_node()?;
        let read = view.site.shape.read;
        if !std::ptr::eq(read.body(), checked.body())
            || read.id() != checked.id()
            || !std::ptr::eq(view.objects, objects)
        {
            return None;
        }
        // The native collection can filter a complete population by type.
        // Ordinals match directly for an unfiltered view; scan only the
        // remaining canonical range for a filtered member.
        let remaining = view.rows.get(*cursor..)?;
        let first = remaining.first()?;
        let (index, slot) = if first.reference == reference {
            (0, first.slot)
        } else {
            let index = remaining.partition_point(|row| row.reference < reference);
            let row = remaining
                .get(index)
                .filter(|row| row.reference == reference)?;
            (index, row.slot)
        };
        *cursor += index + 1;
        hits.set(hits.get() + 1);
        Some(slot)
    }

    pub(super) fn observe_named_sum(&mut self, node: N, rows: &[Value]) -> bool {
        let Some(observation) = self.named_sum_observation else {
            return false;
        };
        let Some(checked) = node.checked_node() else {
            return false;
        };
        let site = observation.site();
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
            match observation {
                NamedSumObservation::Diagnostic { observer, .. } => observer.ineligible(),
                #[cfg(feature = "test-support")]
                NamedSumObservation::Prepared { .. } => {}
            }
            return false;
        };
        match observation {
            NamedSumObservation::Diagnostic { observer, .. } => observer.projected(
                IntegerColumn::named_field(rows, self.objects, self.world.types(), field),
                node.value_type(),
                self.ctx.bounds().limits(),
            ),
            #[cfg(feature = "test-support")]
            NamedSumObservation::Prepared { view, .. } => {
                if !std::ptr::eq(view.objects, self.objects)
                    || !std::ptr::eq(view.types, self.world.types())
                {
                    return false;
                }
                self.prepared_named_cursor = Some(0);
            }
        }
        // The one hit is carried by this iteration, even if an outer iteration
        // or call reaches the same checked node again before the clause exits.
        true
    }
}
