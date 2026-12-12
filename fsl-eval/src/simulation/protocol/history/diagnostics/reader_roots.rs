// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lend actual already-paid Reader products and proved shared input backings.

use ix_trace_rs::implements;

use filament_exact::{NodeKey, UnitId, Value, ValueType};
use filament_semantic_value::declaration::{
    AdmittedEqualityDecision, EqualityUnitDescriptor, EqualityUnitEdgeDescriptor, EqualityUnitForm,
};
use fsl_foundation::budget::DiagnosticBudget;
use fsl_package_read::reader_protocol_projection::{ReaderProtocolProjection, ReaderStorageSink};

use super::super::admission::ProjectionStop;
use super::super::producer::Producers;
use super::{field_setup_slot, visit_program_rows, PreparedDataRoots};

impl<'data, 'owner> PreparedDataRoots<'data, 'owner> {
    /// These products came directly from the SAME controlled paid preparer.
    /// Their actual scalar/descriptor ownership was already admitted there;
    /// baseline refs mark it without normal retention or blanket adoption.
    #[implements("FR-226-AC-13")]
    pub(super) fn prepared_reader(
        &mut self,
        projection: &'data ReaderProtocolProjection,
        producers: &mut Producers<'_>,
    ) -> Result<(), super::super::native::Stop> {
        projection.visit_storage_inputs(&mut ReaderRoots {
            data: self,
            producers,
        })?;
        Ok(())
    }

    /// Keep every actual newly prepared selector/binder product, as well as
    /// its arena. Construction already admitted these copies; this records
    /// borrowed baseline slots and performs no second input/adoption walk.
    #[implements("FR-226-AC-13")]
    pub(super) fn prepared_slot(
        &mut self,
        slot: &'data super::super::package::PreparedSlot,
        producers: &mut Producers<'_>,
    ) -> Result<(), super::super::native::Stop> {
        let owner = self.owner;
        keep(owner, &mut self.nodes, &slot.descriptor.node)?;
        keep(owner, &mut self.nodes, slot.slot.root())?;
        visit_program_rows::<_, _, ProjectionStop>(
            owner,
            || slot.slot.sources().iter(),
            &mut |source: &fsl_package_read::BareSource| {
                keep(owner, &mut self.nodes, source.binder())?;
                keep(owner, &mut self.types, source.value_type())
            },
        )?;
        self.prepared_reader(&slot.projection, producers)
    }

    /// Clause identity and parameter binder handles are real separate native
    /// copies held beside its arena. Preserve the same original backings.
    #[implements("FR-226-AC-13")]
    pub(super) fn prepared_clause(
        &mut self,
        clause: &'data crate::value::ProjectedClause,
        producers: &mut Producers<'_>,
    ) -> Result<(), super::super::native::Stop> {
        let owner = self.owner;
        keep(owner, &mut self.nodes, &clause.declaration.identity)?;
        visit_program_rows(owner, || clause.clause.binders().iter(), &mut |binder| {
            keep(owner, &mut self.nodes, binder)
        })?;
        self.prepared_reader(clause.clause.projection(), producers)
    }

    /// The actual original decisions are held by the authenticated Bare owner
    /// until after H. Native Clone preserves these NodeKey/std-descriptor/index
    /// backings; copied owned operand and UnitTable buffers are NOT inferred
    /// to share or recharged here. See original materializer/Clone proof.
    #[implements("FR-226-AC-13")]
    pub(super) fn prepared_equalities(
        &mut self,
        decisions: &[&'data AdmittedEqualityDecision],
    ) -> Result<(), super::super::native::Stop> {
        let owner = self.owner;
        visit_program_rows::<_, _, super::super::native::Stop>(
            owner,
            || decisions.iter().copied(),
            &mut |decision: &AdmittedEqualityDecision| {
                for operand in [decision.left(), decision.right()] {
                    super::super::driver::work(owner, 1)?;
                    keep(owner, &mut self.types, operand.source())?;
                    if let Some(target) = operand.target() {
                        keep(owner, &mut self.types, target)?;
                    }
                }
                visit_program_rows::<_, _, ProjectionStop>(
                    owner,
                    || decision.units().iter(),
                    &mut |unit: &EqualityUnitDescriptor| {
                        match &unit.id {
                            UnitId::Declared(node) => keep(owner, &mut self.nodes, node)?,
                            UnitId::Compound(terms) => {
                                visit_program_rows(
                                    owner,
                                    || terms.iter(),
                                    &mut |row: &(NodeKey, filament_exact::Integer)| {
                                        keep(owner, &mut self.nodes, &row.0)
                                    },
                                )?;
                            }
                        }
                        match &unit.form {
                            EqualityUnitForm::Declared {
                                dimension_node,
                                dimension_terms,
                                path,
                            } => {
                                keep(owner, &mut self.nodes, dimension_node)?;
                                visit_program_rows(
                                    owner,
                                    || dimension_terms.iter(),
                                    &mut |row: &(NodeKey, filament_exact::Integer)| {
                                        keep(owner, &mut self.nodes, &row.0)
                                    },
                                )?;
                                visit_program_rows(
                                    owner,
                                    || path.iter(),
                                    &mut |edge: &EqualityUnitEdgeDescriptor| {
                                        keep(owner, &mut self.nodes, &edge.target)
                                    },
                                )?;
                            }
                            EqualityUnitForm::Compound { dimension_terms } => {
                                visit_program_rows(
                                    owner,
                                    || dimension_terms.iter(),
                                    &mut |row: &(NodeKey, filament_exact::Integer)| {
                                        keep(owner, &mut self.nodes, &row.0)
                                    },
                                )?;
                            }
                        }
                        Ok(())
                    },
                )?;
                // Actual resolved native owner, never equal raw descriptor rows.
                // The canonical input hook registered it before CheckedEquality's
                // actual outgoing clone. This borrowed ref only keeps it live.
                keep(
                    owner,
                    &mut self.enum_members,
                    decision.resolved_enum_members(),
                )?;
                Ok(())
            },
        )
    }
}

struct ReaderRoots<'held, 'data, 'owner, 'producer> {
    data: &'held mut PreparedDataRoots<'data, 'owner>,
    producers: &'held mut Producers<'producer>,
}

impl<'data> ReaderStorageSink<'data> for ReaderRoots<'_, 'data, '_, '_> {
    type Error = ProjectionStop;
    #[implements("FR-226-AC-13")]
    fn work(&mut self, units: u64) -> Result<(), Self::Error> {
        self.data
            .owner
            .charge(
                filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                    .work(filament_exact::Integer::from(units)),
            )
            .map_err(ProjectionStop::Owned)
    }
    #[implements("FR-226-AC-13")]
    fn value(&mut self, value: &'data Value) -> Result<(), Self::Error> {
        keep(self.data.owner, &mut self.data.values, value)
    }
    #[implements("FR-226-AC-13")]
    fn value_type(&mut self, value: &'data ValueType) -> Result<(), Self::Error> {
        keep(self.data.owner, &mut self.data.types, value)
    }
    #[implements("FR-226-AC-13")]
    fn node(&mut self, node: &'data NodeKey) -> Result<(), Self::Error> {
        keep(self.data.owner, &mut self.data.nodes, node)
    }
    #[implements("FR-226-AC-13")]
    fn record_field(
        &mut self,
        field: &'data filament_checked::node::RecordField,
    ) -> Result<(), Self::Error> {
        // The original paid Reader constructed this RecordField from its
        // actual controlled key; its shared payload is already known. The
        // native public getter clones ONE NodeKey handle, so admit its actual
        // work/reference before the getter, then its keeper slot after it.
        self.work(1)?;
        self.data.owner.retain(8).map_err(ProjectionStop::Owned)?;
        let node = field.declaration();
        // SAME normal walker, no outgoing-copy fee or fresh-root adoption.
        // The original constructor already registered this actual backing.
        self.producers.retain_prepared_node(&node)?;
        field_setup_slot(self.data.owner, &mut self.data.copied_nodes)?;
        self.data.copied_nodes.push(node);
        Ok(())
    }
}

#[implements("FR-226-AC-13")]
fn keep<'data, T>(
    owner: &DiagnosticBudget,
    kept: &mut Vec<&'data T>,
    original: &'data T,
) -> Result<(), ProjectionStop> {
    super::super::driver::work(owner, 1)?;
    let mut previous = kept.iter();
    loop {
        super::super::driver::work(owner, 1)?;
        let Some(previous) = previous.next() else {
            break;
        };
        // Same exact borrowed input location only. Shared payload identity
        // and fees stay exclusively in the original native retention ledger.
        if std::ptr::eq(*previous, original) {
            return Ok(());
        }
    }
    field_setup_slot(owner, kept)?;
    kept.push(original);
    Ok(())
}
