// SPDX-License-Identifier: AGPL-3.0-or-later
//! The paid expression reader shared by a refinement's fields and history updates.

use super::{RefinementRowRefusal, RefinementView, RefinementViewCode, RefinementViewRefusal};
use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::reader_protocol_projection::{
    BareWalker, LookupPreparation, ReaderProtocolProjection, ReaderProvision,
};
use crate::wire_id::WireGraph;
use crate::{BarePackage, BareProtocolPreparationError, BareWorld};
use filament_contract_model::{
    CheckedNodeId, CheckedRefinementStepRowRegion, CheckedSourceRegion, CheckedTerm,
    NativeJoinLocus, NativeJoinLocusSource, RefinementHistory, RefinementStepTarget,
    SelectedExactIdentities,
};
use filament_exact::{EffectiveId, Value, ValueType};
use filament_semantic_value::location::ExpressionOwner;
use ix_trace_rs::implements;

const LOCUS: NativeJoinLocus = NativeJoinLocus {
    source: NativeJoinLocusSource::Package,
    form: "refinement-history",
};

const STEP_SOURCE: NativeJoinLocus = NativeJoinLocus {
    source: NativeJoinLocusSource::Package,
    form: "refinement-history-step-source",
};

/// The original step sidecar region and its prepared operation receiver, if present.
pub type PreparedRefinementStep<'a> = (&'a CheckedSourceRegion, Option<ReaderProtocolProjection>);

/// A short loan of the package's original world and native input preparation.
pub struct RefinementProjector<'a> {
    graph: &'a WireGraph,
    refinement: &'a CheckedNodeId,
    package: &'a BarePackage<'a>,
    identities: &'a SelectedExactIdentities,
    world: &'a BareWorld,
    walker: &'a BareWalker<'a>,
    caller: &'a dyn ReaderProvision,
}

impl BarePackage<'_> {
    /// Read selected refinement rows with one admitted walker and the original
    /// model input preparation. Project the step receivers after reading the
    /// callback's rows. Every returned row is independent of the loan.
    ///
    /// # Errors
    /// Returns the original source of a preparation denial or projection failure.
    #[implements("FR-142-AC-4", "FR-149-AC-11")]
    pub fn read_refinement_rows<'p, T, E>(
        &self,
        view: RefinementView<'p>,
        graph: &WireGraph,
        world: &BareWorld,
        preparation: &mut InputPreparation<'_>,
        read: impl FnOnce(&RefinementProjector<'_>) -> Result<T, E>,
    ) -> Result<(T, Vec<PreparedRefinementStep<'p>>), E>
    where
        E: From<RefinementRowRefusal>,
    {
        if !std::ptr::eq(view.package(), self.package()) || !world.belongs_to(self) {
            return Err(unsupported("refinement row owner").into());
        }
        let (_, identities) = self.witness().map_err(RefinementRowRefusal::Projection)?;
        let context = std::cell::RefCell::new(preparation);
        let lookup = LookupPreparation::new(&context);
        let walker = BareWalker::new_with_retained_graph(
            self.package(),
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            graph,
            &lookup,
        )
        .map_err(RefinementRowRefusal::from)?
        .with_populations_prepared(self)
        .map_err(RefinementRowRefusal::from)?;
        let result = crate::reader_protocol_projection::preparation::caller::with_input(
            &context,
            LOCUS,
            |caller| {
                let reader = RefinementProjector {
                    graph,
                    refinement: view.node(),
                    package: self,
                    identities,
                    world,
                    walker: &walker,
                    caller,
                };
                Ok(read(&reader).and_then(|rows| {
                    reader
                        .steps(view, &context)
                        .map(|steps| (rows, steps))
                        .map_err(E::from)
                }))
            },
        );
        if let Some(stop) = context.borrow().first_stop() {
            return Err(RefinementRowRefusal::from(InputPreparationFailure::from(stop)).into());
        }
        if let Some(failure) = lookup.take_failure() {
            return Err(RefinementRowRefusal::from(failure).into());
        }
        result.map_err(RefinementRowRefusal::from)?
    }
}

impl<'a> RefinementProjector<'a> {
    /// Compare original declaration text through the owning allowance.
    pub fn compare_text(
        &self,
        left: &str,
        right: &str,
    ) -> Result<std::cmp::Ordering, RefinementRowRefusal> {
        self.walker
            .refinement_compare_text(left, right, self.caller)
    }

    /// Charge the enclosing row join at the original preparation owner.
    pub fn work(&self, units: usize) -> Result<(), RefinementRowRefusal> {
        self.caller
            .work(units)
            .map_err(|_| self.caller.stopped().into())
    }

    /// Admit a retained row before pushing it to its outgoing table.
    pub fn push<T>(&self, rows: &mut Vec<T>, value: T) -> Result<(), RefinementRowRefusal> {
        push(self.caller, rows, value)
    }

    /// Build an expression owner from original declaration identities, under the caller's allowance.
    pub fn owner(
        &self,
        name: std::fmt::Arguments<'_>,
    ) -> Result<ExpressionOwner, RefinementRowRefusal> {
        let admission = crate::bare_slot::SlotAdmission::Provision(self.caller);
        admission
            .format(name)
            .map(|name| ExpressionOwner::TypeDeclaration { name })
            .map_err(|original| admission.error(original).into())
    }

    /// Read the selected declaration identity of a concrete object node.
    pub fn object(
        &self,
        node: &CheckedNodeId,
    ) -> Result<(filament_checked::key::DeclarationKey, EffectiveId), RefinementRowRefusal> {
        use filament_contract_model::SelectedExactIdentity;
        for row in self.identities.declaration_rows() {
            self.work(1)?;
            let same = self
                .caller
                .compare_ids(&row.structural_node, node)
                .map_err(|_| self.caller.stopped())?;
            if same.is_eq() {
                let SelectedExactIdentity::Object(identity) = &row.exact_identity else {
                    break;
                };
                let package = self
                    .caller
                    .text(row.selected_document.as_ref())
                    .map_err(|_| self.caller.stopped())?;
                let node = self
                    .caller
                    .text(row.original_identity.as_ref())
                    .map_err(|_| self.caller.stopped())?;
                let key = filament_checked::key::DeclarationKey { package, node };
                let effective = self
                    .caller
                    .copy_effective(identity)
                    .map_err(|_| self.caller.stopped())?;
                return Ok((key, effective));
            }
        }
        Err(unsupported("history object identity"))
    }

    /// Read the declaring object node and name of a selected operation anchor.
    pub fn operation(
        &self,
        node: &CheckedNodeId,
    ) -> Result<(&'a CheckedNodeId, &'a str), RefinementRowRefusal> {
        self.work(1)?;
        let (owner, name) = self
            .package
            .operation_anchor_ref(node, self.caller.bounds(), self.caller.storage_budget())
            .map_err(|stop| {
                BareProtocolPreparationError::from(
                    fsl_package_base::wire_id::WireGraphPreparationError::from(stop),
                )
            })?
            .ok_or_else(|| unsupported("history operation anchor"))?;
        self.work(name.len())?;
        Ok((owner, name))
    }

    /// Copy an original declaration key into the result under the caller's allowance.
    pub fn copy_declaration(
        &self,
        key: &filament_checked::key::DeclarationKey,
    ) -> Result<filament_checked::key::DeclarationKey, RefinementRowRefusal> {
        let stopped = |_| RefinementRowRefusal::from(self.caller.stopped());
        Ok(filament_checked::key::DeclarationKey {
            package: self.caller.text(&key.package).map_err(stopped)?,
            node: self.caller.text(&key.node).map_err(stopped)?,
        })
    }

    /// Copy an admitted type handle for the checked operation table lookup.
    pub fn copy_effective(
        &self,
        identity: &EffectiveId,
    ) -> Result<EffectiveId, RefinementRowRefusal> {
        self.caller
            .copy_effective(identity)
            .map_err(|_| self.caller.stopped().into())
    }

    /// Read the literal value and full declared value type of a history row.
    #[implements("FR-142-AC-4", "FR-149-AC-11")]
    pub fn initial(
        &self,
        row: &RefinementHistory,
    ) -> Result<(ValueType, Value), RefinementRowRefusal> {
        self.walker.refinement_history_initial(row, self.caller)
    }

    /// Project a stored expression and the original input positions it reads.
    /// The concrete receiver occupies input zero. A field has no data arguments.
    #[implements("FR-142-AC-4", "FR-149-AC-11")]
    pub fn project(
        &self,
        term: &CheckedTerm,
        receiver: &EffectiveId,
        parameters: &[(String, ValueType)],
        owner: ExpressionOwner,
    ) -> Result<(ReaderProtocolProjection, Vec<usize>), RefinementRowRefusal> {
        self.project_with_scope(term, Some(receiver), parameters, owner)
    }

    fn project_with_scope(
        &self,
        term: &CheckedTerm,
        receiver: Option<&EffectiveId>,
        parameters: &[(String, ValueType)],
        owner: ExpressionOwner,
    ) -> Result<(ReaderProtocolProjection, Vec<usize>), RefinementRowRefusal> {
        let caller = self.caller;
        let stopped = |_| RefinementRowRefusal::from(caller.stopped());
        let CheckedTerm::Reference { target } = term else {
            if matches!(term, CheckedTerm::Literal { .. }) {
                let root = caller.key(self.graph, self.refinement).map_err(stopped)?;
                let projection = self
                    .walker
                    .project_refinement_inline(&root, term, owner, caller)?;
                return Ok((projection, Vec::new()));
            }
            return Err(unsupported("refinement expression"));
        };
        let root = caller.key(self.graph, target).map_err(stopped)?;
        let count = parameters
            .len()
            .checked_add(1)
            .ok_or_else(|| stopped(caller.overflow()))?;
        let mut selected = Vec::new();
        for _ in 0..count {
            self.push(&mut selected, None)?;
        }
        for node in caller
            .binders(self.package.package(), term, None)
            .map_err(stopped)?
        {
            self.work(1)?;
            let (name, level) = self.walker.refinement_binder(&node.body, caller)?;
            let binder = selected
                .get_mut(level)
                .ok_or_else(|| unsupported("refinement expression binder scope"))?;
            let value_type = self.walker.refinement_type(&node.node_id, caller)?;
            let matches = if level == 0 {
                self.compare_text(name, "self")?.is_eq()
                    && matches!(&value_type, ValueType::Reference(actual)
                        if receiver.is_none_or(|expected| actual == expected))
            } else {
                let (expected_name, expected_type) = &parameters[level - 1];
                self.work(name.len())?;
                name == expected_name && &value_type == expected_type
            };
            if !matches || binder.is_some() {
                return Err(unsupported("refinement expression binder scope"));
            }
            *binder = Some(caller.key(self.graph, &node.node_id).map_err(stopped)?);
        }
        let mut keys = Vec::new();
        let mut inputs = Vec::new();
        for (level, key) in selected.into_iter().enumerate() {
            if let Some(key) = key {
                self.push(&mut keys, key)?;
                self.push(&mut inputs, level)?;
            }
        }
        let projection =
            self.walker
                .project_term_with(&root, &keys, count - keys.len(), owner, caller)?;
        if projection
            .has_unrepresented_types_with(self.world.types(), caller)
            .map_err(stopped)?
        {
            return Err(unsupported("refinement expression type representation"));
        }
        Ok((projection, inputs))
    }

    fn steps<'p>(
        &self,
        view: RefinementView<'p>,
        context: &std::cell::RefCell<&mut InputPreparation<'_>>,
    ) -> Result<Vec<PreparedRefinementStep<'p>>, RefinementRowRefusal> {
        if view.steps().is_empty() {
            return Ok(Vec::new());
        }
        let sources = self.at_locus(context, STEP_SOURCE, |reader| reader.step_sources(view))?;
        let mut prepared = Vec::new();
        for (ordinal, (step, source)) in view.steps().iter().zip(sources).enumerate() {
            let locus = match &step.target {
                RefinementStepTarget::Operation { .. } => NativeJoinLocus {
                    source: NativeJoinLocusSource::ReachedRow(ordinal),
                    form: "refinement-history-step-receiver",
                },
                _ => STEP_SOURCE,
            };
            self.at_locus(context, locus, |reader| {
                reader.work(1)?;
                if u64::try_from(ordinal).ok() != Some(source.ordinal) {
                    return Err(step_source_refusal());
                }
                let receiver =
                    if let RefinementStepTarget::Operation { receiver, .. } = &step.target {
                        let owner = reader.owner(format_args!(
                            "refinement {} step {ordinal} ({}) receiver",
                            view.name(),
                            step.source_class,
                        ))?;
                        Some(reader.project_with_scope(receiver, None, &[], owner)?.0)
                    } else {
                        None
                    };
                reader.push(&mut prepared, (&source.region, receiver))
            })?;
        }
        Ok(prepared)
    }

    fn step_sources<'p>(
        &self,
        view: RefinementView<'p>,
    ) -> Result<&'p [CheckedRefinementStepRowRegion], RefinementRowRefusal> {
        let rows = view
            .package()
            .refinement_step_rows()
            .ok_or_else(step_source_refusal)?;
        for (index, row) in rows.iter().enumerate() {
            self.work(1)?;
            if self
                .caller
                .compare_ids(&row.node_id, view.node())
                .map_err(|_| self.caller.stopped())?
                .is_eq()
            {
                // Strict admission gives this node one contiguous sidecar row per ordinal.
                let end = index
                    .checked_add(view.steps().len())
                    .ok_or_else(step_source_refusal)?;
                return rows.get(index..end).ok_or_else(step_source_refusal);
            }
        }
        Err(step_source_refusal())
    }

    fn at_locus<T>(
        &self,
        context: &std::cell::RefCell<&mut InputPreparation<'_>>,
        locus: NativeJoinLocus,
        read: impl FnOnce(&RefinementProjector<'_>) -> Result<T, RefinementRowRefusal>,
    ) -> Result<T, RefinementRowRefusal> {
        let previous = context.borrow_mut().replace_locus(locus);
        let result = crate::reader_protocol_projection::preparation::caller::with_input(
            context,
            locus,
            |caller| Ok(read(&RefinementProjector { caller, ..*self })),
        );
        context.borrow_mut().replace_locus(previous);
        result?
    }
}

fn step_source_refusal() -> RefinementRowRefusal {
    RefinementViewRefusal::new(RefinementViewCode::RowSource, "authored step source").into()
}

pub(crate) fn push<T>(
    caller: &dyn ReaderProvision,
    rows: &mut Vec<T>,
    value: T,
) -> Result<(), RefinementRowRefusal> {
    let reserve = || -> Result<(), crate::reader_protocol_projection::AdmissionStopped> {
        let width = std::mem::size_of::<T>();
        caller.work(1)?;
        if rows.len() == rows.capacity() {
            let additional = rows.len().max(1);
            let capacity = rows
                .len()
                .checked_add(additional)
                .ok_or_else(|| caller.overflow())?;
            let bytes = capacity
                .checked_mul(width)
                .ok_or_else(|| caller.overflow())?;
            caller.permit_allocation(bytes)?;
            caller.allocation(rows.try_reserve_exact(additional))?;
        }
        caller.storage(width)?;
        rows.push(value);
        Ok(())
    };
    reserve().map_err(|_| caller.stopped().into())
}

fn unsupported(fact: &'static str) -> RefinementRowRefusal {
    RefinementViewRefusal::new(RefinementViewCode::Expression, fact).into()
}

impl From<BareProtocolPreparationError> for RefinementRowRefusal {
    fn from(error: BareProtocolPreparationError) -> Self {
        match error {
            BareProtocolPreparationError::Selection(original) => Self::Projection(original),
            BareProtocolPreparationError::Identity(original) => {
                InputPreparationFailure::Codec(original).into()
            }
            BareProtocolPreparationError::Native(original) => Self::Diagnostic(original),
            BareProtocolPreparationError::ForeignWorld => unsupported("refinement row owner"),
        }
    }
}
