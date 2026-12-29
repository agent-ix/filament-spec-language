// SPDX-License-Identifier: AGPL-3.0-or-later
//! Local evaluator adapter for fsl-package's admitted reader projection.

use filament_checked::node::{CheckedLiteral, NodeKind};
use filament_exact::{Value, ValueType};
use filament_semantic_value::location::ExpressionLocation as Location;

use filament_semantic_value::provenance::OccurrenceKey;

use super::node_source::{Callee, NodeChildren, NodeSource};
use crate::simulation::model::BodyReads;
use ix_trace_rs::implements;

/// One node handle in the package-owned admitted projection.
#[derive(Clone, Copy)]
pub struct ReaderNode<'arena> {
    projection: &'arena fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    index: usize,
}

/// Allocation-free operands of an original package expression node.
pub struct ReaderChildren<'arena>(NodeChildren<'arena, ReaderNode<'arena>>);

impl<'arena> Iterator for ReaderChildren<'arena> {
    type Item = ReaderNode<'arena>;
    #[implements("NFR-141-AC-6")]
    fn next(&mut self) -> Option<Self::Item> {
        self.0.next()
    }
    #[implements("NFR-141-AC-6")]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl DoubleEndedIterator for ReaderChildren<'_> {
    #[implements("NFR-141-AC-6")]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back()
    }
}

impl ExactSizeIterator for ReaderChildren<'_> {}

impl<'arena> ReaderNode<'arena> {
    /// Whether both handles select the same original projected node.
    #[implements("FR-1012-AC-18", "FR-1012-AC-19")]
    pub(super) fn same_node(self, other: Self) -> bool {
        self.index == other.index && std::ptr::eq(self.projection, other.projection)
    }

    /// Whether this node borrows the exact supplied expression projection.
    #[implements("FR-1012-AC-18", "FR-1012-AC-19")]
    pub(crate) fn belongs_to(
        self,
        projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    ) -> bool {
        std::ptr::eq(self.projection, projection)
    }

    /// The frame extent retained by this node's original projection.
    #[implements("FR-1012-AC-18", "FR-1012-AC-19")]
    pub(crate) fn frame_slots(self) -> usize {
        self.projection.frame_slots()
    }

    /// The original expression projection's admitted root.
    pub fn root(
        projection: &'arena fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    ) -> Self {
        Self {
            projection,
            index: projection.root(),
        }
    }
}

impl<'arena> NodeSource<'arena> for ReaderNode<'arena> {
    type Child = usize;
    type Literal = CheckedLiteral;
    type Children = ReaderChildren<'arena>;

    fn kind(self) -> &'arena NodeKind<Self::Child, Self::Literal> {
        self.projection
            .kind(self.index)
            .expect("projection node index is valid")
    }

    fn literal(literal: &'arena Self::Literal) -> &'arena Value {
        &literal.0
    }

    fn at(self, child: Self::Child) -> Self {
        Self {
            projection: self.projection,
            index: child,
        }
    }

    fn value_type(self) -> &'arena ValueType {
        self.projection
            .value_type(self.index)
            .expect("projection node index is valid")
    }

    fn location(self) -> Option<&'arena Location> {
        self.projection.location(self.index)
    }

    fn conversion_operation(self) -> Option<&'static str> {
        self.projection.conversion_operation(self.index)
    }

    #[implements("FR-295-AC-2")]
    fn child_location(self, child: Self::Child) -> Option<Location> {
        let child_node = self.at(child);
        child_node.location().cloned().or_else(|| {
            let ordinal = self
                .children()
                .position(|candidate| candidate.same_node(child_node))?;
            self.location().map(|parent| parent.child(ordinal))
        })
    }

    #[implements("FR-531-AC-71")]
    fn runtime_position(self) -> Option<usize> {
        self.projection.runtime_position(self.index)
    }

    fn occurrence(self) -> Option<OccurrenceKey> {
        self.projection.occurrence(self.index).cloned()
    }

    #[implements("FR-107-AC-23")]
    fn occurrence_ref(self) -> Option<&'arena OccurrenceKey> {
        self.projection.occurrence(self.index)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn reader_point(
        self,
    ) -> Option<(
        &'arena fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
        usize,
    )> {
        Some((self.projection, self.index))
    }

    #[implements("NFR-141-AC-6")]
    fn children(self) -> Self::Children {
        ReaderChildren(NodeChildren::new(self))
    }

    #[implements("FR-107-AC-23")]
    fn try_for_each_child<E>(self, child: &mut impl FnMut(Self) -> Result<(), E>) -> Result<(), E> {
        for index in self
            .projection
            .children(self.index)
            .expect("projection node index is valid")
        {
            child(Self {
                projection: self.projection,
                index: *index,
            })?;
        }
        Ok(())
    }

    fn callee(
        self,
        _graph: Option<&'arena filament_checked::CheckedGraph>,
        function: usize,
    ) -> Option<Callee<'arena, Self>> {
        let function = self.projection.function(function)?;
        Some(Callee {
            name: function.name,
            body: Self {
                projection: self.projection,
                index: function.body,
            },
            slots: function.slots,
        })
    }
}

impl<'arena> fsl_semantics::model::footprint::AtomNode<'arena> for ReaderNode<'arena> {
    type Children = ReaderChildren<'arena>;

    fn form(self) -> fsl_semantics::model::footprint::AtomForm<'arena, Self> {
        fsl_semantics::model::footprint::atom_form(
            NodeSource::kind(self),
            NodeSource::value_type(self),
            |child| NodeSource::at(self, child),
            |child| NodeSource::kind(NodeSource::at(self, child)),
        )
    }

    #[implements("NFR-141-AC-6")]
    fn children(self) -> Self::Children {
        NodeSource::children(self)
    }
}

impl<'arena> fsl_semantics::model::footprint::ReadNode<'arena> for ReaderNode<'arena> {
    type Child = usize;
    type Literal = CheckedLiteral;
    type Children = ReaderChildren<'arena>;

    fn kind(self) -> &'arena NodeKind<Self::Child, Self::Literal> {
        NodeSource::kind(self)
    }

    fn at(self, child: Self::Child) -> Self {
        NodeSource::at(self, child)
    }

    fn value_type(self) -> &'arena ValueType {
        NodeSource::value_type(self)
    }

    fn location(self) -> Option<&'arena Location> {
        NodeSource::location(self)
    }

    #[implements("NFR-141-AC-6")]
    fn children(self) -> Self::Children {
        NodeSource::children(self)
    }

    fn callee(
        self,
        _graph: Option<&'arena dyn fsl_semantics::model::footprint::FootprintGraph>,
        function: usize,
    ) -> Option<Self> {
        NodeSource::callee(self, None, function).map(|callee| callee.body)
    }
}

/// One state clause of the package, its declaration and projected body.
pub(crate) struct ProjectedClause {
    /// The clause's declaration row.
    pub declaration: fsl_package_read::BareStateClauseDeclaration,
    /// The clause's body as evaluator nodes.
    pub clause: fsl_package_read::BareStateClause,
}

fn clause_body<'p>(
    projected: &'p ProjectedClause,
    operation: Option<&filament_checked::model::operation::OperationDeclaration>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<
    fsl_semantics::model::footprint::ClauseBody<'p, ReaderNode<'p>>,
    fsl_semantics::model::footprint::FootprintDerivationError,
> {
    use filament_checked::model::observation::Observation;
    use fsl_semantics::model::footprint::FootprintRefusal;
    let declaration = &projected.declaration;
    let mut types = vec![ValueType::Reference(declaration.context.clone())];
    let mut binds_result = false;
    if let Some(operation) = operation {
        if declaration.observation == Observation::Post {
            if let Some(result) = operation.result() {
                binds_result = true;
                types.push(result.checked_copy(bounds, storage)?);
            }
        }
        for (_, value_type) in operation.parameters() {
            types.push(value_type.checked_copy(bounds, storage)?);
        }
    }
    // The footprint reads a parameter by its slot, so the package's own
    // parameters must take their slots in declaration order, one for each
    // the operation declares.
    let declared = projected.clause.parameters();
    if declared.len() != types.len()
        || declared
            .iter()
            .enumerate()
            .any(|(position, (_, slot))| position != *slot)
    {
        return Err(FootprintRefusal::Unresolved {
            what: "state clause parameters in slot order",
        }
        .into());
    }
    let parameters: Vec<(String, ValueType)> = declared
        .iter()
        .map(|(name, _)| name.clone())
        .zip(types)
        .collect();
    let observation = declaration.observation;
    let root = ReaderNode::root(projected.clause.projection());
    Ok(fsl_semantics::model::footprint::ClauseBody {
        name: &declaration.name,
        identity: declaration.identity.clone(),
        context: declaration.context.clone(),
        operation: declaration
            .operation
            .as_ref()
            .map(|owner| (owner.declaring.clone(), owner.operation.clone())),
        binds_result,
        pre_reads: fsl_semantics::model::footprint::pre_observed_locations(
            root,
            observation,
            parameters.len(),
        ),
        parameters,
        observation,
        root,
    })
}

/// FR-155 "Derivation" over the package route: the symbolic footprint of
/// `operation` from the package's own projected state clauses, by the
/// derivation the source route runs over its checked clauses.
///
/// # Errors
///
/// [`fsl_semantics::model::footprint::FootprintRefusal`] as the derivation
/// refuses.
pub(crate) fn package_operation_footprint(
    (types, model): (
        &filament_semantic_value::declaration::TypeEnvironment,
        &fsl_semantics::model::state::StateModel,
    ),
    clauses: &[ProjectedClause],
    reference_literals: &std::collections::BTreeMap<
        (filament_exact::EffectiveId, Vec<u8>),
        Vec<filament_checked::key::DeclarationKey>,
    >,
    operation: fsl_semantics::model::footprint::PackageOperation<'_>,
    select: &dyn Fn(filament_exact::NodeKey) -> bool,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<
    fsl_semantics::model::footprint::SymbolicFootprint,
    fsl_semantics::model::footprint::FootprintDerivationError,
> {
    let bodies: Vec<_> = clauses
        .iter()
        .map(|clause| clause_body(clause, Some(operation.operation), bounds, storage))
        .collect::<Result<_, _>>()?;
    fsl_semantics::model::footprint::derive_selected_footprint_over(
        types,
        model,
        &bodies,
        reference_literals,
        operation,
        select,
        bounds,
        storage,
    )
}

/// FR-156 "Visibility" over the package route: the locations the state
/// constraint `clause` reads.
///
/// # Errors
///
/// As [`package_operation_footprint`].
pub(crate) fn package_constraint_reads(
    types: &filament_semantic_value::declaration::TypeEnvironment,
    model: &fsl_semantics::model::state::StateModel,
    clause: &ProjectedClause,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<BodyReads, fsl_semantics::model::footprint::FootprintDerivationError> {
    let body = clause_body(clause, None, bounds, storage)?;
    let reads = fsl_semantics::model::footprint::derive_constraint_reads_over(
        types, model, &body, bounds, storage,
    )?;
    Ok(BodyReads {
        reads,
        literals: fsl_semantics::model::footprint::reference_literals_of(body.root),
    })
}

/// FR-156 "Atom footprints" over the package route: the locations a
/// projected term reads, `receivers` being the slots that read as the receiver, and
/// the reference literals it names.
///
/// # Errors
///
/// As [`package_operation_footprint`].
pub(crate) fn package_term_reads(
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    model: &fsl_semantics::model::state::StateModel,
    receivers: &[usize],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<BodyReads, fsl_semantics::model::footprint::FootprintDerivationError> {
    let root = ReaderNode::root(projection);
    Ok(BodyReads {
        reads: fsl_semantics::model::footprint::derive_atom_reads_over(
            types, model, receivers, root, bounds, storage,
        )?,
        literals: fsl_semantics::model::footprint::reference_literals_of(root),
    })
}

/// FR-125-AC-18, FR-337 over the package route: the locations the `when`
/// guard of an `on each` activation reads, `receivers` being the slots of its
/// `over` and trigger binders.
///
/// # Errors
///
/// As [`package_operation_footprint`].
#[implements("FR-337-AC-14")]
pub(crate) fn package_guard_reads(
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    model: &fsl_semantics::model::state::StateModel,
    receivers: &[usize],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<BodyReads, fsl_semantics::model::footprint::FootprintDerivationError> {
    let root = ReaderNode::root(projection);
    Ok(BodyReads {
        reads: fsl_semantics::model::footprint::derive_guard_reads_over(
            types,
            model,
            &[],
            receivers,
            root,
            bounds,
            storage,
        )?,
        literals: fsl_semantics::model::footprint::reference_literals_of(root),
    })
}

/// MA-1 reads of an admitted protocol constraint. `receivers` contains only
/// frame slots whose binder is the protocol's actual `over` parameter.
pub(crate) fn package_node_reads(
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    model: &fsl_semantics::model::state::StateModel,
    name: &str,
    (parameters, receivers): (&[(String, ValueType)], &[usize]),
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<BodyReads, fsl_semantics::model::footprint::FootprintDerivationError> {
    let root = ReaderNode::root(projection);
    Ok(BodyReads {
        reads: fsl_semantics::model::footprint::derive_node_reads_over(
            types, model, name, parameters, receivers, root, bounds, storage,
        )?,
        literals: fsl_semantics::model::footprint::reference_literals_of(root),
    })
}

/// Original admitted ReaderNode static rules using borrowed native binder
/// metadata, under the caller's bounds and storage owner.
pub(crate) fn package_node_reads_diagnostic(
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    model: &fsl_semantics::model::state::StateModel,
    name: &str,
    (parameters, receivers): (&[(&str, &ValueType)], &[usize]),
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<BodyReads, fsl_semantics::model::footprint::FootprintDerivationError> {
    let root = ReaderNode::root(projection);
    Ok(BodyReads {
        reads: fsl_semantics::model::footprint::derive_node_reads_over_with_budget(
            types, model, None, name, parameters, receivers, root, bounds, storage,
        )?,
        literals: fsl_semantics::model::footprint::reference_literals_of_with_budget(
            root, bounds, storage,
        )?,
    })
}

/// One original package-operation static derivation over its actual prepared
/// clause bodies and the retained native model field index.
#[allow(
    clippy::too_many_arguments,
    reason = "all original prepared derivation inputs remain explicit"
)]
#[implements("FR-155-AC-2", "FR-155-AC-4", "FR-226-AC-13")]
pub(crate) fn package_operation_footprint_diagnostic(
    types: &filament_semantic_value::declaration::TypeEnvironment,
    model: &fsl_semantics::model::state::StateModel,
    clauses: &[ProjectedClause],
    fields: &std::collections::BTreeMap<
        filament_checked::key::DeclarationKey,
        std::sync::Arc<Vec<fsl_semantics::model::state::StateField>>,
    >,
    reference_literals: &fsl_semantics::model::footprint::ReferenceLiterals,
    operation: fsl_semantics::model::footprint::PackageOperation<'_>,
    selected: &std::collections::BTreeSet<filament_exact::NodeKey>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<
    fsl_semantics::model::footprint::SymbolicFootprint,
    fsl_semantics::model::footprint::FootprintDerivationError,
> {
    package_operation_footprint_diagnostic_selecting(
        types,
        model,
        clauses,
        fields,
        reference_literals,
        operation,
        Some(selected),
        bounds,
        storage,
    )
}

/// The original prepared ReaderNode footprint with optional exact selection.
/// None retains every actual clause of this operation; Some(empty) retains none.
/// Every temporary list and text copy is reserved in `storage` for the
/// derivation's duration.
#[allow(
    clippy::too_many_arguments,
    reason = "all original prepared derivation inputs and optional selection stay explicit"
)]
#[implements("FR-155-AC-2", "FR-155-AC-4", "FR-226-AC-13")]
pub(crate) fn package_operation_footprint_diagnostic_selecting(
    types: &filament_semantic_value::declaration::TypeEnvironment,
    model: &fsl_semantics::model::state::StateModel,
    clauses: &[ProjectedClause],
    fields: &std::collections::BTreeMap<
        filament_checked::key::DeclarationKey,
        std::sync::Arc<Vec<fsl_semantics::model::state::StateField>>,
    >,
    reference_literals: &fsl_semantics::model::footprint::ReferenceLiterals,
    operation: fsl_semantics::model::footprint::PackageOperation<'_>,
    selected: Option<&std::collections::BTreeSet<filament_exact::NodeKey>>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<
    fsl_semantics::model::footprint::SymbolicFootprint,
    fsl_semantics::model::footprint::FootprintDerivationError,
> {
    use filament_checked::model::observation::Observation;
    use fsl_semantics::model::footprint::{ClauseBody, FootprintAdmission, FootprintRefusal};
    let admission = FootprintAdmission::new(bounds, storage);
    let mut texts = TextLease::new(storage);
    let mut retained = Vec::new();
    for clause in clauses {
        admission.work(1)?;
        let Some(owner) = &clause.declaration.operation else {
            continue;
        };
        if owner.declaring != operation.declaring || owner.operation != operation.operation.name() {
            continue;
        }
        let admitted = match selected {
            None => true,
            Some(selected) => {
                let mut admitted = false;
                for identity in selected {
                    admission.admit_node_comparisons(identity, &clause.declaration.identity, 1)?;
                    if *identity == clause.declaration.identity {
                        admitted = true;
                        break;
                    }
                }
                admitted
            }
        };
        if admitted {
            admission.push(&mut retained, clause)?;
        }
    }
    // Complete this vector before borrowing self-type shells from it. Each
    // effective identity copy shares the original's storage owner.
    let mut self_types = Vec::new();
    for clause in &retained {
        admission.push(
            &mut self_types,
            ValueType::Reference(clause.declaration.context.clone()),
        )?;
    }
    let mut bodies = Vec::new();
    for (projected, self_type) in retained.iter().zip(&self_types) {
        admission.work(1)?;
        let declaration = &projected.declaration;
        let result = if declaration.observation == Observation::Post {
            operation.operation.result()
        } else {
            None
        };
        let declared = projected.clause.parameters();
        let unordered = || FootprintRefusal::Unresolved {
            what: "state clause parameters in slot order",
        };
        let expected = 1usize
            .checked_add(usize::from(result.is_some()))
            .and_then(|n| n.checked_add(operation.operation.parameters().len()))
            .ok_or_else(unordered)?;
        if declared.len() != expected {
            return Err(unordered().into());
        }
        let mut parameters = Vec::new();
        for (position, (name, slot)) in declared.iter().enumerate() {
            admission.work(1)?;
            if position != *slot {
                return Err(unordered().into());
            }
            let value_type = match (position, result) {
                (0, _) => self_type,
                (1, Some(result)) => result,
                (position, _) => {
                    let parameter = position
                        .checked_sub(1 + usize::from(result.is_some()))
                        .ok_or_else(unordered)?;
                    &operation
                        .operation
                        .parameters()
                        .get(parameter)
                        .ok_or_else(unordered)?
                        .1
                }
            };
            admission.push(&mut parameters, (name.as_str(), value_type))?;
        }
        let root = ReaderNode::root(projected.clause.projection());
        let pre_reads = fsl_semantics::model::footprint::pre_observed_locations_with_budget(
            root,
            declaration.observation,
            parameters.len(),
            bounds,
            storage,
        )?;
        let owner = match &declaration.operation {
            Some(owner) => Some((owner.declaring.clone(), texts.copy(&owner.operation)?)),
            None => None,
        };
        admission.push(
            &mut bodies,
            ClauseBody {
                name: &declaration.name,
                identity: declaration.identity.clone(),
                context: declaration.context.clone(),
                operation: owner,
                binds_result: result.is_some(),
                parameters,
                observation: declaration.observation,
                pre_reads,
                root,
            },
        )?;
    }
    fsl_semantics::model::footprint::derive_footprint_over_selecting_with_budget(
        types,
        model,
        &bodies,
        fields,
        reference_literals,
        operation,
        selected,
        bounds,
        storage,
    )
}

/// One storage lease that grows with every text copy a derivation makes and
/// is released when the derivation returns.
struct TextLease<'a> {
    storage: &'a filament_exact::StorageBudget,
    lease: Option<filament_exact::StorageLease>,
}

impl<'a> TextLease<'a> {
    fn new(storage: &'a filament_exact::StorageBudget) -> Self {
        Self {
            storage,
            lease: None,
        }
    }

    fn copy(&mut self, text: &str) -> Result<String, filament_exact::Stop> {
        use filament_exact::{Needed, PhysicalStop, Stop};
        let bytes = filament_exact::length_amount(text.len());
        match self.lease.as_mut() {
            Some(lease) => {
                let total = lease.bytes().checked_add(bytes).ok_or(Stop::Physical(
                    PhysicalStop::Capacity {
                        requested: Needed::Unrepresentable,
                    },
                ))?;
                lease.resize(total)?;
            }
            None => self.lease = Some(self.storage.reserve(bytes)?),
        }
        let mut output = String::new();
        output.try_reserve_exact(text.len()).map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: text.len(),
            })
        })?;
        output.push_str(text);
        Ok(output)
    }
}

/// FR-216-AC-6: model reads of an admitted protocol predicate, with every
/// object binder ranging over its complete declaring universe.
#[implements("FR-216-AC-6")]
pub(crate) fn package_slot_reads(
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    model: &fsl_semantics::model::state::StateModel,
    name: &str,
    parameters: &[(String, ValueType)],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<BodyReads, fsl_semantics::model::footprint::FootprintDerivationError> {
    let root = ReaderNode::root(projection);
    Ok(BodyReads {
        reads: fsl_semantics::model::footprint::derive_slot_reads_over(
            types, model, name, parameters, root, bounds, storage,
        )?,
        literals: fsl_semantics::model::footprint::reference_literals_of(root),
    })
}
