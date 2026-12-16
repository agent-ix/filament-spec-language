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
) -> Result<
    fsl_semantics::model::footprint::ClauseBody<'p, ReaderNode<'p>>,
    fsl_semantics::model::footprint::FootprintRefusal,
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
                types.push(result.clone());
            }
        }
        types.extend(
            operation
                .parameters()
                .iter()
                .map(|(_, value_type)| value_type.clone()),
        );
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
        });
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
    types: &filament_semantic_value::declaration::TypeEnvironment,
    model: &fsl_semantics::model::state::StateModel,
    clauses: &[ProjectedClause],
    reference_literals: &std::collections::BTreeMap<
        (filament_exact::EffectiveId, Vec<u8>),
        Vec<filament_checked::key::DeclarationKey>,
    >,
    operation: fsl_semantics::model::footprint::PackageOperation<'_>,
    select: &dyn Fn(filament_exact::NodeKey) -> bool,
) -> Result<
    fsl_semantics::model::footprint::SymbolicFootprint,
    fsl_semantics::model::footprint::FootprintRefusal,
> {
    let bodies: Vec<_> = clauses
        .iter()
        .map(|clause| clause_body(clause, Some(operation.operation)))
        .collect::<Result<_, _>>()?;
    fsl_semantics::model::footprint::derive_selected_footprint_over(
        types,
        model,
        &bodies,
        reference_literals,
        operation,
        select,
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
) -> Result<BodyReads, fsl_semantics::model::footprint::FootprintRefusal> {
    let body = clause_body(clause, None)?;
    let reads = fsl_semantics::model::footprint::derive_constraint_reads_over(types, model, &body)?;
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
) -> Result<BodyReads, fsl_semantics::model::footprint::FootprintRefusal> {
    let root = ReaderNode::root(projection);
    Ok(BodyReads {
        reads: fsl_semantics::model::footprint::derive_atom_reads_over(
            types, model, receivers, root,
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
) -> Result<BodyReads, fsl_semantics::model::footprint::FootprintRefusal> {
    let root = ReaderNode::root(projection);
    Ok(BodyReads {
        reads: fsl_semantics::model::footprint::derive_guard_reads_over(
            types,
            model,
            &[],
            receivers,
            root,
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
    parameters: &[(String, ValueType)],
    receivers: &[usize],
) -> Result<BodyReads, fsl_semantics::model::footprint::FootprintRefusal> {
    let root = ReaderNode::root(projection);
    Ok(BodyReads {
        reads: fsl_semantics::model::footprint::derive_node_reads_over(
            types, model, name, parameters, receivers, root,
        )?,
        literals: fsl_semantics::model::footprint::reference_literals_of(root),
    })
}

/// Original admitted ReaderNode static rules using borrowed native binder
/// metadata and the caller's actual diagnostic admission.
pub(crate) fn package_node_reads_diagnostic(
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    model: &fsl_semantics::model::state::StateModel,
    name: &str,
    parameters: &[(&str, &ValueType)],
    receivers: &[usize],
    budget: &mut dyn fsl_semantics::model::footprint::FootprintBudget,
) -> Result<BodyReads, fsl_semantics::model::footprint::FootprintDerivationError> {
    let root = ReaderNode::root(projection);
    Ok(BodyReads {
        reads: fsl_semantics::model::footprint::derive_node_reads_over_with_budget(
            types, model, None, name, parameters, receivers, root, budget,
        )?,
        literals: fsl_semantics::model::footprint::reference_literals_of_with_budget(root, budget)?,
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
    budget: &mut dyn fsl_semantics::model::footprint::FootprintBudget,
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
        budget,
    )
}

/// The original prepared ReaderNode footprint with optional exact selection.
/// None retains every actual clause of this operation; Some(empty) retains none.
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
    budget: &mut dyn fsl_semantics::model::footprint::FootprintBudget,
) -> Result<
    fsl_semantics::model::footprint::SymbolicFootprint,
    fsl_semantics::model::footprint::FootprintDerivationError,
> {
    use filament_checked::model::observation::Observation;
    use fsl_semantics::model::footprint::{ClauseBody, FootprintDerivationError, FootprintRefusal};
    let mut retained = Vec::new();
    for clause in clauses {
        budget
            .work(1)
            .map_err(|_| FootprintDerivationError::Denied)?;
        let Some(owner) = &clause.declaration.operation else {
            continue;
        };
        if !footprint_effective_equal(&owner.declaring, &operation.declaring, budget)? {
            continue;
        }
        footprint_text_work(&owner.operation, budget)?;
        footprint_text_work(operation.operation.name(), budget)?;
        if owner.operation != operation.operation.name() {
            continue;
        }
        let admitted = match selected {
            None => true,
            Some(selected) => {
                let mut admitted = false;
                for identity in selected {
                    budget
                        .work(1)
                        .map_err(|_| FootprintDerivationError::Denied)?;
                    budget
                        .admit_node_comparisons(identity, &clause.declaration.identity, 1)
                        .map_err(|_| FootprintDerivationError::Denied)?;
                    if *identity == clause.declaration.identity {
                        admitted = true;
                        break;
                    }
                }
                admitted
            }
        };
        if admitted {
            footprint_push(&mut retained, clause, budget)?;
        }
    }
    // Complete this vector before borrowing self-type shells from it. Each
    // effective identity copy is the native fallible copy, never a ValueType
    // reparse or a caller's claim that a clone was already funded.
    let mut self_types = Vec::new();
    for clause in &retained {
        let context = footprint_effective_copy(&clause.declaration.context, budget)?;
        footprint_push(&mut self_types, ValueType::Reference(context), budget)?;
    }
    let mut bodies = Vec::new();
    for (projected, self_type) in retained.iter().zip(&self_types) {
        budget
            .work(1)
            .map_err(|_| FootprintDerivationError::Denied)?;
        let declaration = &projected.declaration;
        let result = if declaration.observation == Observation::Post {
            operation.operation.result()
        } else {
            None
        };
        let declared = projected.clause.parameters();
        let expected = 1usize
            .checked_add(usize::from(result.is_some()))
            .and_then(|n| n.checked_add(operation.operation.parameters().len()))
            .ok_or(FootprintDerivationError::SizeOverflow)?;
        if declared.len() != expected {
            return Err(FootprintRefusal::Unresolved {
                what: "state clause parameters in slot order",
            }
            .into());
        }
        let mut parameters = Vec::new();
        for (position, (name, slot)) in declared.iter().enumerate() {
            budget
                .work(1)
                .map_err(|_| FootprintDerivationError::Denied)?;
            if position != *slot {
                return Err(FootprintRefusal::Unresolved {
                    what: "state clause parameters in slot order",
                }
                .into());
            }
            let value_type = match (position, result) {
                (0, _) => self_type,
                (1, Some(result)) => result,
                (position, _) => {
                    let parameter = position
                        .checked_sub(1 + usize::from(result.is_some()))
                        .ok_or(FootprintDerivationError::SizeOverflow)?;
                    &operation
                        .operation
                        .parameters()
                        .get(parameter)
                        .ok_or(FootprintRefusal::Unresolved {
                            what: "state clause parameters in slot order",
                        })?
                        .1
                }
            };
            footprint_push(&mut parameters, (name.as_str(), value_type), budget)?;
        }
        let root = ReaderNode::root(projected.clause.projection());
        let pre_reads = fsl_semantics::model::footprint::pre_observed_locations_with_budget(
            root,
            declaration.observation,
            parameters.len(),
            budget,
        )?;
        budget
            .reserve(8)
            .map_err(|_| FootprintDerivationError::Denied)?;
        let identity = declaration.identity.clone();
        let context = footprint_effective_copy(&declaration.context, budget)?;
        let owner = match &declaration.operation {
            Some(owner) => Some((
                footprint_effective_copy(&owner.declaring, budget)?,
                footprint_text(&owner.operation, budget)?,
            )),
            None => None,
        };
        footprint_push(
            &mut bodies,
            ClauseBody {
                name: &declaration.name,
                identity,
                context,
                operation: owner,
                binds_result: result.is_some(),
                parameters,
                observation: declaration.observation,
                pre_reads,
                root,
            },
            budget,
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
        budget,
    )
}

fn footprint_push<T>(
    values: &mut Vec<T>,
    value: T,
    budget: &mut dyn fsl_semantics::model::footprint::FootprintBudget,
) -> Result<(), fsl_semantics::model::footprint::FootprintDerivationError> {
    use fsl_semantics::model::footprint::FootprintDerivationError;
    budget
        .work(1)
        .map_err(|_| FootprintDerivationError::Denied)?;
    let bytes = std::mem::size_of::<T>();
    let requested = values
        .len()
        .checked_add(1)
        .and_then(|n| n.checked_mul(bytes))
        .ok_or(FootprintDerivationError::SizeOverflow)?;
    budget
        .reserve(bytes)
        .map_err(|_| FootprintDerivationError::Denied)?;
    values
        .try_reserve_exact(1)
        .map_err(|_| FootprintDerivationError::Allocation { requested })?;
    values.push(value);
    Ok(())
}
fn footprint_text_work(
    text: &str,
    budget: &mut dyn fsl_semantics::model::footprint::FootprintBudget,
) -> Result<(), fsl_semantics::model::footprint::FootprintDerivationError> {
    use fsl_semantics::model::footprint::FootprintDerivationError;
    let units = u64::try_from(text.len()).map_err(|_| FootprintDerivationError::SizeOverflow)?;
    budget
        .work(units)
        .map_err(|_| FootprintDerivationError::Denied)
}
fn footprint_text(
    text: &str,
    budget: &mut dyn fsl_semantics::model::footprint::FootprintBudget,
) -> Result<String, fsl_semantics::model::footprint::FootprintDerivationError> {
    use fsl_semantics::model::footprint::FootprintDerivationError;
    footprint_text_work(text, budget)?;
    budget
        .reserve(text.len())
        .map_err(|_| FootprintDerivationError::Denied)?;
    let mut output = String::new();
    output
        .try_reserve_exact(text.len())
        .map_err(|_| FootprintDerivationError::Allocation {
            requested: text.len(),
        })?;
    output.push_str(text);
    Ok(output)
}
fn footprint_effective_copy(
    value: &filament_exact::EffectiveId,
    budget: &mut dyn fsl_semantics::model::footprint::FootprintBudget,
) -> Result<filament_exact::EffectiveId, fsl_semantics::model::footprint::FootprintDerivationError>
{
    use fsl_semantics::model::footprint::FootprintDerivationError;
    for part in value.owner_chain() {
        budget
            .work(1)
            .map_err(|_| FootprintDerivationError::Denied)?;
        footprint_text_work(part.package(), budget)?;
        footprint_text_work(part.node(), budget)?;
    }
    value
        .try_clone_with(&mut |bytes| budget.reserve(bytes))
        .map_err(|error| match error {
            filament_exact::IdentityCopyError::Policy(_) => FootprintDerivationError::Denied,
            filament_exact::IdentityCopyError::Allocation { requested }
            | filament_exact::IdentityCopyError::Capacity { requested } => {
                FootprintDerivationError::Allocation { requested }
            }
        })
}
fn footprint_effective_equal(
    left: &filament_exact::EffectiveId,
    right: &filament_exact::EffectiveId,
    budget: &mut dyn fsl_semantics::model::footprint::FootprintBudget,
) -> Result<bool, fsl_semantics::model::footprint::FootprintDerivationError> {
    use fsl_semantics::model::footprint::FootprintDerivationError;
    for value in [left, right] {
        budget
            .work(1)
            .map_err(|_| FootprintDerivationError::Denied)?;
        for part in value.owner_chain() {
            budget
                .work(1)
                .map_err(|_| FootprintDerivationError::Denied)?;
            footprint_text_work(part.package(), budget)?;
            footprint_text_work(part.node(), budget)?;
        }
    }
    Ok(left == right)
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
) -> Result<BodyReads, fsl_semantics::model::footprint::FootprintRefusal> {
    let root = ReaderNode::root(projection);
    Ok(BodyReads {
        reads: fsl_semantics::model::footprint::derive_slot_reads_over(
            types, model, name, parameters, root,
        )?,
        literals: fsl_semantics::model::footprint::reference_literals_of(root),
    })
}
