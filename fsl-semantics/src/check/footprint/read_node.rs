// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-155, FR-940: the footprint derivations over any tree of nodes a read
//! derivation can walk, so the package route reads the locations the source
//! route reads from the one derivation.

use std::collections::BTreeSet;

use filament_exact::{EffectiveId, NodeKey, ValueType};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::location::ExpressionLocation as Location;

use ix_trace_rs::implements;

use super::{
    constraint_reads_of, BodyScope, Derivation, DerivationClause, FootprintAdmission,
    FootprintBudget, FootprintDerivationError, FootprintObject, FootprintProvision,
    FootprintRefusal, Observed, Reader, ReferenceLiterals, SymbolicFootprint, SymbolicLocation,
};
use crate::check::SourceCheckedGraph;
use crate::model::state::StateModel;
use filament_checked::model::observation::Observation;
use filament_checked::node::NodeKind;
use filament_checked::CheckedNode;

/// A node of an expression tree a body read derivation walks: the checked
/// body of a source clause, or the reader projection of a package node
/// (FR-940 "Package forms of the source-checked evaluators"). One derivation
/// serves both, so a package clause reads the locations its source clause
/// reads.
pub trait ReadNode<'a>: Copy + 'a {
    /// What the node names an operand by.
    type Child: Copy + 'a;
    /// How a literal node holds its value.
    type Literal: 'a;
    /// The allocation-free child iterator for this node.
    type Children: DoubleEndedIterator<Item = Self> + ExactSizeIterator;

    /// What the node computes.
    fn kind(self) -> &'a NodeKind<Self::Child, Self::Literal>;

    /// The operand `child` names.
    fn at(self, child: Self::Child) -> Self;

    /// The node's checked static type.
    fn value_type(self) -> &'a ValueType;

    /// The node's location, where its source holds one.
    fn location(self) -> Option<&'a Location>;

    /// The node's direct operands in evaluation order.
    #[implements("NFR-141-AC-6")]
    fn children(self) -> Self::Children;

    /// Visit the same original operands without creating a temporary list.
    /// A paid derivation admits each visit and worklist push in this callback.
    ///
    /// # Errors
    /// The visitor's first refusal, before any later operand is visited.
    #[implements("FR-155-AC-2", "FR-226-AC-13")]
    fn try_for_each_child<E>(self, child: &mut impl FnMut(Self) -> Result<(), E>) -> Result<(), E> {
        crate::check::node_walk::try_for_each_node_child(self.kind(), &mut |id| child(self.at(id)))
    }

    /// The body of function `function` that a call at this node calls: out
    /// of `graph` for a checked body, out of the projection for a package
    /// node, which ignores `graph`.
    fn callee(self, graph: Option<&'a SourceCheckedGraph>, function: usize) -> Option<Self>;

    /// The possible function bodies and precondition clauses for this
    /// dispatched call, or `None` when this node source has no linked table.
    fn dispatch_functions(self, _graph: Option<&'a SourceCheckedGraph>) -> Option<Vec<usize>> {
        None
    }

    /// The same owner dispatch table with caller-funded lookup and output.
    /// A node source with no linked table keeps its original `None` policy.
    ///
    /// # Errors
    /// Original caller denial or actual allocation/size failure.
    fn dispatch_functions_with_budget(
        self,
        _graph: Option<&'a SourceCheckedGraph>,
        _budget: &mut dyn FootprintBudget,
    ) -> Result<Option<Vec<usize>>, FootprintDerivationError> {
        Ok(None)
    }
}

impl<'a> ReadNode<'a> for CheckedNode<'a> {
    type Child = filament_checked::node::NodeId;
    type Literal = filament_checked::node::CheckedLiteral;
    type Children = filament_checked::node::CheckedChildren<'a>;

    fn kind(self) -> &'a NodeKind<Self::Child, Self::Literal> {
        CheckedNode::kind(self)
    }

    fn at(self, child: Self::Child) -> Self {
        CheckedNode::at(self, child)
    }

    fn value_type(self) -> &'a ValueType {
        CheckedNode::value_type(self)
    }

    fn location(self) -> Option<&'a Location> {
        Some(CheckedNode::location(self))
    }

    #[implements("NFR-141-AC-6")]
    fn children(self) -> Self::Children {
        CheckedNode::children_iter(self)
    }

    fn callee(self, graph: Option<&'a SourceCheckedGraph>, function: usize) -> Option<Self> {
        graph?.function_state(function).map(|state| state.body())
    }

    fn dispatch_functions(self, graph: Option<&'a SourceCheckedGraph>) -> Option<Vec<usize>> {
        let graph = graph?;
        let application = graph.node_key(self)?.clone();
        let decision = graph
            .dispatch_producer_decisions()
            .get(&(application, self.location().clone()))?;
        let mut functions = BTreeSet::new();
        for (_, candidate) in decision.table.entries() {
            functions.insert(candidate.body());
            functions.extend(candidate.precondition_clauses().iter().copied());
        }
        Some(functions.into_iter().collect())
    }
    fn dispatch_functions_with_budget(
        self,
        graph: Option<&'a SourceCheckedGraph>,
        budget: &mut dyn FootprintBudget,
    ) -> Result<Option<Vec<usize>>, FootprintDerivationError> {
        let admission = FootprintAdmission::new(budget);
        admission.work(1)?;
        let Some(graph) = graph else {
            return Ok(None);
        };
        admission.work(1)?;
        let Some(application) = graph.node_key(self) else {
            return Ok(None);
        };
        // Traverse the existing immutable owner table. Native equality is
        // retained, and no temporary NodeKey/ExpressionLocation is cloned.
        for ((candidate, location), decision) in graph.dispatch_producer_decisions() {
            admission.work(1)?;
            admission
                .budget
                .borrow_mut()
                .admit_node_comparisons(application, candidate, 1)
                .map_err(|_| FootprintDerivationError::Denied)?;
            if candidate != application {
                continue;
            }
            if !crate::check::observation::location_equal_with_work(
                location,
                self.location(),
                &mut |units| admission.visit(units),
            )? {
                continue;
            }
            let mut functions = Vec::new();
            for (_, candidate) in decision.table.entries() {
                admission.work(1)?;
                insert_function(&mut functions, candidate.body(), &admission)?;
                for function in candidate.precondition_clauses() {
                    admission.work(1)?;
                    insert_function(&mut functions, *function, &admission)?;
                }
            }
            return Ok(Some(functions));
        }
        Ok(None)
    }
}

/// Same sorted unique native function indices as the original BTreeSet,
/// using only fallible admitted list growth and scalar comparisons.
fn insert_function(
    functions: &mut Vec<usize>,
    function: usize,
    admission: &FootprintAdmission<'_>,
) -> Result<(), FootprintDerivationError> {
    let mut at = functions.len();
    for (index, candidate) in functions.iter().enumerate() {
        admission.work(1)?;
        match candidate.cmp(&function) {
            std::cmp::Ordering::Equal => return Ok(()),
            std::cmp::Ordering::Greater => {
                at = index;
                break;
            }
            std::cmp::Ordering::Less => {}
        }
    }
    admission.work(functions.len() - at)?;
    admission.push(functions, function)?;
    functions[at..].rotate_right(1);
    Ok(())
}

/// Borrow one real native parameter name/type from existing clause metadata.
/// This view owns no values, identity, allocation allowance or inferred types.
pub trait ClauseParameters {
    /// The actual parameter at its declared slot, or genuine absence.
    fn parameter(&self, index: usize) -> Option<(&str, &ValueType)>;
}
impl ClauseParameters for Vec<(String, ValueType)> {
    fn parameter(&self, index: usize) -> Option<(&str, &ValueType)> {
        self.get(index)
            .map(|(name, value_type)| (name.as_str(), value_type))
    }
}
impl ClauseParameters for Vec<(&str, &ValueType)> {
    fn parameter(&self, index: usize) -> Option<(&str, &ValueType)> {
        self.get(index).copied()
    }
}

/// The original pre-observed locations, retained either by an ordinary
/// owned index or a paid borrowed-location list. No path is reconstructed.
pub trait PreReadLocations {
    /// Ordinary native membership policy.
    fn contains(&self, location: &Location) -> bool;
    /// Same native membership with work before each actual equality scan.
    ///
    /// # Errors
    /// The caller's original work denial.
    fn contains_with_work(
        &self,
        location: &Location,
        work: &mut dyn FnMut(u64) -> Result<(), FootprintDerivationError>,
    ) -> Result<bool, FootprintDerivationError>;
}
impl PreReadLocations for BTreeSet<Location> {
    fn contains(&self, location: &Location) -> bool {
        BTreeSet::contains(self, location)
    }
    fn contains_with_work(
        &self,
        location: &Location,
        work: &mut dyn FnMut(u64) -> Result<(), FootprintDerivationError>,
    ) -> Result<bool, FootprintDerivationError> {
        for candidate in self {
            work(1)?;
            if crate::check::observation::location_equal_with_work(
                candidate,
                location,
                &mut |units| work(units),
            )? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
impl PreReadLocations for Vec<&Location> {
    fn contains(&self, location: &Location) -> bool {
        self.as_slice().contains(&location)
    }
    fn contains_with_work(
        &self,
        location: &Location,
        work: &mut dyn FnMut(u64) -> Result<(), FootprintDerivationError>,
    ) -> Result<bool, FootprintDerivationError> {
        for candidate in self {
            work(1)?;
            if crate::check::observation::location_equal_with_work(
                candidate,
                location,
                &mut |units| work(units),
            )? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// One state clause body a footprint derivation reads, as the package route
/// projects it.
pub struct ClauseBody<'a, N, P = Vec<(String, ValueType)>, R = BTreeSet<Location>> {
    /// The clause's declared name.
    pub name: &'a str,
    /// The clause node's key.
    pub identity: NodeKey,
    /// The object type the clause constrains.
    pub context: EffectiveId,
    /// The declaring type and name of the operation a precondition or
    /// postcondition is anchored on.
    pub operation: Option<(EffectiveId, String)>,
    /// Whether slot 1 is `result`.
    pub binds_result: bool,
    /// `self`, `result` when bound, then the operation's parameters.
    pub parameters: P,
    /// The observation the clause's own reads take.
    pub observation: Observation,
    /// The locations the body reads under `pre(..)`.
    pub pre_reads: R,
    /// The body's root.
    pub root: N,
}

impl<N, P: ClauseParameters, R: PreReadLocations> ClauseBody<'_, N, P, R> {
    fn scope(&self) -> BodyScope<'_> {
        BodyScope {
            name: self.name,
            receivers: &[0],
            binds_result: self.binds_result,
            parameters: super::Parameters::Projected(&self.parameters),
            observed: Observed::Pre(&self.pre_reads),
            observation: self.observation,
        }
    }
}

/// The operation a package derivation reads: its receiver's type, its
/// declaring type, its name and parameters, and the object type of each bound
/// reference argument.
pub struct PackageOperation<'a> {
    /// The receiver's object type.
    pub receiver_type: EffectiveId,
    /// The declaring type.
    pub declaring: EffectiveId,
    /// The operation's declaration.
    pub operation: &'a filament_checked::model::operation::OperationDeclaration,
    /// The object type of each bound reference argument.
    pub arguments: &'a [(String, EffectiveId)],
}

/// The footprint of `operation` over clause bodies of any [`ReadNode`]
/// source with the subject-bound created reference literals: the package
/// route's derivation from its own projected clauses (FR-940), equal to the
/// source route's over the same clauses.
///
/// # Errors
///
/// [`FootprintRefusal::UnsupportedForm`] when a clause reads through a form
/// FSpec FR-383 gives no rule for, and [`FootprintRefusal::Unresolved`] when
/// the model does not declare a type the derivation needs.
pub fn derive_selected_footprint_over<'a, N: ReadNode<'a>>(
    types: &'a TypeEnvironment,
    model: &'a StateModel,
    clauses: &'a [ClauseBody<'a, N>],
    reference_literals: &'a ReferenceLiterals,
    operation: PackageOperation<'a>,
    select: &'a dyn Fn(NodeKey) -> bool,
) -> Result<SymbolicFootprint, FootprintRefusal> {
    let reader = Reader::over(types, model, None, Some(reference_literals))?;
    let clauses = clauses
        .iter()
        .map(|clause| DerivationClause {
            identity: &clause.identity,
            owner: clause
                .operation
                .as_ref()
                .map(|(declaring, name)| (declaring, name.as_str())),
            scope: clause.scope(),
            root: clause.root,
        })
        .collect();
    let PackageOperation {
        receiver_type,
        declaring,
        operation,
        arguments,
    } = operation;
    Derivation {
        reader,
        clauses,
        receiver_type,
        declaring,
        operation,
        arguments,
    }
    .run(select)
}

/// [`super::derive_constraint_reads`] over a clause body of any [`ReadNode`]
/// source.
///
/// # Errors
///
/// As [`super::derive_atom_reads`].
pub fn derive_constraint_reads_over<'a, N: ReadNode<'a>>(
    types: &'a TypeEnvironment,
    model: &'a StateModel,
    clause: &ClauseBody<'a, N>,
) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
    let reader = Reader::new(types, model)?;
    constraint_reads_of(&reader, &clause.scope(), clause.root, &clause.context)
}

fn unobserved<'c>(name: &'c str, parameters: &'c [(String, ValueType)]) -> BodyScope<'c> {
    BodyScope {
        name,
        receivers: &[0],
        binds_result: false,
        parameters: super::Parameters::Owned(parameters),
        observed: Observed::None,
        observation: Observation::Current,
    }
}

/// [`super::derive_slot_reads`] over a body of any [`ReadNode`] source.
///
/// # Errors
///
/// As [`super::derive_atom_reads`].
pub fn derive_slot_reads_over<'a, N: ReadNode<'a>>(
    types: &'a TypeEnvironment,
    model: &'a StateModel,
    name: &str,
    parameters: &[(String, ValueType)],
    body: N,
) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
    let reader = Reader::new(types, model)?;
    Ok(reader
        .body_reads(&unobserved(name, parameters), body)?
        .into_iter()
        .map(|(location, _)| match location {
            SymbolicLocation::Field { field, .. } => SymbolicLocation::AnyField { field },
            other => other,
        })
        .collect())
}

/// [`super::derive_node_reads`] over a body of any [`ReadNode`] source,
/// with the actual receiver slots of that source's binder frame. A compact
/// package frame may place its `over` binder at any slot, or omit it.
///
/// # Errors
///
/// As [`super::derive_atom_reads`].
pub fn derive_node_reads_over<'a, N: ReadNode<'a>>(
    types: &'a TypeEnvironment,
    model: &'a StateModel,
    name: &str,
    parameters: &[(String, ValueType)],
    receivers: &[usize],
    body: N,
) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
    let reader = Reader::new(types, model)?;
    let scope = BodyScope {
        receivers,
        ..unobserved(name, parameters)
    };
    super::node_reads_using(&reader, &scope, body, &super::LegacyFootprint)
}

/// [`super::derive_guard_reads`] over a body of any [`ReadNode`] source.
///
/// # Errors
///
/// As [`super::derive_atom_reads`].
pub fn derive_guard_reads_over<'a, N: ReadNode<'a>>(
    types: &'a TypeEnvironment,
    model: &'a StateModel,
    parameters: &[(String, ValueType)],
    receivers: &[usize],
    condition: N,
) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
    let reader = Reader::new(types, model)?;
    let alias = |object: FootprintObject| match object {
        FootprintObject::Param(_) => FootprintObject::Receiver,
        receiver @ FootprintObject::Receiver => receiver,
    };
    Ok(reader
        .body_reads(
            &BodyScope {
                receivers,
                ..unobserved("guard", parameters)
            },
            condition,
        )?
        .into_iter()
        .map(|(location, _)| match location {
            SymbolicLocation::Field { object, field } => SymbolicLocation::Field {
                object: alias(object),
                field,
            },
            SymbolicLocation::Membership { population, object } => SymbolicLocation::Membership {
                population,
                object: alias(object),
            },
            other => other,
        })
        .collect())
}

/// The locations `root` reads under `pre(..)`, or through a reference obtained
/// there (FR-104), in a clause whose own observation is `clause` and whose
/// slots below `roots` are its `self`, `result` and operation parameters.
pub fn pre_observed_locations<'a, N: ReadNode<'a>>(
    root: N,
    clause: Observation,
    roots: usize,
) -> BTreeSet<Location> {
    crate::check::observation::observed_reads(root, clause, roots)
        .into_iter()
        .filter(|(_, observation)| *observation == Observation::Pre)
        .filter_map(|(node, _)| node.location().cloned())
        .collect()
}

/// The reference literals a body of any [`ReadNode`] source names, each as
/// the (object type, identity) it is bound by.
pub fn reference_literals_of<'a, N: ReadNode<'a>>(root: N) -> Vec<(EffectiveId, Vec<u8>)> {
    match super::reference_literals_using(root, &super::LegacyFootprint) {
        Ok(found) => found,
        Err(never) => match never {
            FootprintRefusal::UnsupportedForm { .. } | FootprintRefusal::Unresolved { .. } => {
                unreachable!("literal collection has no semantic refusal")
            }
        },
    }
}

/// The original node-read derivation using borrowed native parameter types
/// and the caller's actual work/storage owner. Source callers pass their real
/// checked graph; package projections retain their original no-source graph.
///
/// # Errors
/// Original semantic refusal, caller denial, or native storage/size failure.
#[allow(
    clippy::too_many_arguments,
    reason = "the original node read inputs plus borrowed native graph and explicit admission"
)]
pub fn derive_node_reads_over_with_budget<'node, N: ReadNode<'node>>(
    types: &'node TypeEnvironment,
    model: &'node StateModel,
    graph: Option<&'node SourceCheckedGraph>,
    name: &str,
    parameters: &[(&str, &ValueType)],
    receivers: &[usize],
    body: N,
    budget: &mut dyn FootprintBudget,
) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError> {
    let admission = FootprintAdmission::new(budget);
    let reader = Reader::over_using(types, model, graph, None, &admission)?;
    let scope = BodyScope {
        name,
        receivers,
        binds_result: false,
        parameters: super::Parameters::Borrowed(parameters),
        observed: Observed::None,
        observation: Observation::Current,
    };
    super::node_reads_using(&reader, &scope, body, &admission)
}

/// The existing created-reference literal report, with fallible admitted
/// copies of the original native EffectiveId and authored identity bytes.
///
/// # Errors
/// Caller denial or actual storage/size failure, distinct from semantic refusal.
pub fn reference_literals_of_with_budget<'node, N: ReadNode<'node>>(
    root: N,
    budget: &mut dyn FootprintBudget,
) -> Result<Vec<(EffectiveId, Vec<u8>)>, FootprintDerivationError> {
    super::reference_literals_using(root, &FootprintAdmission::new(budget))
}

/// Original static operation rules over actual prepared package clause bodies
/// and the exact field table retained by the native ModelSystem owner.
///
/// # Errors
/// Original refusal, caller denial, or actual native allocation/size failure.
#[allow(
    clippy::too_many_arguments,
    reason = "original native derivation and its prepared owner inputs"
)]
#[implements("FR-155-AC-2", "FR-155-AC-4", "FR-226-AC-13")]
pub fn derive_selected_footprint_over_with_budget<
    'node,
    N: ReadNode<'node>,
    P: ClauseParameters + 'node,
    R: PreReadLocations + 'node,
>(
    types: &'node TypeEnvironment,
    model: &'node StateModel,
    clauses: &'node [ClauseBody<'node, N, P, R>],
    fields: &std::collections::BTreeMap<
        filament_checked::key::DeclarationKey,
        std::sync::Arc<Vec<crate::model::state::StateField>>,
    >,
    reference_literals: &'node ReferenceLiterals,
    operation: PackageOperation<'node>,
    selected: &BTreeSet<NodeKey>,
    budget: &mut dyn FootprintBudget,
) -> Result<SymbolicFootprint, FootprintDerivationError> {
    derive_footprint_over_selecting_with_budget(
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

/// The same original paid ReadNode derivation, selecting all operation clauses
/// for `None` and only the exact supplied identities for `Some` (including empty).
///
/// # Errors
/// Original refusal, caller denial and native allocation/size failure.
#[allow(
    clippy::too_many_arguments,
    reason = "original native derivation inputs and optional borrowed selection"
)]
#[implements("FR-155-AC-2", "FR-155-AC-4", "FR-226-AC-13")]
pub fn derive_footprint_over_selecting_with_budget<
    'node,
    N: ReadNode<'node>,
    P: ClauseParameters + 'node,
    R: PreReadLocations + 'node,
>(
    types: &'node TypeEnvironment,
    model: &'node StateModel,
    clauses: &'node [ClauseBody<'node, N, P, R>],
    fields: &std::collections::BTreeMap<
        filament_checked::key::DeclarationKey,
        std::sync::Arc<Vec<crate::model::state::StateField>>,
    >,
    reference_literals: &'node ReferenceLiterals,
    operation: PackageOperation<'node>,
    selected: Option<&BTreeSet<NodeKey>>,
    budget: &mut dyn FootprintBudget,
) -> Result<SymbolicFootprint, FootprintDerivationError> {
    let admission = FootprintAdmission::new(budget);
    let reader = Reader::over_using(types, model, None, Some(reference_literals), &admission)?;
    let mut found = Vec::new();
    for clause in clauses {
        admission.work(1)?;
        admission.push(
            &mut found,
            DerivationClause {
                identity: &clause.identity,
                owner: clause
                    .operation
                    .as_ref()
                    .map(|(declaring, name)| (declaring, name.as_str())),
                scope: clause.scope(),
                root: clause.root,
            },
        )?;
    }
    let PackageOperation {
        receiver_type,
        declaring,
        operation,
        arguments,
    } = operation;
    let derivation = Derivation {
        reader,
        clauses: found,
        receiver_type,
        declaring,
        operation,
        arguments,
    };
    derivation.run_using(
        &admission,
        &mut |holder| derivation.reference_fields_with_budget(holder, fields, &admission),
        &mut |identity, _| super::select_with_budget(selected, identity, &admission),
    )
}

/// The original FR104 walk, returning only genuine borrowed native locations
/// observed under pre. Its caller funds task/result/list growth before use.
///
/// # Errors
/// Caller denial or original native allocation/size failure.
pub fn pre_observed_locations_with_budget<'node, N: ReadNode<'node>>(
    root: N,
    clause: Observation,
    roots: usize,
    budget: &mut dyn FootprintBudget,
) -> Result<Vec<&'node Location>, FootprintDerivationError> {
    let observed =
        crate::check::observation::observed_reads_with_budget(root, clause, roots, budget)?;
    let admission = FootprintAdmission::new(budget);
    let mut found = Vec::new();
    for (node, observation) in observed {
        admission.work(1)?;
        if observation == Observation::Pre {
            if let Some(location) = node.location() {
                admission.push(&mut found, location)?;
            }
        }
    }
    Ok(found)
}
