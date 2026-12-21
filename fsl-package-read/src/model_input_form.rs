// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: the forms of a package the package route's model-check input does
//! not read yet.
//!
//! The package route builds a model check's input from a [`BarePackage`]'s
//! admitted nodes. A node of a form it does not read yet refuses the input,
//! so no input that leaves the node out is built.

use filament_contract_model::{
    ApplicationOperator, CheckedNodeId, CheckedNodeKind, CheckedOperationMember,
    CheckedSemanticNodeV2, CheckedTerm, CompositeTypeForm, ModelForm, ScalarTypeForm, StateForm,
};
use ix_trace_rs::implements;

use crate::input_preparation::InputPreparation;
use crate::{BarePackage, ImportedClauseFailure};

/// A form of a package the package route's model-check input does not read
/// yet.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnreadModelForm {
    /// A Boolean-field transition or a snapshot. A state clause, frame and
    /// operation anchor are read: the clause by its `claim_names` row and
    /// package form, the frame and anchor by theirs (FR-940).
    State,
    /// A timed model, time source, clock place or timed clause.
    TimedModel,
    /// Scoped timed guard families requiring per-slot union evaluation.
    TimedGuardFamilies,
    /// A hybrid model.
    Hybrid,
    /// A variant without a complete model-enum shape or model-union row.
    /// Each authenticated form is read from its rows (FR-531).
    Variant,
    /// A source `enum` declaration without its complete joined identity rows.
    Enumeration,
    /// An `object` declaration of the unit's own source package (FR-569).
    SourceObject,
}

impl UnreadModelForm {
    /// The form's name in a refusal record.
    #[implements("FR-940-AC-80")]
    pub fn name(self) -> &'static str {
        match self {
            Self::State => "state",
            Self::TimedModel => "timed-model",
            Self::TimedGuardFamilies => "timed-guard-families",
            Self::Hybrid => "hybrid",
            Self::Variant => "variant",
            Self::Enumeration => "enumeration",
            Self::SourceObject => "source-object",
        }
    }
}

#[implements("FR-940-AC-39", "FR-940-AC-30")]
fn unread(package: &BarePackage<'_>, node: &CheckedSemanticNodeV2) -> Option<UnreadModelForm> {
    let kind = package.package().node_kind(&node.node_id)?;
    match kind {
        CheckedNodeKind::State(
            StateForm::StateClause | StateForm::Frame | StateForm::OperationAnchor,
        ) => None,
        CheckedNodeKind::State(_) => Some(UnreadModelForm::State),
        // Timed nodes are read atomically by PackageModelInput's dense model
        // reader. That reader refuses unsupported clock forms with the exact
        // timed node, so rejecting them here would prevent it from running.
        // FR-940: protocol declarations are read through
        // `AnalysisView::protocol_execution_named` and the typed package
        // control/role surfaces in `protocol_view`.
        CheckedNodeKind::Protocol(_) => None,
        CheckedNodeKind::Hybrid(_) => Some(UnreadModelForm::Hybrid),
        CheckedNodeKind::Model(ModelForm::VariantType) => {
            // Every admitted form is rebuilt from the same authenticated
            // identity supply that the evaluator's world reads (FR-531).
            let read = package.supply().is_some_and(|supply| {
                supply.identities.holds_model_enum(&node.node_id)
                    || supply
                        .identities
                        .model_unions()
                        .iter()
                        .any(|row| row.structural_node == node.node_id)
            });
            (!read).then_some(UnreadModelForm::Variant)
        }
        // Source union declarations and their ordered payloads are rebuilt
        // from the admitted `source_unions` identity rows by `BareWorld`.
        // The model-check input evaluator can therefore use their constructed
        // values and case arms just like the source-checked graph does.
        CheckedNodeKind::CompositeType(CompositeTypeForm::Union) => None,
        CheckedNodeKind::ScalarType(ScalarTypeForm::Enum) => {
            let read = package.source_enums.is_some()
                && package
                    .supply()
                    .is_some_and(|supply| supply.identities.holds_source_enum(&node.node_id));
            (!read).then_some(UnreadModelForm::Enumeration)
        }
        _ => None,
    }
}

impl BarePackage<'_> {
    /// Read the model/control partition of selected protocol refinements.
    /// A derived Boolean transition is covered only by its original concrete
    /// operation row and the same authored clauses the model evaluator reads.
    /// Ordinary model intake remains strict about every transition node.
    #[implements("FR-630-AC-13")]
    pub fn first_unread_protocol_refinement_form(
        &self,
        refinements: &[crate::RefinementView<'_>],
        model: Option<(
            &fsl_semantics::model::state::StateModel,
            &crate::BareWorld,
            &crate::wire_id::WireGraph,
        )>,
        budget: &crate::NativeJoinBudget,
        item_scope: bool,
    ) -> Result<Option<(UnreadModelForm, &CheckedNodeId)>, ImportedClauseFailure> {
        let locus = transition_locus();
        let mut preparation = InputPreparation::of(budget, locus);
        let budget = &mut preparation;
        crate::native_row::start(budget, locus.form)?;
        budget.work(0)?;
        let mut selected = Vec::new();
        for refinement in refinements {
            transition_work(budget)?;
            if !std::ptr::eq(refinement.package(), self.package()) {
                continue;
            }
            let Some(protocol) = refinement.protocol() else {
                continue;
            };
            let (owner, protocol) = match protocol {
                filament_contract_model::RefinementKey::Local(node) => (self, node),
                filament_contract_model::RefinementKey::External(key) => {
                    let Some(owner) = self
                        .dependency_views()
                        .iter()
                        .find(|owner| owner.package().name() == key.package.as_ref())
                    else {
                        continue;
                    };
                    (owner, &key.node)
                }
            };
            transition_items(budget, owner.package().resolved_graph().nodes.len())?;
            if crate::AnalysisView::protocol_execution(owner, protocol).is_ok() {
                transition_items(budget, 1)?;
                selected.push(*refinement);
            }
        }

        let mut clauses = Vec::new();
        let mut transition_index = None;
        for node in &self.package().resolved_graph().nodes {
            transition_work(budget)?;
            let Some(form) = unread(self, node) else {
                continue;
            };
            if form == UnreadModelForm::State
                && self.package().node_kind(&node.node_id)
                    == Some(CheckedNodeKind::State(StateForm::Transition))
                && transition_is_covered(
                    self,
                    node,
                    &selected,
                    model.map(|(model, _, _)| model),
                    &mut clauses,
                    &mut transition_index,
                    budget,
                )?
            {
                continue;
            }
            if form != UnreadModelForm::TimedModel && !(item_scope && form == UnreadModelForm::Hybrid) {
                return Ok(Some((form, &node.node_id)));
            }
        }
        if let Some((model, world, graph)) = model {
            self.validate_transition_clauses(&clauses, graph, world, model, locus, budget)?;
        }
        Ok(self
            .supply()
            .and_then(|supply| supply.identities.source_objects().first())
            .map(|row| (UnreadModelForm::SourceObject, &row.structural_node)))
    }

    /// Direct bounds and storage owner variant for a route without a native
    /// join ledger. All traversal and validation stops remain typed.
    pub fn first_unread_protocol_refinement_form_bounded(
        &self,
        refinements: &[crate::RefinementView<'_>],
        model: Option<(
            &fsl_semantics::model::state::StateModel,
            &crate::BareWorld,
            &crate::wire_id::WireGraph,
        )>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
        item_scope: bool,
    ) -> Result<Option<(UnreadModelForm, &CheckedNodeId)>, ImportedClauseFailure> {
        let locus = transition_locus();
        let mut preparation = InputPreparation::new(bounds, storage, locus);
        let budget = &mut preparation;
        crate::native_row::start(budget, locus.form)?;
        budget.work(0)?;
        let mut selected = Vec::new();
        for refinement in refinements {
            transition_work(budget)?;
            if !std::ptr::eq(refinement.package(), self.package()) {
                continue;
            }
            let Some(protocol) = refinement.protocol() else {
                continue;
            };
            let (owner, protocol) = match protocol {
                filament_contract_model::RefinementKey::Local(node) => (self, node),
                filament_contract_model::RefinementKey::External(key) => {
                    let Some(owner) = self
                        .dependency_views()
                        .iter()
                        .find(|owner| owner.package().name() == key.package.as_ref())
                    else {
                        continue;
                    };
                    (owner, &key.node)
                }
            };
            transition_items(budget, owner.package().resolved_graph().nodes.len())?;
            if crate::AnalysisView::protocol_execution(owner, protocol).is_ok() {
                transition_items(budget, 1)?;
                selected.push(*refinement);
            }
        }

        let mut clauses = Vec::new();
        let mut transition_index = None;
        for node in &self.package().resolved_graph().nodes {
            transition_work(budget)?;
            let Some(form) = unread(self, node) else {
                continue;
            };
            if form == UnreadModelForm::State
                && self.package().node_kind(&node.node_id)
                    == Some(CheckedNodeKind::State(StateForm::Transition))
                && transition_is_covered(
                    self,
                    node,
                    &selected,
                    model.map(|(model, _, _)| model),
                    &mut clauses,
                    &mut transition_index,
                    budget,
                )?
            {
                continue;
            }
            if form != UnreadModelForm::TimedModel && !(item_scope && form == UnreadModelForm::Hybrid) {
                return Ok(Some((form, &node.node_id)));
            }
        }
        if let Some((model, world, graph)) = model {
            self.validate_transition_clauses(&clauses, graph, world, model, locus, budget)?;
        }
        Ok(self
            .supply()
            .and_then(|supply| supply.identities.source_objects().first())
            .map(|row| (UnreadModelForm::SourceObject, &row.structural_node)))
    }

    /// The first node, in the package's node order, of a form the package
    /// route's model-check input does not read yet. A source object is read
    /// by no node and is not one.
    pub fn first_unread_node_form(&self) -> Option<(UnreadModelForm, &CheckedNodeId)> {
        self.package()
            .resolved_graph()
            .nodes
            .iter()
            .find_map(|node| unread(self, node).map(|form| (form, &node.node_id)))
    }

    /// The first node, in the package's node order, of a form the package
    /// route's model-check input does not read yet; else the first source
    /// object of the supply's identity rows (FR-940). The source model the
    /// rows describe holds no population ([`BarePackage::source_model`]), so
    /// no input that steps it is built.
    pub fn first_unread_model_form(&self) -> Option<(UnreadModelForm, &CheckedNodeId)> {
        self.first_unread_observation_form(false, false, false)
    }

    /// Unread forms for a supplied timed trace, whose stamps replace timed-model stepping.
    pub fn first_unread_timed_trace_form(&self) -> Option<(UnreadModelForm, &CheckedNodeId)> {
        self.first_unread_observation_form(true, false, false)
    }

    /// The first unread node form when the caller is specifically rebuilding
    /// a source-object model from its authenticated rows.
    pub fn first_unread_source_object_form(&self) -> Option<(UnreadModelForm, &CheckedNodeId)> {
        self.first_unread_observation_form(false, true, false)
    }

    /// Unread observation forms within an ordinary named-item projection.
    #[doc(hidden)]
    pub fn first_unread_item_observation_form(
        &self,
        source_objects: bool,
    ) -> Option<(UnreadModelForm, &CheckedNodeId)> {
        self.first_unread_observation_form(!source_objects, source_objects, true)
    }

    fn first_unread_observation_form(
        &self,
        timed_trace: bool,
        source_objects: bool,
        item_scope: bool,
    ) -> Option<(UnreadModelForm, &CheckedNodeId)> {
        let found = self
            .package()
            .resolved_graph()
            .nodes
            .iter()
            .find_map(|node| {
                unread(self, node)
                    .filter(|form| !(timed_trace && *form == UnreadModelForm::TimedModel))
                    .filter(|form| !(item_scope && *form == UnreadModelForm::Hybrid))
                    .map(|form| (form, &node.node_id))
            });
        if found.is_some() {
            return found;
        }
        if source_objects {
            return None;
        }
        let rows = self.supply()?.identities;
        rows.source_objects()
            .first()
            .map(|row| (UnreadModelForm::SourceObject, &row.structural_node))
    }
}

#[implements("FR-630-AC-13")]
fn transition_locus() -> filament_contract_model::NativeJoinLocus {
    filament_contract_model::NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::Package,
        form: "protocol_refinement_transition",
    }
}

fn transition_clause_locus() -> filament_contract_model::NativeJoinLocus {
    filament_contract_model::NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::Package,
        form: "protocol_refinement_transition_clause",
    }
}

#[implements("FR-630-AC-13")]
fn transition_work(
    budget: &mut InputPreparation<'_>,
) -> Result<(), ImportedClauseFailure> {
    Ok(budget.work(1)?)
}

#[implements("FR-630-AC-13")]
fn transition_items(
    budget: &mut InputPreparation<'_>,
    count: usize,
) -> Result<(), ImportedClauseFailure> {
    Ok(crate::native_row::items(budget, transition_locus(), count)?)
}

/// Exact graph-node lookup rows built once for a selected refinement preflight.
struct TransitionNodeIndex<'a> {
    /// Sorted by native checked-ID order; equal IDs retain graph order.
    rows: Vec<(&'a CheckedNodeId, &'a CheckedSemanticNodeV2)>,
}

impl<'a> TransitionNodeIndex<'a> {
    #[implements("FR-630-AC-13")]
    fn new(
        package: &'a BarePackage<'_>,
        budget: &mut InputPreparation<'_>,
    ) -> Result<Self, ImportedClauseFailure> {
        let mut rows: Vec<(&'a CheckedNodeId, &'a CheckedSemanticNodeV2)> = Vec::new();
        for node in &package.package().resolved_graph().nodes {
            crate::reader_protocol_projection::native_index::room_at(
                &mut rows,
                budget,
                transition_locus(),
            )?;
            let mut low = 0;
            let mut high = rows.len();
            while low < high {
                budget.work(1)?;
                let middle = low + (high - low) / 2;
                let order = crate::wire_id::compare_node_ids_native(
                    rows[middle].0,
                    &node.node_id,
                    budget,
                )
                .map_err(crate::input_preparation::InputPreparationFailure::from)?;
                if order.is_le() {
                    low = middle + 1;
                } else {
                    high = middle;
                }
            }
            budget.work((rows.len() - low) as u128)?;
            rows.insert(low, (&node.node_id, node));
        }
        Ok(Self { rows })
    }
}

#[implements("FR-630-AC-13")]
fn transition_node<'a>(
    package: &'a BarePackage<'_>,
    id: &CheckedNodeId,
    index: &mut Option<TransitionNodeIndex<'a>>,
    budget: &mut InputPreparation<'_>,
) -> Result<Option<&'a CheckedSemanticNodeV2>, ImportedClauseFailure> {
    if index.is_none() {
        *index = Some(TransitionNodeIndex::new(package, budget)?);
    }
    let rows = &index
        .as_ref()
        .expect("transition lookup index was initialized")
        .rows;
    let (mut low, mut high) = (0, rows.len());
    while low < high {
        budget.work(1)?;
        let middle = low + (high - low) / 2;
        let order = crate::wire_id::compare_node_ids_native(rows[middle].0, id, budget)
            .map_err(crate::input_preparation::InputPreparationFailure::from)?;
        if order.is_lt() {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    if let Some((candidate, node)) = rows.get(low) {
        budget.work(1)?;
        if crate::wire_id::compare_node_ids_native(candidate, id, budget)
            .map_err(crate::input_preparation::InputPreparationFailure::from)?
            .is_eq()
        {
            return Ok(Some(node));
        }
    }
    Ok(None)
}

#[implements("FR-630-AC-13")]
fn transition_clause<'a>(
    node: &'a CheckedSemanticNodeV2,
    kind: filament_contract_model::StateClauseKind,
    anchor: &CheckedNodeId,
) -> Option<(&'a [CheckedTerm], &'a CheckedNodeId)> {
    let CheckedTerm::Application {
        operator: ApplicationOperator::StateClause,
        operation,
        arguments,
        ..
    } = &node.body
    else {
        return None;
    };
    if !matches!(operation.read().ok()?.member, Some(CheckedOperationMember::StateClause { clause, .. }) if *clause == kind)
    {
        return None;
    }
    let [CheckedTerm::Aggregate { members, .. }, CheckedTerm::Reference { target }, CheckedTerm::Reference { target: condition }] =
        arguments.as_slice()
    else {
        return None;
    };
    (target == anchor).then_some((members.as_slice(), condition))
}

#[implements("FR-630-AC-13")]
fn transition_is_covered<'p>(
    package: &'p BarePackage<'_>,
    node: &CheckedSemanticNodeV2,
    refinements: &[crate::RefinementView<'_>],
    model: Option<&fsl_semantics::model::state::StateModel>,
    clauses: &mut Vec<(&'p CheckedSemanticNodeV2, &'p filament_contract_model::ClaimNameRow)>,
    transition_index: &mut Option<TransitionNodeIndex<'p>>,
    budget: &mut InputPreparation<'_>,
) -> Result<bool, ImportedClauseFailure> {
    use crate::protocol_view::{argument, reference};
    use filament_contract_model::StateClauseKind;
    let CheckedTerm::Application {
        operator: ApplicationOperator::StateTransition,
        ..
    } = &node.body
    else {
        return Ok(false);
    };
    let Some(anchor) = argument(node, "anchor").and_then(reference) else {
        return Ok(false);
    };
    let Some((context, operation_name)) =
        package.operation_anchor_ref(anchor, budget.bounds(), budget.storage_owner())?
    else {
        return Ok(false);
    };
    let mut covered = false;
    for refinement in refinements {
        for row in refinement.steps() {
            transition_work(budget)?;
            let catalogued_operation = row.source_node.as_ref() == Some(context)
                && row.source_class.rsplit_once("::").is_some_and(|(_, name)| name == operation_name)
                && refinement.class_catalog().is_some_and(|catalog| catalog.concrete.iter().any(|entry| {
                    matches!(entry, filament_contract_model::RefinementConcreteClass::Declared { class, node, .. }
                        if class == &row.source_class && node == context)
                }));
            if (row.source_node.as_ref() == Some(anchor) || catalogued_operation)
                && refinement
                    .objects()
                    .iter()
                    .any(|row| row.concrete_type == *context)
            {
                covered = true;
            }
            if matches!(&row.target, filament_contract_model::RefinementStepTarget::Operation {
                operation: filament_contract_model::RefinementKey::Local(operation), ..
            } if operation == anchor)
                && refinement.objects().iter().any(|row| {
                    matches!(&row.abstract_type,
                    filament_contract_model::RefinementKey::Local(owner) if owner == context)
                })
            {
                covered = true;
            }
        }
    }
    if !covered {
        return Ok(false);
    }
    let Some(subject) = argument(node, "subject").and_then(reference) else {
        return Ok(false);
    };
    let Some(post) = argument(node, "post").and_then(reference) else {
        return Ok(false);
    };
    let Some(post_node) = transition_node(package, post, transition_index, budget)? else {
        return Ok(false);
    };
    let Some((parameters, condition)) =
        transition_clause(post_node, StateClauseKind::Postcondition, anchor)
    else {
        return Ok(false);
    };
    let Some(self_parameter) = parameters.first().and_then(reference) else {
        return Ok(false);
    };
    let Some(CheckedTerm::Aggregate {
        members: inputs, ..
    }) = argument(node, "inputs")
    else {
        return Ok(false);
    };
    if inputs.len() >= parameters.len()
        || parameters.get(parameters.len() - inputs.len()..) != Some(inputs.as_slice())
    {
        return Ok(false);
    }
    if let Some(model) = model {
        let Some(owner) = package.object_declaration_key(context) else {
            return Ok(false);
        };
        let Some(operation) = model.operation_declaration(&owner, operation_name) else {
            return Ok(false);
        };
        if operation.parameters.len() != inputs.len() {
            return Ok(false);
        }
    }
    let Some(subject_node) = transition_node(package, subject, transition_index, budget)? else {
        return Ok(false);
    };
    let CheckedTerm::Application {
        operator: ApplicationOperator::Query,
        operation,
        arguments,
        ..
    } = &subject_node.body
    else {
        return Ok(false);
    };
    let Ok(read) = operation.read() else {
        return Ok(false);
    };
    let Some(CheckedOperationMember::Field {
        declaration, name, ..
    }) = read.member
    else {
        return Ok(false);
    };
    if declaration != context
        || !package
            .package()
            .model_object_fields(context)
            .ok()
            .and_then(|fields| fields.field(name).cloned())
            .is_some_and(|field| {
                matches!(
                    field.member_type(),
                    Some(filament_contract_model::CheckedMemberType::Boolean)
                )
            })
    {
        return Ok(false);
    }
    let Some(deref) = arguments.first().and_then(reference) else {
        return Ok(false);
    };
    let Some(deref_node) = transition_node(package, deref, transition_index, budget)? else {
        return Ok(false);
    };
    if !matches!(&deref_node.body, CheckedTerm::Application { operator: ApplicationOperator::Deref, arguments, .. }
        if arguments.first().and_then(reference) == Some(self_parameter))
    {
        return Ok(false);
    }
    let Some(CheckedTerm::Aggregate { members: pre, .. }) = argument(node, "pre") else {
        return Ok(false);
    };
    if pre.len() > 1 {
        return Ok(false);
    }
    for (id, kind) in std::iter::once((post, StateClauseKind::Postcondition)).chain(
        pre.iter()
            .filter_map(reference)
            .map(|id| (id, StateClauseKind::Precondition)),
    ) {
        let Some(clause_node) = transition_node(package, id, transition_index, budget)? else {
            return Ok(false);
        };
        let Some((clause_parameters, _)) = transition_clause(clause_node, kind, anchor) else {
            return Ok(false);
        };
        if clause_parameters.first().and_then(reference) != Some(self_parameter)
            || clause_parameters.len() < inputs.len()
            || clause_parameters.get(clause_parameters.len() - inputs.len()..)
                != Some(inputs.as_slice())
        {
            return Ok(false);
        }
        let Some(row) = budget.at_locus(transition_clause_locus(), |budget| {
            transition_clause_row(package, id, budget)
        })? else {
            return Ok(false);
        };
        if model.is_some() {
            crate::reader_protocol_projection::native_input_room(clauses, budget)?;
            clauses.push((clause_node, row));
        }
    }
    if pre.iter().any(|term| reference(term).is_none()) {
        return Ok(false);
    }
    // The post-state subject must occur outside pre(...) in the original
    // condition. No state/control action is synthesized from this derivative.
    transition_items(budget, 1)?;
    let mut pending = vec![condition];
    let mut seen = std::collections::BTreeSet::new();
    while let Some(id) = pending.pop() {
        transition_work(budget)?;
        if id == subject {
            return Ok(true);
        }
        if seen.contains(id) {
            continue;
        }
        transition_items(budget, 1)?;
        seen.insert(id);
        let Some(expression) = transition_node(package, id, transition_index, budget)? else {
            return Ok(false);
        };
        if let CheckedTerm::Application {
            operator,
            arguments,
            ..
        } = &expression.body
        {
            if *operator == ApplicationOperator::Pre {
                continue;
            }
            transition_items(budget, arguments.len())?;
            let mut operands: Vec<_> = arguments.iter().collect();
            while let Some(operand) = operands.pop() {
                transition_work(budget)?;
                match operand {
                    CheckedTerm::Reference { target } => {
                        transition_items(budget, 1)?;
                        pending.push(target);
                    }
                    CheckedTerm::Binding { value, .. } => {
                        transition_items(budget, 1)?;
                        operands.push(value.as_ref());
                    }
                    CheckedTerm::Aggregate { members, .. } => {
                        transition_items(budget, members.len())?;
                        operands.extend(members.iter());
                    }
                    CheckedTerm::Application {
                        operator,
                        arguments,
                        ..
                    } if *operator != ApplicationOperator::Pre => {
                        transition_items(budget, arguments.len())?;
                        operands.extend(arguments.iter());
                    }
                    _ => {}
                }
            }
        }
    }
    Ok(false)
}

/// The transition selects its attached state clause by exact node identity.
/// Only that node's admitted claim rows can supply the occurrence name.
#[implements("FR-630-AC-13", "FR-940-AC-67")]
fn transition_clause_row<'p>(
    package: &'p BarePackage<'_>,
    id: &CheckedNodeId,
    budget: &mut InputPreparation<'_>,
) -> Result<Option<&'p filament_contract_model::ClaimNameRow>, ImportedClauseFailure> {
    use filament_contract_model::CheckedOccurrenceRole;
    let admitted = package.package();
    let rows = admitted.claim_names().unwrap_or_default();
    let locus = transition_clause_locus();
    let Some(key) = admitted
        .structural_key_with_budget(id, budget, locus)
        .map_err(crate::input_preparation::InputPreparationFailure::from)?
    else {
        return Ok(None);
    };
    // Strict admission orders rows by structural node and then occurrence.
    let (mut first, mut end) = (0, rows.len());
    while first < end {
        let middle = first + (end - first) / 2;
        budget.work(1)?;
        let Some(candidate) = admitted
            .structural_key_with_budget(&rows[middle].declaration, budget, locus)
            .map_err(crate::input_preparation::InputPreparationFailure::from)?
        else {
            return Ok(None);
        };
        let order = crate::wire_id::compare_node_ids_native(candidate, key, budget)
            .map_err(crate::input_preparation::InputPreparationFailure::from)?;
        if order.is_lt() {
            first = middle + 1;
        } else {
            end = middle;
        }
    }
    let mut selected: Option<&filament_contract_model::ClaimNameRow> = None;
    for row in &rows[first..] {
        budget.work(1)?;
        if !crate::wire_id::compare_node_ids_native(&row.declaration, id, budget)
            .map_err(crate::input_preparation::InputPreparationFailure::from)?
            .is_eq() {
            break;
        }
        if row.occurrence.role != CheckedOccurrenceRole::Claim {
            continue;
        }
        let candidate = &row.declaration_region;
        if let Some(previous) = selected {
            let held = &previous.declaration_region;
            budget.work(
                1 + candidate.source.authority.len().min(held.source.authority.len()) as u128
                    + candidate.source.identity.len().min(held.source.identity.len()) as u128,
            )?;
            if (&candidate.source.authority, &candidate.source.identity, candidate.start)
                >= (&held.source.authority, &held.source.identity, held.start)
            {
                continue;
            }
        }
        selected = Some(row);
    }
    Ok(selected)
}
