// SPDX-License-Identifier: AGPL-3.0-or-later
//! Project the rule's input predicates separately from provider proof scope.

use std::collections::BTreeSet;

use filament_contract_model::{
    BorrowedTypeInvariantForm, CheckedMemberType, CheckedModelRecordFieldsError,
    CheckedNativeTraversalBudget, CheckedNodeId, CheckedOccurrenceRole, CheckedPackageV2,
    NativeJoinBudget,
};
use filament_exact::{Cancel, EffectiveId, Origin, Role, ValueType};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::ModelCheckInput;
use fsl_package::{BarePackage, EntryValues, PremiseTarget, RulePremise};
use fsl_package_base::wire_id::WireGraph;
use fsl_replay::contract_check::ContractSubject;
use ix_trace_rs::implements;

use super::{checked_frame_anchor, context_node_id, ProviderSelection};

#[implements("FSpec-FR-485-AC-2", "FSpec-FR-485-AC-13")]
pub(super) fn rule_premises(
    selection: &ProviderSelection<'_>,
    package: &CheckedPackageV2,
    graph: &WireGraph,
    values: &EntryValues,
    budget: &mut NativeJoinBudget,
    cancel: &Cancel,
) -> Option<Vec<RulePremise>> {
    let ProviderSelection::Contract(Ok(request), _) = selection else {
        return Some(Vec::new());
    };
    let input = &request.subject.input;
    let subject = request.claim.subject();
    let claim = request.claim.claim();
    let view = BarePackage::new(package);
    let node = |context: &EffectiveId| context_node_id(package, graph, input, context);
    let (context, operations) = match subject {
        ContractSubject::Invariant { context, .. } => {
            let operations: Vec<_> = values
                .preservation()
                .iter()
                .map(|operation| {
                    (
                        operation.anchor.clone(),
                        operation.request_declaring.clone(),
                        operation.binding.operation.to_string(),
                    )
                })
                .collect();
            if operations.is_empty() {
                return Some(Vec::new());
            }
            (context.clone(), operations)
        }
        ContractSubject::Precondition { context, .. }
        | ContractSubject::Postcondition { context, .. } => {
            let (declaring, name) = match subject {
                ContractSubject::Postcondition { operation, .. } => operation,
                _ => input
                    .state_clauses
                    .iter()
                    .find(|clause| {
                        &clause.identity == claim.node() && &clause.claim == claim.origin()
                    })?
                    .operation
                    .as_ref()?,
            };
            let anchor = checked_frame_anchor(package, graph, claim)?;
            let (anchor_owner, anchor_name) = view.operation_anchor(&anchor)?;
            if node(declaring).as_ref() != Some(anchor_owner) || name != &anchor_name {
                return None;
            }
            (
                context.clone(),
                vec![(anchor, anchor_owner.clone(), anchor_name)],
            )
        }
        ContractSubject::Frame => {
            let anchor = checked_frame_anchor(package, graph, claim)?;
            let (declaring, name) = view.operation_anchor(&anchor)?;
            let context = input
                .types
                .object_types()
                .map(|context| context.key())
                .find(|context| node(context).as_ref() == Some(declaring))?;
            (context, vec![(anchor, declaring.clone(), name)])
        }
        _ => return Some(Vec::new()),
    };

    let mut premises = BTreeSet::new();
    for clause in &input.state_clauses {
        if clause.invariant
            && input
                .types
                .conforms(context.clone(), clause.context.clone())
        {
            premises.insert(RulePremise {
                occurrence: OccurrenceKey::new(clause.identity.clone(), clause.claim.clone()),
                target: PremiseTarget::Context,
            });
        }
    }
    let mut funded = CheckedNativeTraversalBudget::new(budget, cancel);
    let invariants = match package.type_invariant_forms_with_budget(&mut funded).ok()? {
        Some(invariants) => invariants,
        // The writer has no type-invariant table in a source-only package.
        None if package.selected_model_packages().len() == 0 => {
            return Some(premises.into_iter().collect());
        }
        None => return None,
    };
    if invariants.is_empty() {
        return Some(premises.into_iter().collect());
    }
    let reader = TypePremises {
        package,
        graph,
        invariants: &invariants,
    };
    reader.add(&node(&context)?, PremiseTarget::Receiver, &mut premises)?;
    for (anchor, declaring, name) in operations {
        let operation = operation(input, &node, &declaring, &name)?;
        for (position, (_, argument)) in operation.parameters().iter().enumerate() {
            let Some(ty) = (match argument {
                ValueType::Composite(record) => Some(graph.wire_id(record).ok()?),
                ValueType::Reference(object) => Some(node(object)?),
                _ => None,
            }) else {
                continue;
            };
            reader.argument(
                &ty,
                &anchor,
                position,
                &mut Vec::new(),
                &mut BTreeSet::new(),
                &mut premises,
            )?;
        }
    }
    Some(premises.into_iter().collect())
}

#[implements("FSpec-FR-485-AC-13")]
fn operation<'a>(
    input: &'a ModelCheckInput<'_>,
    node: &impl Fn(&EffectiveId) -> Option<CheckedNodeId>,
    declaring: &CheckedNodeId,
    name: &str,
) -> Option<&'a filament_checked::model::operation::OperationDeclaration> {
    let owner = input
        .types
        .object_types()
        .map(|owner| owner.key())
        .find(|owner| node(owner).as_ref() == Some(declaring))?;
    input
        .operations
        .declared_by(owner)
        .iter()
        .find(|operation| operation.name() == name)
}

struct TypePremises<'a> {
    package: &'a CheckedPackageV2,
    graph: &'a WireGraph,
    invariants: &'a [BorrowedTypeInvariantForm<'a>],
}

impl TypePremises<'_> {
    #[implements("FSpec-FR-485-AC-13")]
    fn add(
        &self,
        ty: &CheckedNodeId,
        target: PremiseTarget,
        premises: &mut BTreeSet<RulePremise>,
    ) -> Option<()> {
        for invariant in self
            .invariants
            .iter()
            .filter(|form| form.row.applies_to.contains(ty))
        {
            let body = &invariant.row.body;
            let mut sites = self.package.source_map().iter().filter(|entry| {
                &entry.node_id == body && entry.role == CheckedOccurrenceRole::Expression
            });
            let site = sites.next()?;
            if sites.next().is_some() {
                return None;
            }
            premises.insert(RulePremise {
                occurrence: OccurrenceKey::new(
                    self.graph.key(body).ok()?,
                    Origin::new(Role::new(site.role.as_wire()), site.ordinal),
                ),
                target: target.clone(),
            });
        }
        Some(())
    }

    #[implements("FSpec-FR-485-AC-13")]
    fn argument(
        &self,
        ty: &CheckedNodeId,
        anchor: &CheckedNodeId,
        position: usize,
        path: &mut Vec<String>,
        visits: &mut BTreeSet<CheckedNodeId>,
        premises: &mut BTreeSet<RulePremise>,
    ) -> Option<()> {
        self.add(
            ty,
            PremiseTarget::Argument {
                anchor: anchor.clone(),
                position,
                members: path.clone(),
            },
            premises,
        )?;
        let fields = match self.package.model_record_fields(ty) {
            Ok(fields) => fields,
            Err(CheckedModelRecordFieldsError::NotModelRecordType) => return Some(()),
            Err(_) => return None,
        };
        if !visits.insert(ty.clone()) {
            return None;
        }
        for field in fields.fields() {
            if let Some(CheckedMemberType::Record(member)) = field.member_type() {
                path.push(field.name().to_owned());
                self.argument(member, anchor, position, path, visits, premises)?;
                path.pop();
            }
        }
        visits.remove(ty);
        Some(())
    }
}
