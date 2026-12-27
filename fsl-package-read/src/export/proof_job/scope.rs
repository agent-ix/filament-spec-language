// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_contract_model::{
    BoundedDomainForm, CheckedMemberType, CheckedNodeId, CheckedNodeKind, CheckedNodeOwner,
    CheckedOccurrenceRole, CheckedPackageV2, CheckedTerm, CheckedValueView, ScalarTypeForm,
    StateClauseKind,
};
use filament_exact::{Bounds, Integer, StorageBudget, ValueType};
use fsl_foundation::identity_text::WireLimits;
use serde_json::{json, Value};

use super::{OperationBinding, ProofSelectionRefusal as Refusal, Target};
use crate::reader_protocol_projection::{integer_range_type, TypeError};

pub(super) fn scalar_domain(
    package: &CheckedPackageV2,
    type_node: &CheckedNodeId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<ValueType>, Refusal> {
    bounds.poll().map_err(Refusal::Stopped)?;
    match package.node_kind(type_node) {
        Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Boolean)) => Ok(Some(ValueType::Boolean)),
        Some(CheckedNodeKind::BoundedDomain(BoundedDomainForm::IntegerRange)) => {
            let node = package.node(type_node).ok_or(Refusal::Form)?;
            integer_range_type(node, bounds, storage)
                .map(Some)
                .map_err(|error| match error {
                    TypeError::Stopped(stop) => Refusal::Stopped(stop),
                    _ => Refusal::Form,
                })
        }
        Some(_) => Ok(None),
        None => Err(Refusal::Form),
    }
}

pub(super) fn scope(
    package: &CheckedPackageV2,
    target: &Target<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<Value>, Refusal> {
    let mut scope = Scope {
        package,
        bounds,
        storage,
        ranges: Vec::new(),
        premises: Vec::new(),
    };
    match target {
        Target::Value { declaration, .. } => {
            let function = package.term(declaration).ok_or(Refusal::Form)?;
            let (parameters, _) =
                crate::reader_protocol_projection::function_parts(function).ok_or(Refusal::Form)?;
            scope.parameters(parameters)?;
        }
        Target::Definedness(clause) => {
            let (parameters, anchor) = clause_entry(clause)?;
            let (context, _) =
                crate::BarePackage::read_operation_anchor(package, anchor, bounds, storage)
                    .map_err(Refusal::Stopped)?
                    .ok_or(Refusal::Form)?;
            let node = package.node(context).ok_or(Refusal::Form)?;
            if matches!(node.owner.as_ref(), Some(CheckedNodeOwner::Model { .. })) {
                scope.model_receiver_fields(context)?;
            } else {
                let binding = super::operation_binding(package, anchor, bounds, storage)?;
                scope.fields(&binding)?;
            }
            scope.parameters(parameters)?;
        }
        Target::Post { clause, call } => {
            let (parameters, anchor) = clause_entry(clause)?;
            if anchor != call.anchor() {
                return Err(Refusal::Binding);
            }
            let first_parameter = usize::from(call.frame().result_view.is_some());
            let parameters = parameters.get(first_parameter..).ok_or(Refusal::Form)?;
            scope.check_parameters(call, parameters)?;
            scope.fields(call)?;
            scope.parameters(parameters)?;
            scope.authored_preconditions(call.anchor())?;
        }
        Target::Frame(call) => scope.operation_entry(call)?,
        Target::Invariant { members, .. } => {
            for operation in members.operations() {
                scope.operation_entry(operation)?;
            }
        }
        Target::Model(_) => return Err(Refusal::Form),
    }
    scope.finish()
}

fn clause_entry(term: &CheckedTerm) -> Result<(&[CheckedTerm], &CheckedNodeId), Refusal> {
    let CheckedTerm::Application { arguments, .. } = term else {
        return Err(Refusal::Form);
    };
    let [CheckedTerm::Aggregate { members, .. }, CheckedTerm::Reference { target: anchor }, _] =
        arguments.as_slice()
    else {
        return Err(Refusal::Form);
    };
    let [CheckedTerm::Reference { .. }, parameters @ ..] = members.as_slice() else {
        return Err(Refusal::Form);
    };
    Ok((parameters, anchor))
}

struct Scope<'p, 'b> {
    package: &'p CheckedPackageV2,
    bounds: &'b Bounds,
    storage: &'b StorageBudget,
    ranges: Vec<Value>,
    premises: Vec<Value>,
}

impl Scope<'_, '_> {
    fn poll(&self) -> Result<(), Refusal> {
        self.bounds.poll().map_err(Refusal::Stopped)
    }

    fn finish(mut self) -> Result<Vec<Value>, Refusal> {
        for rows in [&mut self.ranges, &mut self.premises] {
            rows.sort_by_cached_key(|row| row["locus"].to_string());
            rows.dedup();
            if rows
                .windows(2)
                .any(|rows| rows[0]["locus"] == rows[1]["locus"])
            {
                return Err(Refusal::Form);
            }
        }
        self.ranges.append(&mut self.premises);
        self.poll()?;
        Ok(self.ranges)
    }

    fn operation_entry(&mut self, call: &OperationBinding<'_>) -> Result<(), Refusal> {
        self.fields(call)?;
        let mut signature = None;
        for row in self.package.requirement_items() {
            self.poll()?;
            let Some(term @ CheckedTerm::Application { operation, .. }) =
                self.package.term(&row.claim)
            else {
                continue;
            };
            let first = match operation.state_clause_kind() {
                Ok(Some(StateClauseKind::Precondition)) => 0,
                Ok(Some(StateClauseKind::Postcondition)) => {
                    usize::from(call.frame().result_view.is_some())
                }
                _ => continue,
            };
            let (parameters, anchor) = clause_entry(term)?;
            if anchor != call.anchor() {
                continue;
            }
            let parameters = parameters.get(first..).ok_or(Refusal::Form)?;
            match self.check_parameters(call, parameters) {
                Ok(()) => {
                    signature = Some(parameters);
                    break;
                }
                Err(Refusal::Binding) => {}
                Err(error) => return Err(error),
            }
        }
        match signature {
            Some(parameters) => self.parameters(parameters)?,
            None if call.frame().parameters.is_empty() => {}
            None => return Err(Refusal::Form),
        }
        self.authored_preconditions(call.anchor())
    }

    fn check_parameters(
        &self,
        call: &OperationBinding<'_>,
        parameters: &[CheckedTerm],
    ) -> Result<(), Refusal> {
        if parameters.len() != call.frame().parameters.len() {
            return Err(Refusal::Binding);
        }
        for parameter in parameters {
            self.poll()?;
            let CheckedTerm::Reference { target } = parameter else {
                return Err(Refusal::Binding);
            };
            let binder = self
                .package
                .parameter_declaration(target)
                .map_err(|_| Refusal::Binding)?;
            let declared = self.package.node(target).ok_or(Refusal::Binding)?;
            let mut mappings = call.frame().parameters.iter().filter(|mapping| {
                mapping.name == binder.name && mapping.view.type_id == declared.semantic_type
            });
            if mappings.next().is_none() || mappings.next().is_some() {
                return Err(Refusal::Binding);
            }
        }
        Ok(())
    }

    fn parameters(&mut self, parameters: &[CheckedTerm]) -> Result<(), Refusal> {
        for formal in parameters {
            self.poll()?;
            let CheckedTerm::Reference { target } = formal else {
                return Err(Refusal::Form);
            };
            let node = self.package.node(target).ok_or(Refusal::Form)?;
            self.range(target, &node.semantic_type, &[])?;
        }
        Ok(())
    }

    fn fields(&mut self, call: &OperationBinding<'_>) -> Result<(), Refusal> {
        let receiver = call.receiver();
        let model = self
            .package
            .node(&receiver.type_id)
            .ok_or(Refusal::Binding)?;
        let fields = if matches!(&model.owner, Some(CheckedNodeOwner::Model { .. })) {
            Some(
                self.package
                    .model_object_fields(&receiver.type_id)
                    .map_err(|_| Refusal::Binding)?,
            )
        } else {
            None
        };
        for field in &receiver.fields {
            let declaring = match &fields {
                Some(fields) => fields
                    .field(&field.name)
                    .ok_or(Refusal::Binding)?
                    .declaring_node_id(),
                None => &receiver.type_id,
            };
            self.field(declaring, &field.view, &mut vec![field.name.as_ref()])?;
        }
        Ok(())
    }

    fn model_receiver_fields(&mut self, context: &CheckedNodeId) -> Result<(), Refusal> {
        let fields = self
            .package
            .model_object_fields(context)
            .map_err(|_| Refusal::Form)?;
        for field in fields.fields() {
            self.poll()?;
            match field.member_type() {
                Some(CheckedMemberType::Boolean) => {}
                Some(CheckedMemberType::IntRange { lower, upper }) => self.record_range(
                    field.declaring_node_id(),
                    &[field.name()],
                    &Integer::from(*lower),
                    &Integer::from(*upper),
                )?,
                _ => return Err(Refusal::Form),
            }
        }
        Ok(())
    }

    fn field<'p>(
        &mut self,
        receiver: &CheckedNodeId,
        view: &'p CheckedValueView,
        path: &mut Vec<&'p str>,
    ) -> Result<(), Refusal> {
        self.poll()?;
        if view.members.is_empty() {
            return self.range(receiver, &view.type_id, path);
        }
        for member in &view.members {
            path.push(member.name.as_ref());
            self.field(receiver, &member.view, path)?;
            path.pop();
        }
        Ok(())
    }

    fn range(
        &mut self,
        declaration: &CheckedNodeId,
        type_id: &CheckedNodeId,
        members: &[&str],
    ) -> Result<(), Refusal> {
        let range = match scalar_domain(self.package, type_id, self.bounds, self.storage)? {
            Some(ValueType::Boolean) => return Ok(()),
            Some(ValueType::Int(range)) => range,
            _ => return Err(Refusal::Form),
        };
        self.record_range(declaration, members, range.lower(), range.upper())
    }

    fn record_range(
        &mut self,
        declaration: &CheckedNodeId,
        members: &[&str],
        lower: &Integer,
        upper: &Integer,
    ) -> Result<(), Refusal> {
        let owner = &self.package.node(declaration).ok_or(Refusal::Form)?.owner;
        let role = if !members.is_empty() && matches!(owner, Some(CheckedNodeOwner::Model { .. })) {
            CheckedOccurrenceRole::Generated
        } else {
            CheckedOccurrenceRole::Declaration
        };
        let mut occurrence = None;
        for row in self.package.source_map() {
            self.poll()?;
            if &row.node_id == declaration
                && row.role == role
                && occurrence.replace(row.ordinal).is_some()
            {
                return Err(Refusal::Form);
            }
        }
        let ordinal = occurrence.ok_or(Refusal::Form)?;
        let mut locus = json!({"node": declaration, "occurrence": {"role": role.as_wire(), "ordinal": ordinal}});
        if !members.is_empty() {
            locus["members"] = json!(members);
        }
        let text = WireLimits::new(self.bounds, self.storage);
        let lower = text.integer_text(lower).map_err(Refusal::Stopped)?;
        let upper = text.integer_text(upper).map_err(Refusal::Stopped)?;
        self.ranges.push(
            json!({"kind": "effective-range", "locus": locus, "lower": lower, "upper": upper}),
        );
        Ok(())
    }

    fn authored_preconditions(&mut self, anchor: &CheckedNodeId) -> Result<(), Refusal> {
        for row in self.package.requirement_items() {
            self.poll()?;
            let Some(CheckedTerm::Application { operation, .. }) = self.package.term(&row.claim)
            else {
                continue;
            };
            if !matches!(
                operation.state_clause_kind(),
                Ok(Some(StateClauseKind::Precondition))
            ) {
                continue;
            }
            let clause = self.package.term(&row.claim).ok_or(Refusal::Form)?;
            let (_, declared_anchor) = clause_entry(clause)?;
            if declared_anchor == anchor && row.occurrence.role == CheckedOccurrenceRole::Claim {
                self.premises.push(json!({"kind": "authored-precondition", "locus": {"node": row.claim, "occurrence": row.occurrence}}));
            }
        }
        Ok(())
    }
}
