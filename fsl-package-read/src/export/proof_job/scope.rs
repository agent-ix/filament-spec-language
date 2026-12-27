// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_contract_model::{
    BoundedDomainForm, CheckedMemberType, CheckedNodeId, CheckedNodeKind, CheckedNodeOwner,
    CheckedOccurrenceRole, CheckedPackageV2, CheckedTerm, CheckedValueView, ScalarTypeForm,
    StateClauseKind,
};
use filament_exact::{Bounds, Integer, StorageBudget, ValueType};
use fsl_foundation::identity_text::WireLimits;
use serde_json::{json, Value};

use super::{
    EmittedMemberScope, OperationBinding, ProofSelectionRefusal as Refusal, SelectedConstraint,
    Target,
};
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

pub(super) fn admit(
    package: &CheckedPackageV2,
    target: &Target<'_>,
    emitted: &[EmittedMemberScope<'_>],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<Value>, Refusal> {
    let fresh = || Scope {
        package,
        bounds,
        storage,
        ranges: Vec::new(),
        premises: Vec::new(),
    };
    if let Target::Invariant {
        context,
        members,
        constraint,
        ..
    } = target
    {
        let Some((initial, emitted_calls)) = emitted.split_first() else {
            return Err(Refusal::EmittedScope);
        };
        if emitted_calls.len() != members.operations().len() {
            return Err(Refusal::EmittedScope);
        }
        let constraint = constraint.as_ref().map(constraint_entry);
        let mut joined = fresh();
        let mut scope = fresh();
        scope.initial_fields(context)?;
        joined.admit_member(scope, initial, None, None)?;
        for (call, emitted) in members.operations().iter().zip(emitted_calls) {
            let mut scope = fresh();
            scope.operation_entry(call)?;
            joined.admit_member(scope, emitted, Some(call.anchor()), constraint.as_ref())?;
        }
        let mut scope = joined.finish()?;
        scope.extend(constraint);
        return Ok(scope);
    }

    let [emitted] = emitted else {
        return Err(Refusal::EmittedScope);
    };
    let mut scope = fresh();
    let mut anchor = None;
    match target {
        Target::Value { declaration, .. } => {
            let function = package.term(declaration).ok_or(Refusal::Form)?;
            let (parameters, _) =
                crate::reader_protocol_projection::function_parts(function).ok_or(Refusal::Form)?;
            scope.parameters(parameters, None)?;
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
                scope.parameters(parameters, None)?;
            } else {
                let binding = super::operation_binding(package, anchor, bounds, storage)?;
                scope.check_parameters(&binding, parameters)?;
                scope.fields(&binding)?;
                scope.parameters(parameters, Some(&binding))?;
            }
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
            scope.parameters(parameters, Some(call))?;
            scope.authored_preconditions(call.anchor())?;
            anchor = Some(call.anchor());
        }
        Target::Frame(call) => {
            scope.operation_entry(call)?;
            anchor = Some(call.anchor());
        }
        Target::Invariant { .. } | Target::Model(_) => return Err(Refusal::Form),
    }
    let scope = scope.finish()?;
    check_member(emitted, anchor, &scope)?;
    Ok(scope)
}

fn check_member<'a>(
    emitted: &EmittedMemberScope<'_>,
    anchor: Option<&CheckedNodeId>,
    entries: impl IntoIterator<Item = &'a Value>,
) -> Result<(), Refusal> {
    if emitted.anchor != anchor || !entries.into_iter().eq(emitted.entries) {
        return Err(Refusal::EmittedScope);
    }
    Ok(())
}

fn constraint_entry(constraint: &SelectedConstraint<'_>) -> Value {
    json!({
        "kind": "state-constraint",
        "locus": {
            "node": constraint.node(),
            "occurrence": {
                "role": CheckedOccurrenceRole::Claim.as_wire(),
                "ordinal": constraint.ordinal(),
            },
        },
    })
}

pub(super) fn clause_entry(
    term: &CheckedTerm,
) -> Result<(&[CheckedTerm], &CheckedNodeId), Refusal> {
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

    fn canonicalize(&mut self) -> Result<(), Refusal> {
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
        self.poll()
    }

    fn finish(mut self) -> Result<Vec<Value>, Refusal> {
        self.canonicalize()?;
        self.ranges.append(&mut self.premises);
        Ok(self.ranges)
    }

    fn admit_member(
        &mut self,
        mut expected: Scope<'_, '_>,
        emitted: &EmittedMemberScope<'_>,
        anchor: Option<&CheckedNodeId>,
        constraint: Option<&Value>,
    ) -> Result<(), Refusal> {
        expected.canonicalize()?;
        let entries = expected
            .ranges
            .iter()
            .chain(&expected.premises)
            .chain(constraint);
        check_member(emitted, anchor, entries)?;
        self.ranges.append(&mut expected.ranges);
        self.premises.append(&mut expected.premises);
        self.poll()
    }

    fn initial_fields(&mut self, context: &CheckedNodeId) -> Result<(), Refusal> {
        let node = self.package.node(context).ok_or(Refusal::Form)?;
        if matches!(node.owner, Some(CheckedNodeOwner::Model { .. })) {
            return self.model_receiver_fields(context);
        }
        let mut receiver = None;
        for node in &self.package.resolved_graph().nodes {
            self.poll()?;
            let CheckedTerm::AbstractionRelation { objects, .. } = &node.body else {
                continue;
            };
            for object in objects {
                self.poll()?;
                if &object.type_id == context && receiver.replace(object).is_some() {
                    return Err(Refusal::Binding);
                }
            }
        }
        self.receiver_fields(receiver.ok_or(Refusal::Binding)?)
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
            Some(parameters) => self.parameters(parameters, Some(call))?,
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

    fn parameters(
        &mut self,
        parameters: &[CheckedTerm],
        binding: Option<&OperationBinding<'_>>,
    ) -> Result<(), Refusal> {
        for formal in parameters {
            self.poll()?;
            let CheckedTerm::Reference { target } = formal else {
                return Err(Refusal::Form);
            };
            let node = self.package.node(target).ok_or(Refusal::Form)?;
            if let Some(binding) = binding {
                let formal = self
                    .package
                    .parameter_declaration(target)
                    .map_err(|_| Refusal::Binding)?;
                let mapping = binding
                    .frame()
                    .parameters
                    .iter()
                    .find(|mapping| {
                        mapping.name == formal.name && mapping.view.type_id == node.semantic_type
                    })
                    .ok_or(Refusal::Binding)?;
                self.field(target, &mapping.view, &mut Vec::new())?;
            } else {
                self.range(target, &node.semantic_type, &[])?;
            }
        }
        Ok(())
    }

    fn fields(&mut self, call: &OperationBinding<'_>) -> Result<(), Refusal> {
        self.receiver_fields(call.receiver())
    }

    fn receiver_fields(
        &mut self,
        receiver: &filament_contract_model::CheckedAbstractionObject,
    ) -> Result<(), Refusal> {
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
                Some(CheckedMemberType::IntRange { lower, upper }) => self.record_range(
                    field.declaring_node_id(),
                    &[field.name()],
                    &Integer::from(*lower),
                    &Integer::from(*upper),
                )?,
                Some(_) => {}
                None => return Err(Refusal::Form),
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
            Some(ValueType::Int(range)) => range,
            Some(_) | None => return Ok(()),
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

#[cfg(test)]
mod tests {
    use filament_contract_model::CheckedNodePathSegment;
    use ix_trace_rs::trace;

    use super::*;

    #[test]
    #[trace("FSpec-FR-331-AC-99")]
    fn member_scope_requires_its_anchor_and_every_ordered_entry() {
        let anchor = |name: &str| CheckedNodeId {
            package: "proof".into(),
            path: vec![CheckedNodePathSegment::Name(name.into())],
            ordinal: 0,
        };
        let deposit = anchor("deposit");
        let withdraw = anchor("withdraw");
        let rows = [
            json!({"kind": "effective-range"}),
            json!({"kind": "authored-precondition"}),
        ];
        let scope = EmittedMemberScope {
            anchor: Some(&deposit),
            entries: &rows,
        };
        assert!(check_member(&scope, Some(&deposit), &rows).is_ok());
        assert!(matches!(
            check_member(&scope, Some(&withdraw), &rows),
            Err(Refusal::EmittedScope)
        ));
        assert!(matches!(
            check_member(&scope, None, &rows),
            Err(Refusal::EmittedScope)
        ));
        assert!(matches!(
            check_member(&scope, Some(&deposit), &rows[..1]),
            Err(Refusal::EmittedScope)
        ));
        assert!(matches!(
            check_member(&scope, Some(&deposit), rows.iter().rev()),
            Err(Refusal::EmittedScope)
        ));
    }
}
