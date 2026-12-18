// SPDX-License-Identifier: AGPL-3.0-or-later

use std::collections::BTreeMap;

use filament_contract_model::{
    CheckedAbstractionFrame, CheckedAbstractionObject, CheckedLiteralValue,
    CheckedModelFieldReadError, CheckedModelFieldsError, CheckedModelOperation,
    CheckedModelOperations, CheckedNativeTraversalBudget, CheckedNodeComparisonError,
    CheckedNodeId, CheckedNodeKind, CheckedNodeOwner, CheckedOccurrence, CheckedOccurrenceRole,
    CheckedOperationReadErrorCode, CheckedPackageV2, CheckedSemanticNodeV2, CheckedTerm,
    CompositeTypeForm, OperationBody, OperationContractRecord, RequirementItemRow, StateClauseKind,
};

use super::{reference, FormalOwner, ProjectionResult, Reader, Reads, LOCUS};
use crate::export::{
    EntryValue, EntryValueSlot, EntryValues, ExportRefusal, PreservationEntryValues,
    ProofInputError,
};
use crate::reader_protocol_projection::function_parts;

impl<'a> Reader<'a, '_> {
    pub(super) fn contract(
        &mut self,
        row: &RequirementItemRow,
        record: &OperationContractRecord,
    ) -> ProjectionResult<EntryValues> {
        if row.occurrence.role != CheckedOccurrenceRole::Claim {
            let anchor = record
                .operation
                .as_ref()
                .ok_or_else(|| self.unavailable())?;
            let (context, name, frame) = self.anchor(anchor)?;
            if record.invariant || (row.claim != *frame && row.claim != *anchor) {
                return Err(self.unavailable());
            }
            let census = self.operations(context)?;
            let operation = self.operation(&census, context, name)?;
            let mut values = self.receiver_fields(context, None)?;
            values.extend(self.body_parameters(anchor, operation)?);
            return Ok(EntryValues::new(values, Vec::new()));
        }

        let CheckedTerm::Application {
            operation,
            arguments,
            ..
        } = self.term(&row.claim)?
        else {
            return Err(self.unavailable());
        };
        let kind = operation
            .state_clause_kind()
            .map_err(|_| self.unavailable())?
            .ok_or_else(|| self.unavailable())?;
        if record.invariant != (kind == StateClauseKind::Invariant) {
            return Err(self.unavailable());
        }
        let [CheckedTerm::Aggregate { members, .. }, CheckedTerm::Reference { target }, body] =
            arguments.as_slice()
        else {
            return Err(self.unavailable());
        };
        let receiver = members
            .first()
            .and_then(reference)
            .ok_or_else(|| self.unavailable())?;
        let binder = &self.node(receiver)?.semantic_type;
        if self.package.node_kind(binder)
            != Some(CheckedNodeKind::CompositeType(CompositeTypeForm::Reference))
        {
            return Err(self.unavailable());
        }
        let CheckedTerm::Aggregate {
            members: reference_type,
            ..
        } = self.term(binder)?
        else {
            return Err(self.unavailable());
        };
        let context = match reference_type.as_slice() {
            [term] => reference(term),
            _ => None,
        }
        .ok_or_else(|| self.unavailable())?;

        let preservation = if kind == StateClauseKind::Invariant {
            self.preservation(context)?
        } else {
            Vec::new()
        };
        let reads = if kind == StateClauseKind::Precondition
            || (kind == StateClauseKind::Invariant && preservation.is_empty())
        {
            let mut reads = Reads::default();
            reads.collect(self, body)?;
            Some(reads)
        } else {
            None
        };
        let mut values = self.receiver_fields(context, reads.as_ref())?;
        match kind {
            StateClauseKind::Precondition | StateClauseKind::Postcondition => {
                if record.operation.as_ref() != Some(target) {
                    return Err(self.unavailable());
                }
                let (declaring, name, _) = self.anchor(target)?;
                let census = self.operations(context)?;
                let operation = self.operation(&census, declaring, name)?;
                let offset = 1 + usize::from(
                    kind == StateClauseKind::Postcondition && operation.result().is_some(),
                );
                let formals = members.get(offset..).ok_or_else(|| self.unavailable())?;
                if formals.len() != operation.parameters().len() {
                    return Err(self.unavailable());
                }
                for (position, (formal, parameter)) in
                    formals.iter().zip(operation.parameters()).enumerate()
                {
                    let node = self.named_formal(formal, parameter.name())?;
                    if reads
                        .as_ref()
                        .is_some_and(|reads| !reads.parameters.contains_key(node))
                    {
                        continue;
                    }
                    let locus =
                        self.formal_locus(node, &row.claim, FormalOwner::Clause(&row.occurrence))?;
                    self.parameter(
                        node,
                        position,
                        Some(target),
                        locus,
                        reads.as_ref(),
                        &mut values,
                    )?;
                }
            }
            StateClauseKind::Invariant if record.operation.is_none() && context == target => {}
            _ => return Err(self.unavailable()),
        }
        Ok(EntryValues::new(values, preservation))
    }

    fn operations(
        &mut self,
        context: &CheckedNodeId,
    ) -> ProjectionResult<CheckedModelOperations<'a>> {
        self.work(1)?;
        let limit = self
            .budget
            .work_limit()
            .saturating_sub(self.budget.consumed().work);
        let census = match self.package.model_operations(context, limit) {
            Ok(census) => census,
            Err(error) => {
                // WorkLimit reports attempted work, including the denied charge.
                // That receipt cannot supply the paid prefix to the ledger.
                if error.code != CheckedOperationReadErrorCode::WorkLimit {
                    self.work(u128::from(error.work))?;
                }
                return Err(ProofInputError::Export(ExportRefusal::OperationCensus(
                    error,
                )));
            }
        };
        self.work(u128::from(census.work()))?;
        Ok(census)
    }

    fn operation<'c>(
        &mut self,
        census: &'c CheckedModelOperations<'a>,
        declaring: &CheckedNodeId,
        name: &str,
    ) -> ProjectionResult<&'c CheckedModelOperation<'c>> {
        for operation in census.operations() {
            self.work(1)?;
            if operation.declaring_node_id() == declaring && operation.name() == name {
                return Ok(operation);
            }
        }
        Err(self.unavailable())
    }

    fn anchor(
        &mut self,
        id: &CheckedNodeId,
    ) -> ProjectionResult<(&'a CheckedNodeId, &'a str, &'a CheckedNodeId)> {
        let missing = || ProofInputError::MissingAnchor(id.clone());
        let CheckedTerm::OperationAnchorBody(body) = self.term(id)? else {
            return Err(missing());
        };
        let [CheckedTerm::Binding { value: context, .. }, CheckedTerm::Binding { value: name, .. }, CheckedTerm::Binding { value: frame, .. }] =
            &body.members
        else {
            return Err(missing());
        };
        let context = reference(context).ok_or_else(&missing)?;
        let frame = reference(frame).ok_or_else(&missing)?;
        let name = match reference(name) {
            Some(id) => self.term(id)?,
            None => name,
        };
        let Some(CheckedLiteralValue::Text(name)) =
            name.literal_read().map(|literal| literal.value)
        else {
            return Err(missing());
        };
        Ok((context, name, frame))
    }

    fn named_formal<'t>(
        &mut self,
        term: &'t CheckedTerm,
        name: &str,
    ) -> ProjectionResult<&'t CheckedNodeId> {
        self.work(1)?;
        let node = reference(term).ok_or_else(|| self.unavailable())?;
        let declaration = self
            .package
            .parameter_declaration(node)
            .map_err(|_| self.unavailable())?;
        if declaration.name.as_ref() != name {
            return Err(self.unavailable());
        }
        Ok(node)
    }

    fn body_parameters(
        &mut self,
        anchor: &CheckedNodeId,
        operation: &CheckedModelOperation<'_>,
    ) -> ProjectionResult<Vec<EntryValue>> {
        if operation.parameters().is_empty() {
            return Ok(Vec::new());
        }
        let mut owner = None;
        for row in self.package.operation_body_rows().unwrap_or_default() {
            self.work(1)?;
            if &row.declaring != operation.declaring_node_id()
                || row.operation.as_ref() != operation.name()
            {
                continue;
            }
            let OperationBody::Function { node } = &row.body else {
                return Err(ProofInputError::MissingBody(anchor.clone()));
            };
            if owner.replace(node).is_some() {
                return Err(self.unavailable());
            }
        }
        let owner = owner.ok_or_else(|| ProofInputError::MissingBody(anchor.clone()))?;
        let (formals, body) = function_parts(self.term(owner)?)
            .ok_or_else(|| ProofInputError::MissingBody(owner.clone()))?;
        let body = reference(body).ok_or_else(|| ProofInputError::MissingBody(owner.clone()))?;
        let [_, formals @ ..] = formals else {
            return Err(ProofInputError::MissingBody(owner.clone()));
        };
        if formals.len() != operation.parameters().len() {
            return Err(self.unavailable());
        }
        let mut values = Vec::new();
        for (position, (formal, parameter)) in
            formals.iter().zip(operation.parameters()).enumerate()
        {
            let node = self.named_formal(formal, parameter.name())?;
            let locus = self.formal_locus(node, owner, FormalOwner::OperationBody(body))?;
            self.parameter(node, position, Some(anchor), locus, None, &mut values)?;
        }
        Ok(values)
    }

    fn preservation(
        &mut self,
        context: &CheckedNodeId,
    ) -> ProjectionResult<Vec<PreservationEntryValues>> {
        let mut objects: BTreeMap<&CheckedNodeId, &CheckedAbstractionObject> = BTreeMap::new();
        let mut frames: BTreeMap<(&CheckedNodeId, &str), &CheckedAbstractionFrame> =
            BTreeMap::new();
        let mut anchors = BTreeMap::new();
        for node in &self.package.resolved_graph().nodes {
            match self.term(&node.node_id)? {
                CheckedTerm::AbstractionRelation {
                    objects: mappings,
                    frames: bindings,
                    ..
                } => {
                    for object in mappings {
                        self.work(1)?;
                        self.own(1)?;
                        if objects.insert(&object.type_id, object).is_some() {
                            return Err(self.unavailable());
                        }
                    }
                    for frame in bindings {
                        self.work(1)?;
                        self.own(1)?;
                        if frames
                            .insert((&frame.context, frame.operation.as_ref()), frame)
                            .is_some()
                        {
                            return Err(self.unavailable());
                        }
                    }
                }
                CheckedTerm::OperationAnchorBody(body) if body.execution_point.is_none() => {
                    let (declaring, name, frame) = self.anchor(&node.node_id)?;
                    self.own(1)?;
                    anchors
                        .entry((declaring, name))
                        .or_insert_with(Vec::new)
                        .push((&node.node_id, frame));
                }
                _ => {}
            }
        }
        if frames.is_empty() {
            return Ok(Vec::new());
        }
        let census = self.operations(context)?;
        let mut selected = Vec::new();
        for member in census.operations() {
            self.work(1)?;
            let declaring = member.declaring_node_id();
            let key = (declaring, member.name());
            let Some(&binding) = frames.get(&key) else {
                continue;
            };
            let Some(&[(anchor, operation_node)]) = anchors.get(&key).map(Vec::as_slice) else {
                return Err(ProofInputError::Export(
                    ExportRefusal::MissingOperationFrame {
                        item: self.claim.clone(),
                        operation: member.identity().into(),
                    },
                ));
            };
            let receiver = objects.get(context).ok_or_else(|| self.unavailable())?;
            let declaring = objects.get(declaring).ok_or_else(|| self.unavailable())?;
            let parameters = self.body_parameters(anchor, member)?;
            self.own(1)?;
            selected.push(PreservationEntryValues {
                identity: member.identity().into(),
                receiver: (**receiver).clone(),
                declaring: (**declaring).clone(),
                binding: binding.clone(),
                anchor: anchor.clone(),
                operation_node: operation_node.clone(),
                parameters,
            });
        }
        Ok(selected)
    }

    fn receiver_fields(
        &mut self,
        context: &CheckedNodeId,
        reads: Option<&Reads>,
    ) -> ProjectionResult<Vec<EntryValue>> {
        let fields = self.package.model_object_fields_with_budget(
            context,
            &mut CheckedNativeTraversalBudget::new(self.budget, self.cancel),
            LOCUS,
        );
        let selected = |declaring: &CheckedNodeId, name: &str| {
            reads.is_none_or(|reads| reads.reads_field(declaring, name))
        };
        let mut values = Vec::new();
        match fields {
            Ok(fields) => {
                for field in fields.fields() {
                    self.work(1)?;
                    let declaring = field.declaring_node_id();
                    if selected(declaring, field.name()) {
                        let member = field.member_type().ok_or_else(|| self.unavailable())?;
                        let domain = self.member_domain(member)?;
                        values.push(self.field(declaring, field.name(), domain)?);
                    }
                }
            }
            Err(CheckedModelFieldReadError::Object(
                CheckedModelFieldsError::NotModelObjectType,
            )) => {
                let CheckedTerm::Aggregate { members, .. } = self.term(context)? else {
                    return Err(self.unavailable());
                };
                for field in members {
                    self.work(1)?;
                    let CheckedTerm::Binding { name, value, .. } = field else {
                        return Err(self.unavailable());
                    };
                    if selected(context, name.as_ref()) {
                        let field_type =
                            source_field_type(value).ok_or_else(|| self.unavailable())?;
                        let (domain, _) = self.domain(field_type, None)?;
                        values.push(self.field(context, name.as_ref(), domain)?);
                    }
                }
            }
            Err(
                CheckedModelFieldReadError::Budget(stop)
                | CheckedModelFieldReadError::Compare(CheckedNodeComparisonError::Budget(stop)),
            ) => {
                return Err(ProofInputError::Stopped(stop));
            }
            Err(_) => return Err(self.unavailable()),
        }
        Ok(values)
    }

    fn field(
        &mut self,
        declaring: &CheckedNodeId,
        name: &str,
        domain: super::super::EntryValueDomain,
    ) -> ProjectionResult<EntryValue> {
        let source_node = self.node(declaring)?;
        let missing = || ProofInputError::MissingDeclaration {
            owner: declaring.clone(),
            members: vec![name.to_owned()],
        };
        let owner = source_node.owner.as_ref().ok_or_else(&missing)?;
        let declaration = if declaring.package.as_ref() == self.package.name()
            || matches!(owner, CheckedNodeOwner::Model { identity, .. } if self.package.selected_model_packages().any(|selected| selected == identity.as_ref()))
        {
            (self.package, source_node)
        } else {
            self.dependency_field(declaring.package.as_ref(), source_node)?
                .ok_or_else(&missing)?
        };
        let (package, node) = declaration;
        let mut occurrence = None;
        for candidate in &node.occurrences {
            self.work(1)?;
            let matches = match owner {
                CheckedNodeOwner::Model { .. } => {
                    node.occurrences.len() == 1
                        && candidate.role == CheckedOccurrenceRole::Generated
                        && candidate.ordinal == 0
                }
                CheckedNodeOwner::Source { .. } => {
                    candidate.role == CheckedOccurrenceRole::Declaration
                }
                _ => false,
            };
            if matches && occurrence.replace(candidate).is_some() {
                return Err(missing());
            }
        }
        let occurrence: &CheckedOccurrence = occurrence.ok_or_else(&missing)?;
        let mut found = false;
        for row in package.source_map() {
            self.work(1)?;
            if row.node_id == node.node_id
                && row.role == occurrence.role
                && row.ordinal == occurrence.ordinal
            {
                if found {
                    return Err(missing());
                }
                found = true;
            }
        }
        if !found {
            return Err(missing());
        }
        self.own(1)?;
        Ok(EntryValue::new(
            EntryValueSlot::Field {
                name: name.to_owned(),
                declaring_type: node.node_id.clone(),
            },
            vec![name.to_owned()],
            domain,
            true,
            package.name(),
            occurrence.clone(),
        ))
    }

    fn dependency_field(
        &mut self,
        owner: &str,
        source: &CheckedSemanticNodeV2,
    ) -> ProjectionResult<Option<(&'a CheckedPackageV2, &'a CheckedSemanticNodeV2)>> {
        let mut pending = std::collections::VecDeque::new();
        let mut visited = std::collections::BTreeSet::new();
        pending.push_back(self.package);
        let mut declaration = None;
        while let Some(package) = pending.pop_front() {
            self.work(1)?;
            if !visited.insert(std::ptr::from_ref(package)) {
                continue;
            }
            if package.name() == owner {
                for node in &package.resolved_graph().nodes {
                    self.work(1)?;
                    if node.owner == source.owner
                        && (matches!(source.owner.as_ref(), Some(CheckedNodeOwner::Model { .. }))
                            || node.declaration == source.declaration)
                        && declaration.replace((package, node)).is_some()
                    {
                        return Err(self.unavailable());
                    }
                }
            }
            for dependency in package.direct_dependencies() {
                self.own(1)?;
                pending.push_back(dependency);
            }
        }
        Ok(declaration)
    }
}

pub(super) fn source_field_type(term: &CheckedTerm) -> Option<&CheckedNodeId> {
    if let CheckedTerm::Aggregate { members, .. } = term {
        let [CheckedTerm::Binding { name, value, .. }] = members.as_slice() else {
            return None;
        };
        if name.as_ref() == "optional" {
            return reference(value);
        }
    }
    reference(term)
}
