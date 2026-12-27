// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_contract_model::{
    BoundedDomainForm, CheckedMemberType, CheckedNodeId, CheckedNodeKind, CheckedNodeOwner,
    CheckedOccurrenceRole, CheckedOperationReadBoundedError, CheckedPackageV2, CheckedTerm,
    ScalarTypeForm, StateClauseKind, ValueForm,
};
use filament_exact::{
    Bounds, Integer, Needed, PhysicalStop, Stop, StorageBudget, StorageLease, ValueType,
};
use fsl_foundation::identity_text::WireLimits;
use serde_json::{json, Value};

use super::{
    EmittedMemberScope, OperationBinding, ProofScope, ProofSelectionRefusal as Refusal,
    SelectedConstraint, Target,
};
use crate::reader_protocol_projection::{integer_range_type, reference_type_target, TypeError};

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
            let node = super::read_node(package, type_node, bounds)?.ok_or(Refusal::Form)?;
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
    arguments: &fsl_semantics::check::OperationArgumentSites,
    emitted: &[EmittedMemberScope<'_>],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ProofScope, Refusal> {
    if let Target::Invariant {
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
        let mut joined = Scope::new(package, bounds, storage)?;
        let constraint = constraint
            .as_ref()
            .map(|constraint| {
                joined.fund_row(constraint.node(), 0)?;
                Ok::<_, Refusal>(constraint_entry(constraint))
            })
            .transpose()?;
        let (scope, anchor) = member_scope(package, target, arguments, 0, bounds, storage)?;
        joined.admit_member(scope, initial, anchor, None)?;
        for (position, emitted) in emitted_calls.iter().enumerate() {
            let (scope, anchor) =
                member_scope(package, target, arguments, position + 1, bounds, storage)?;
            joined.admit_member(scope, emitted, anchor, constraint.as_ref())?;
        }
        return joined.finish(constraint);
    }

    let [emitted] = emitted else {
        return Err(Refusal::EmittedScope);
    };
    let (scope, anchor) = member_scope(package, target, arguments, 0, bounds, storage)?;
    let scope = scope.finish(None)?;
    check_member(emitted, anchor, scope.as_slice())?;
    Ok(scope)
}

pub(super) fn project_member(
    package: &CheckedPackageV2,
    target: &Target<'_>,
    arguments: &fsl_semantics::check::OperationArgumentSites,
    position: usize,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ProofScope, Refusal> {
    let (mut scope, _) = member_scope(package, target, arguments, position, bounds, storage)?;
    let constraint = match target {
        Target::Invariant {
            constraint: Some(constraint),
            ..
        } if position > 0 => {
            scope.fund_row(constraint.node(), 0)?;
            Some(constraint_entry(constraint))
        }
        _ => None,
    };
    scope.finish(constraint)
}

fn member_scope<'p, 'b>(
    package: &'p CheckedPackageV2,
    target: &Target<'p>,
    arguments: &fsl_semantics::check::OperationArgumentSites,
    position: usize,
    bounds: &'b Bounds,
    storage: &'b StorageBudget,
) -> Result<(Scope<'p, 'b>, Option<&'p CheckedNodeId>), Refusal> {
    let mut scope = Scope::new(package, bounds, storage)?;
    if let Target::Invariant {
        context, members, ..
    } = target
    {
        let Some(position) = position.checked_sub(1) else {
            scope.initial_fields(context)?;
            return Ok((scope, None));
        };
        let call = members.operations().get(position).ok_or(Refusal::Form)?;
        scope.operation_entry(call, arguments, context)?;
        return Ok((scope, Some(call.anchor())));
    }
    if position != 0 {
        return Err(Refusal::Form);
    }
    let mut anchor = None;
    match target {
        Target::Value { declaration, .. } => {
            let function = package.term(declaration).ok_or(Refusal::Form)?;
            let (parameters, _) =
                crate::reader_protocol_projection::function_parts(function).ok_or(Refusal::Form)?;
            scope.parameters(parameters, None)?;
        }
        Target::Definedness(clause) => {
            let (parameters, anchor, _) = clause_entry(clause)?;
            let (context, _) = crate::BarePackage::new(package)
                .operation_anchor_ref(anchor, bounds, storage)
                .map_err(Refusal::Stopped)?
                .ok_or(Refusal::Form)?;
            let node = super::read_node(package, context, bounds)?.ok_or(Refusal::Form)?;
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
            let (parameters, selected_anchor, self_parameter) = clause_entry(clause)?;
            if selected_anchor != call.anchor() {
                return Err(Refusal::Binding);
            }
            scope.fields(call)?;
            if !scope.operation_parameters(call, arguments)? {
                // Historical packages can still own the exact selected clause's
                // arguments. Its result binder is never an entry assumption.
                let first = usize::from(call.frame().result_view.is_some());
                let parameters = parameters.get(first..).ok_or(Refusal::Binding)?;
                scope.check_parameters(call, parameters)?;
                scope.parameters(parameters, Some(call))?;
            }
            let receiver = scope.receiver_context(self_parameter)?;
            scope.authored_preconditions(call, receiver)?;
            anchor = Some(call.anchor());
        }
        Target::Frame(call) => {
            scope.operation_entry(call, arguments, &call.receiver().type_id)?;
            anchor = Some(call.anchor());
        }
        Target::Invariant { .. } | Target::Model(_) => return Err(Refusal::Form),
    }
    Ok((scope, anchor))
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

fn capacity() -> Refusal {
    Refusal::Stopped(Stop::Physical(PhysicalStop::Capacity {
        requested: Needed::Unrepresentable,
    }))
}

fn fund(held: &mut StorageLease, bytes: usize) -> Result<(), Refusal> {
    let requested = held
        .bytes()
        .checked_add(filament_exact::length_amount(bytes))
        .ok_or_else(capacity)?;
    held.resize(requested).map_err(Refusal::Stopped)
}

pub(super) fn reserve<T>(
    rows: &mut Vec<T>,
    additional: usize,
    held: &mut StorageLease,
) -> Result<(), Refusal> {
    let needed = rows.len().checked_add(additional).ok_or_else(capacity)?;
    if needed > rows.capacity() {
        let before = held.bytes();
        let old_capacity = rows
            .capacity()
            .checked_mul(std::mem::size_of::<T>())
            .ok_or_else(capacity)?;
        fund(
            held,
            needed
                .checked_mul(std::mem::size_of::<T>())
                .ok_or_else(capacity)?,
        )?;
        if let Err(error) = rows.try_reserve_exact(additional) {
            held.resize(before).map_err(Refusal::Stopped)?;
            return Err(Refusal::Allocation(error));
        }
        release_vector(held, old_capacity)?;
    }
    Ok(())
}

fn release_vector(held: &mut StorageLease, bytes: usize) -> Result<(), Refusal> {
    let remaining = held
        .bytes()
        .checked_sub(filament_exact::length_amount(bytes))
        .ok_or_else(capacity)?;
    held.resize(remaining).map_err(Refusal::Stopped)
}

struct Discard;

impl filament_canonical::Sink for Discard {
    fn write_bytes(&mut self, _: &[u8]) -> Result<(), filament_canonical::Error> {
        Ok(())
    }
}

struct WriterFunding<'a> {
    bounds: &'a Bounds,
    held: StorageLease,
    stopped: Option<Refusal>,
}

impl filament_canonical::Reservation for WriterFunding<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        self.request(filament_canonical::ReservationRequest::Capacity { bytes })
    }

    fn request(
        &mut self,
        request: filament_canonical::ReservationRequest,
    ) -> Result<(), filament_canonical::ReservationDenied> {
        let result = self
            .bounds
            .poll()
            .map_err(Refusal::Stopped)
            .and_then(|()| match request {
                filament_canonical::ReservationRequest::Capacity { bytes } => {
                    fund(&mut self.held, bytes)
                }
                _ => Ok(()),
            });
        result.map_err(|refusal| {
            self.stopped = Some(refusal);
            filament_canonical::ReservationDenied
        })
    }
}

fn canonical(
    value: &impl filament_canonical::Encode,
    sink: &mut impl filament_canonical::Sink,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<u64, Refusal> {
    let mut budget = WriterFunding {
        bounds,
        held: storage.reserve(0).map_err(Refusal::Stopped)?,
        stopped: None,
    };
    filament_canonical::encode_with_reservation(
        sink,
        value,
        filament_canonical::Limits::new(bounds.limits().text_input_bytes),
        &mut budget,
    )
    .map_err(|_| budget.stopped.unwrap_or(Refusal::Form))
}

fn canonical_rows(
    rows: &mut Vec<Value>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), Refusal> {
    let mut held = storage.reserve(0).map_err(Refusal::Stopped)?;
    let mut keyed = Vec::new();
    reserve(&mut keyed, rows.len(), &mut held)?;
    for row in rows.drain(..) {
        let kind = match row["kind"].as_str() {
            Some("effective-range") => 0,
            Some("authored-precondition") => 1,
            Some("state-constraint") => 2,
            _ => return Err(Refusal::Form),
        };
        let locus = &row["locus"];
        let bytes = canonical(locus, &mut Discard, bounds, storage)?;
        let mut key = Vec::new();
        reserve(
            &mut key,
            usize::try_from(bytes)
                .ok()
                .and_then(|bytes| bytes.checked_add(1))
                .ok_or_else(capacity)?,
            &mut held,
        )?;
        key.push(kind);
        canonical(locus, &mut key, bounds, storage)?;
        keyed.push((key, row));
    }
    keyed.sort_unstable_by(|left, right| left.0.cmp(&right.0));
    let mut previous = None;
    for (key, row) in keyed {
        bounds.poll().map_err(Refusal::Stopped)?;
        if previous.as_ref() == Some(&key) {
            if rows.last() != Some(&row) {
                return Err(Refusal::Form);
            }
        } else {
            rows.push(row);
        }
        previous = Some(key);
    }
    Ok(())
}

pub(super) fn merge_contract_scope(
    original: &mut ProofScope,
    callee: ProofScope,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), Refusal> {
    let held = original._storage.as_mut().ok_or(Refusal::EmittedScope)?;
    let other = callee._storage.ok_or(Refusal::EmittedScope)?;
    reserve(&mut original.rows, callee.rows.len(), held)?;
    let released = callee.rows.capacity() * std::mem::size_of::<Value>();
    held.merge(other).map_err(|_| capacity())?;
    original.rows.extend(callee.rows);
    release_vector(held, released)?;
    canonical_rows(&mut original.rows, bounds, storage)
}

pub(super) fn clause_entry(
    term: &CheckedTerm,
) -> Result<(&[CheckedTerm], &CheckedNodeId, &CheckedNodeId), Refusal> {
    let CheckedTerm::Application { arguments, .. } = term else {
        return Err(Refusal::Form);
    };
    let [CheckedTerm::Aggregate { members, .. }, CheckedTerm::Reference { target: anchor }, _] =
        arguments.as_slice()
    else {
        return Err(Refusal::Form);
    };
    let [CheckedTerm::Reference {
        target: self_parameter,
    }, parameters @ ..] = members.as_slice()
    else {
        return Err(Refusal::Form);
    };
    Ok((parameters, anchor, self_parameter))
}

struct Scope<'p, 'b> {
    package: &'p CheckedPackageV2,
    bounds: &'b Bounds,
    storage: &'b StorageBudget,
    ranges: Vec<Value>,
    premises: Vec<Value>,
    held: StorageLease,
}

impl<'p, 'b> Scope<'p, 'b> {
    fn new(
        package: &'p CheckedPackageV2,
        bounds: &'b Bounds,
        storage: &'b StorageBudget,
    ) -> Result<Self, Refusal> {
        Ok(Self {
            package,
            bounds,
            storage,
            ranges: Vec::new(),
            premises: Vec::new(),
            held: storage.reserve(0).map_err(Refusal::Stopped)?,
        })
    }

    fn poll(&self) -> Result<(), Refusal> {
        self.bounds.poll().map_err(Refusal::Stopped)
    }

    fn canonicalize(&mut self) -> Result<(), Refusal> {
        for rows in [&mut self.ranges, &mut self.premises] {
            canonical_rows(rows, self.bounds, self.storage)?;
        }
        self.poll()
    }

    fn finish(mut self, constraint: Option<Value>) -> Result<ProofScope, Refusal> {
        self.canonicalize()?;
        reserve(
            &mut self.ranges,
            self.premises.len() + usize::from(constraint.is_some()),
            &mut self.held,
        )?;
        let premises_capacity = self.premises.capacity() * std::mem::size_of::<Value>();
        self.ranges.extend(self.premises);
        release_vector(&mut self.held, premises_capacity)?;
        self.ranges.extend(constraint);
        fund(
            &mut self.held,
            std::mem::size_of::<ProofScope>() + 2 * std::mem::size_of::<usize>(),
        )?;
        Ok(ProofScope {
            rows: self.ranges,
            _storage: Some(self.held),
        })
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
        let Scope {
            ranges,
            premises,
            held,
            ..
        } = expected;
        reserve(&mut self.ranges, ranges.len(), &mut self.held)?;
        reserve(&mut self.premises, premises.len(), &mut self.held)?;
        let retained_capacity = ranges
            .capacity()
            .checked_add(premises.capacity())
            .and_then(|slots| slots.checked_mul(std::mem::size_of::<Value>()))
            .ok_or_else(capacity)?;
        self.held.merge(held).map_err(|_| capacity())?;
        self.ranges.extend(ranges);
        self.premises.extend(premises);
        release_vector(&mut self.held, retained_capacity)?;
        self.poll()
    }

    fn fund_row(&mut self, node: &CheckedNodeId, extra_text: usize) -> Result<(), Refusal> {
        self.poll()?;
        let bytes = canonical(node, &mut Discard, self.bounds, self.storage)?;
        let text = usize::try_from(bytes)
            .map_err(|_| capacity())?
            .checked_add(extra_text)
            .and_then(|bytes| bytes.checked_add(128))
            .ok_or_else(capacity)?;
        // A scoped JSON row retains keys, values and UTF-8 text from its structural locus.
        // Prepay an entry for each byte that could denote a member or an array slot.
        let layout = std::mem::size_of::<(String, Value)>();
        fund(
            &mut self.held,
            text.checked_mul(layout + 1).ok_or_else(capacity)?,
        )
    }

    fn initial_fields(&mut self, context: &CheckedNodeId) -> Result<(), Refusal> {
        let node = super::read_node(self.package, context, self.bounds)?.ok_or(Refusal::Form)?;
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

    fn operation_entry(
        &mut self,
        call: &OperationBinding<'_>,
        arguments: &fsl_semantics::check::OperationArgumentSites,
        receiver: &CheckedNodeId,
    ) -> Result<(), Refusal> {
        self.fields(call)?;
        if !self.operation_parameters(call, arguments)?
            && !self.historical_operation_parameters(call)?
        {
            // Earlier packages without a parameter occurrence can still prove
            // an operation that needs no effective-range entry at that site.
            for parameter in &call.frame().parameters {
                self.field_at(None, &parameter.view, None, None, |view| {
                    (
                        &view.type_id,
                        view.members
                            .iter()
                            .map(|member| (member.name.as_ref(), member.view.as_ref())),
                    )
                })?;
            }
        }
        self.authored_preconditions(call, receiver)
    }

    /// Recover an original clause-owned binder only when the checked term and
    /// that binder's declaration uniquely name the same operation parameter.
    fn historical_operation_parameters(
        &mut self,
        call: &OperationBinding<'_>,
    ) -> Result<bool, Refusal> {
        let bare = crate::BarePackage::new(self.package);
        let target = bare
            .operation_anchor_ref(call.anchor(), self.bounds, self.storage)
            .map_err(Refusal::Stopped)?
            .ok_or(Refusal::Binding)?;
        let mut selected: Option<&[CheckedTerm]> = None;
        for requirement in self.package.requirement_items() {
            self.poll()?;
            let Some(clause @ CheckedTerm::Application { operation, .. }) =
                self.package.term(&requirement.claim)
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
            let (parameters, anchor, _) = clause_entry(clause)?;
            let owner = bare
                .operation_anchor_ref(anchor, self.bounds, self.storage)
                .map_err(Refusal::Stopped)?;
            if owner != Some(target) {
                continue;
            }
            let parameters = parameters.get(first..).ok_or(Refusal::Binding)?;
            self.check_parameters(call, parameters)?;
            let mut unique = true;
            for parameter in parameters {
                self.poll()?;
                let CheckedTerm::Reference { target } = parameter else {
                    return Err(Refusal::Binding);
                };
                let node =
                    super::read_node(self.package, target, self.bounds)?.ok_or(Refusal::Binding)?;
                let mut declarations = node
                    .occurrences
                    .iter()
                    .filter(|occurrence| occurrence.role == CheckedOccurrenceRole::Expression);
                unique &= declarations.next().is_some() && declarations.next().is_none();
            }
            if !unique {
                continue;
            }
            if selected.is_some_and(|original| original != parameters) {
                return Ok(false);
            }
            selected = Some(parameters);
        }
        let Some(parameters) = selected else {
            return Ok(false);
        };
        self.parameters(parameters, Some(call))?;
        Ok(true)
    }

    fn operation_parameters(
        &mut self,
        call: &OperationBinding<'_>,
        arguments: &fsl_semantics::check::OperationArgumentSites,
    ) -> Result<bool, Refusal> {
        if call.frame().parameters.is_empty() {
            return Ok(true);
        }
        if arguments.is_empty() {
            return Ok(false);
        }
        let bare = crate::BarePackage::new(self.package);
        let (context, operation) = bare
            .operation_anchor_ref(call.anchor(), self.bounds, self.storage)
            .map_err(Refusal::Stopped)?
            .ok_or(Refusal::Binding)?;
        let declaring = bare
            .node_key(context, self.bounds, self.storage)
            .map_err(Refusal::Stopped)?
            .ok_or(Refusal::Binding)?;
        let Some(declarations) = arguments.arguments(&declaring, operation) else {
            return Ok(false);
        };
        if declarations.len() != call.frame().parameters.len() {
            return Err(Refusal::Binding);
        }
        let model_operations = if matches!(
            super::read_node(self.package, context, self.bounds)?
                .and_then(|node| node.owner.as_ref()),
            Some(CheckedNodeOwner::Model { .. })
        ) {
            Some(
                self.package
                    .model_operations_bounded(context, self.bounds, self.storage)
                    .map_err(|error| match error {
                        CheckedOperationReadBoundedError::Stopped(stop) => Refusal::Stopped(stop),
                        _ => Refusal::Binding,
                    })?,
            )
        } else {
            None
        };
        let signature = model_operations
            .as_ref()
            .map(|census| {
                let operation = census
                    .operations()
                    .iter()
                    .find(|candidate| candidate.name() == operation)
                    .ok_or(Refusal::Binding)?;
                if operation.parameters().len() != declarations.len()
                    || operation.result().is_some() != call.frame().result_view.is_some()
                {
                    return Err(Refusal::Binding);
                }
                Ok(operation.parameters())
            })
            .transpose()?;
        for (position, (parameter_key, origin)) in declarations.iter().enumerate() {
            self.poll()?;
            let node_position = super::source_node_position(
                self.package,
                parameter_key,
                self.bounds,
                self.storage,
            )?;
            let node = self
                .package
                .resolved_graph()
                .nodes
                .get(node_position)
                .ok_or(Refusal::Binding)?;
            let parameter = &node.node_id;
            let binder = self
                .package
                .parameter_declaration(parameter)
                .map_err(|_| Refusal::Binding)?;
            if binder.level.parse::<usize>().ok() != position.checked_add(1)
                || signature
                    .is_some_and(|parameters| parameters[position].name() != binder.name.as_ref())
                || !node.occurrences.iter().any(|occurrence| {
                    occurrence.role == CheckedOccurrenceRole::Expression
                        && occurrence.ordinal == origin.ordinal()
                })
            {
                return Err(Refusal::ArgumentOccurrence);
            }
            let mut matching = call.frame().parameters.iter().filter(|mapping| {
                mapping.name == binder.name && mapping.view.type_id == node.semantic_type
            });
            let mapping = matching.next().ok_or(Refusal::Binding)?;
            if matching.next().is_some() {
                return Err(Refusal::Binding);
            }
            self.field_at(
                Some(parameter),
                &mapping.view,
                None,
                Some(origin.ordinal()),
                |view| {
                    (
                        &view.type_id,
                        view.members
                            .iter()
                            .map(|member| (member.name.as_ref(), member.view.as_ref())),
                    )
                },
            )?;
        }
        Ok(true)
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
            let declared =
                super::read_node(self.package, target, self.bounds)?.ok_or(Refusal::Binding)?;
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
            let node = super::read_node(self.package, target, self.bounds)?.ok_or(Refusal::Form)?;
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
                self.field_at(Some(target), &mapping.view, None, None, |view| {
                    (
                        &view.type_id,
                        view.members
                            .iter()
                            .map(|member| (member.name.as_ref(), member.view.as_ref())),
                    )
                })?;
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
        let model = super::read_node(self.package, &receiver.type_id, self.bounds)?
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
            self.field_at(
                Some(declaring),
                &field.view,
                Some(field.name.as_ref()),
                None,
                |view| {
                    (
                        &view.type_id,
                        view.members
                            .iter()
                            .map(|member| (member.name.as_ref(), member.view.as_ref())),
                    )
                },
            )?;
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

    fn field_at<'view, V, Children>(
        &mut self,
        receiver: Option<&CheckedNodeId>,
        view: &'view V,
        prefix: Option<&'view str>,
        ordinal: Option<u64>,
        project: impl Fn(&'view V) -> (&'view CheckedNodeId, Children),
    ) -> Result<(), Refusal>
    where
        Children: DoubleEndedIterator<Item = (&'view str, &'view V)> + ExactSizeIterator,
    {
        enum Task<'item, V> {
            Visit(&'item V, Option<&'item str>),
            Leave(usize),
        }
        let mut scratch = self.storage.reserve(0).map_err(Refusal::Stopped)?;
        let mut pending = Vec::new();
        reserve(&mut pending, 1, &mut scratch)?;
        pending.push(Task::Visit(view, prefix));
        let mut path = Vec::new();
        while let Some(task) = pending.pop() {
            self.poll()?;
            match task {
                Task::Visit(view, field) => {
                    let depth = path.len();
                    if let Some(field) = field {
                        reserve(&mut path, 1, &mut scratch)?;
                        path.push(field);
                    }
                    let (type_id, children) = project(view);
                    if children.len() == 0 {
                        self.range_at(receiver, type_id, &path, ordinal)?;
                        path.truncate(depth);
                    } else {
                        let count = children.len().checked_add(1).ok_or_else(capacity)?;
                        reserve(&mut pending, count, &mut scratch)?;
                        pending.push(Task::Leave(depth));
                        for (name, member) in children.rev() {
                            self.poll()?;
                            pending.push(Task::Visit(member, Some(name)));
                        }
                    }
                }
                Task::Leave(depth) => path.truncate(depth),
            }
        }
        Ok(())
    }

    fn range(
        &mut self,
        declaration: &CheckedNodeId,
        type_id: &CheckedNodeId,
        members: &[&str],
    ) -> Result<(), Refusal> {
        self.range_at(Some(declaration), type_id, members, None)
    }

    fn range_at(
        &mut self,
        declaration: Option<&CheckedNodeId>,
        type_id: &CheckedNodeId,
        members: &[&str],
        ordinal: Option<u64>,
    ) -> Result<(), Refusal> {
        let domain = scalar_domain(self.package, type_id, self.bounds, self.storage)?;
        let range = match &domain {
            Some(ValueType::Int(range)) => range,
            Some(_) | None => return Ok(()),
        };
        self.record_range_at(
            declaration.ok_or(Refusal::ArgumentOccurrence)?,
            members,
            range.lower(),
            range.upper(),
            ordinal,
        )
    }

    fn record_range(
        &mut self,
        declaration: &CheckedNodeId,
        members: &[&str],
        lower: &Integer,
        upper: &Integer,
    ) -> Result<(), Refusal> {
        self.record_range_at(declaration, members, lower, upper, None)
    }

    fn record_range_at(
        &mut self,
        declaration: &CheckedNodeId,
        members: &[&str],
        lower: &Integer,
        upper: &Integer,
        selected_ordinal: Option<u64>,
    ) -> Result<(), Refusal> {
        let owner = &super::read_node(self.package, declaration, self.bounds)?
            .ok_or(Refusal::Form)?
            .owner;
        let role = if self.package.node_kind(declaration)
            == Some(CheckedNodeKind::Value(ValueForm::Parameter))
        {
            CheckedOccurrenceRole::Expression
        } else if selected_ordinal.is_none()
            && !members.is_empty()
            && matches!(owner, Some(CheckedNodeOwner::Model { .. }))
        {
            CheckedOccurrenceRole::Generated
        } else {
            CheckedOccurrenceRole::Declaration
        };
        let mut occurrence = None;
        for row in self.package.source_map() {
            self.poll()?;
            if &row.node_id == declaration
                && row.role == role
                && selected_ordinal.is_none_or(|ordinal| row.ordinal == ordinal)
                && occurrence.replace(row.ordinal).is_some()
            {
                return Err(Refusal::Form);
            }
        }
        let ordinal = occurrence.ok_or(Refusal::Form)?;
        let text = WireLimits::new(self.bounds, self.storage);
        let lower = text.integer_text(lower).map_err(Refusal::Stopped)?;
        let upper = text.integer_text(upper).map_err(Refusal::Stopped)?;
        let member_bytes = members.iter().try_fold(0usize, |total, member| {
            total.checked_add(member.len()).ok_or_else(capacity)
        })?;
        self.fund_row(
            declaration,
            member_bytes
                .checked_add(lower.len())
                .and_then(|bytes| bytes.checked_add(upper.len()))
                .ok_or_else(capacity)?,
        )?;
        reserve(&mut self.ranges, 1, &mut self.held)?;
        let mut locus = json!({"node": declaration, "occurrence": {"role": role.as_wire(), "ordinal": ordinal}});
        if !members.is_empty() {
            locus["members"] = json!(members);
        }
        self.ranges.push(
            json!({"kind": "effective-range", "locus": locus, "lower": lower, "upper": upper}),
        );
        Ok(())
    }

    fn receiver_context(&self, parameter: &CheckedNodeId) -> Result<&'p CheckedNodeId, Refusal> {
        let parameter =
            super::read_node(self.package, parameter, self.bounds)?.ok_or(Refusal::Binding)?;
        let ty = self
            .package
            .term(&parameter.semantic_type)
            .ok_or(Refusal::Binding)?;
        reference_type_target(ty).map_err(|_| Refusal::Binding)
    }

    fn authored_preconditions(
        &mut self,
        call: &OperationBinding<'_>,
        receiver: &CheckedNodeId,
    ) -> Result<(), Refusal> {
        let bare = crate::BarePackage::new(self.package);
        let binding = (&call.frame().context, call.frame().operation.as_ref());
        for row in self.package.requirement_items() {
            self.poll()?;
            if row.occurrence.role != CheckedOccurrenceRole::Claim {
                continue;
            }
            let Some(clause @ CheckedTerm::Application { operation, .. }) =
                self.package.term(&row.claim)
            else {
                continue;
            };
            if !matches!(
                operation.state_clause_kind(),
                Ok(Some(StateClauseKind::Precondition))
            ) {
                continue;
            }
            let (_, declared_anchor, self_parameter) = clause_entry(clause)?;
            let declared = bare
                .operation_anchor_ref(declared_anchor, self.bounds, self.storage)
                .map_err(Refusal::Stopped)?;
            if declared == Some(binding) && self.receiver_context(self_parameter)? == receiver {
                self.fund_row(&row.claim, 0)?;
                reserve(&mut self.premises, 1, &mut self.held)?;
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
            artifact: "deposit.rs",
            artifact_source: "fn deposit() {}",
            contracts: &[],
            kani: None,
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

    #[test]
    #[trace("FSpec-FR-833-AC-27")]
    fn member_scope_vector_growth_releases_replaced_capacity() {
        let width = std::mem::size_of::<u64>();
        let storage = StorageBudget::new(
            filament_exact::StorageClass::Workspace,
            (127 * width) as u64,
        );
        let mut held = storage.reserve(0).unwrap();
        let mut rows = Vec::new();
        for value in 0..64u64 {
            reserve(&mut rows, 1, &mut held).unwrap();
            rows.push(value);
            assert_eq!(storage.live(), (rows.capacity() * width) as u64);
        }
        assert!(matches!(
            reserve(&mut rows, 1, &mut held),
            Err(Refusal::Stopped(_))
        ));
        assert_eq!(storage.live(), (64 * width) as u64);
        drop(rows);
        drop(held);
        assert_eq!(storage.live(), 0);
    }
}
