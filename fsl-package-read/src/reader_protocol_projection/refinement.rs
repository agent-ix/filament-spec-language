// SPDX-License-Identifier: AGPL-3.0-or-later
//! Projection of admitted refinement operands and history initial values.

use super::*;
use crate::refinement_view::{RefinementRowRefusal, RefinementViewCode, RefinementViewRefusal};
use crate::BareProtocolPreparationError;
use filament_contract_model::{CheckedLiteralValue, RefinementHistory};
use filament_exact::{IdentityCopyError, OptionValue, ValueFundingRequest};

impl BareWalker<'_> {
    #[ix_trace_rs::string_edge]
    pub(crate) fn refinement_binder<'a>(
        &self,
        body: &'a CheckedTerm,
        caller: &dyn ReaderProvision,
    ) -> Result<(&'a str, usize), RefinementRowRefusal> {
        let malformed = || unsupported("refinement expression binder scope");
        let CheckedTerm::Aggregate { members, .. } = body else {
            return Err(malformed());
        };
        let literal = |key| {
            let member = crate::protocol_view::binding_member_with(members, key, &mut |units| {
                caller.work(units)
            })
            .map_err(|_| caller.stopped())?
            .ok_or_else(malformed)?;
            caller
                .literal_read(member)
                .map_err(|_| caller.stopped())?
                .ok_or_else(malformed)
        };
        let CheckedLiteralValue::Text(name) = literal("name")?.value else {
            return Err(malformed());
        };
        let CheckedLiteralValue::Integer(level) = literal("level")?.value else {
            return Err(malformed());
        };
        let level = caller
            .integer_u64(&level)
            .map_err(|_| caller.stopped())?
            .and_then(|level| usize::try_from(level).ok())
            .ok_or_else(malformed)?;
        Ok((name, level))
    }

    pub(crate) fn refinement_compare_text(
        &self,
        left: &str,
        right: &str,
        caller: &dyn ReaderProvision,
    ) -> Result<std::cmp::Ordering, RefinementRowRefusal> {
        filament_exact::compare_bytes_with_funding(
            left.as_bytes(),
            right.as_bytes(),
            &mut |event| fund(caller, event),
        )
        .map_err(|error| value_failure(error, caller))
    }

    pub(crate) fn project_refinement_inline(
        &self,
        parent: &NodeKey,
        term: &CheckedTerm,
        owner: Origin,
        caller: &dyn ReaderProvision,
    ) -> Result<ReaderProtocolProjection, BareProtocolPreparationError> {
        let read = || {
            let request = self.request_with(parent, "", &[], 0, caller)?;
            let mut projection =
                self.index
                    .project_slot_operand_using(&request, Some(term), Some(caller))?;
            let root = projection.root;
            preparation::locate_with_provision(&mut projection, root, owner, caller)?;
            Ok(projection)
        };
        let result = read().map_err(|error| self.preparation_failure(error, caller));
        preparation_finish(caller, result)
    }

    pub(crate) fn refinement_type(
        &self,
        node: &CheckedNodeId,
        caller: &dyn ReaderProvision,
    ) -> Result<ValueType, RefinementRowRefusal> {
        let mut index = self.index.types();
        index.preparation = Some(caller);
        node_value_type(&index, node).map_err(|error| read_type_error(error, caller))
    }

    #[implements("FR-142-AC-4", "FR-149-AC-11")]
    #[ix_trace_rs::string_edge]
    pub(crate) fn refinement_history_initial(
        &self,
        row: &RefinementHistory,
        caller: &dyn ReaderProvision,
    ) -> Result<(ValueType, Value), RefinementRowRefusal> {
        let mut index = self.index.types();
        index.preparation = Some(caller);
        let declared = declared_value_type(&index, &row.type_id)
            .map_err(|error| read_type_error(error, caller))?;
        if !fsl_semantics::check::history_value_type_is_bounded(&declared) {
            return Err(unsupported("bounded history value type"));
        }
        let mut operand = &row.initial;
        let mut payload = &declared;
        let mut layers = Vec::new();
        let mut expected = &row.type_id;
        let malformed = || unsupported("history initializer");
        let literal = loop {
            caller.work(1).map_err(|_| caller.stopped())?;
            if let Some(literal) = caller.literal_read(operand).map_err(|_| caller.stopped())? {
                if !caller
                    .compare_ids(literal.type_id, expected)
                    .map_err(|_| caller.stopped())?
                    .is_eq()
                {
                    return Err(malformed());
                }
                break literal;
            }
            let CheckedTerm::Reference { target } = operand else {
                return Err(malformed());
            };
            let node = self.index.node(target).ok_or_else(malformed)?;
            if !caller
                .compare_ids(&node.semantic_type, expected)
                .map_err(|_| caller.stopped())?
                .is_eq()
            {
                return Err(malformed());
            }
            if let CheckedTerm::Literal { .. } = &node.body {
                operand = &node.body;
                continue;
            }
            if !has_kind(
                index.admitted,
                node,
                CheckedNodeKind::Value(ValueForm::OptionValue),
            ) {
                return Err(malformed());
            }
            let ValueType::Option(inner) = payload else {
                return Err(malformed());
            };
            let type_node = self.index.node(expected).ok_or_else(malformed)?;
            let CheckedTerm::Aggregate { members, .. } = &type_node.body else {
                return Err(malformed());
            };
            let [CheckedTerm::Reference { target }] = members.as_slice() else {
                return Err(malformed());
            };
            crate::refinement_view::projection::push(caller, &mut layers, inner.as_ref())?;
            payload = inner;
            expected = target;
            operand =
                crate::protocol_view::group_member(&node.body, "value").ok_or_else(malformed)?;
        };
        let mut value = match literal.value {
            CheckedLiteralValue::None => {
                let ValueType::Option(inner) = payload else {
                    return Err(malformed());
                };
                option_value(inner, None, caller)?
            }
            value => caller
                .literal_value(value, literal.type_id, &self.index)
                .map_err(|_| caller.stopped())?
                .ok_or_else(malformed)?,
        };
        for inner in layers.into_iter().rev() {
            value = option_value(inner, Some(value), caller)?;
        }
        let admitted = declared
            .admits_with_funding(&value, &mut |event| fund(caller, event))
            .map_err(|original| value_failure(original, caller))?;
        if !admitted {
            return Err(malformed());
        }
        Ok((declared, value))
    }
}

fn read_type_error(error: TypeError, caller: &dyn ReaderProvision) -> RefinementRowRefusal {
    match error {
        TypeError::Preparation => caller.stopped().into(),
        TypeError::Fault(fault) => {
            BareProtocolPreparationError::from(crate::SlotSelectionFailure::Fault(fault)).into()
        }
        TypeError::Unsupported => unsupported("history value type"),
    }
}

fn unsupported(fact: &'static str) -> RefinementRowRefusal {
    RefinementViewRefusal::new(RefinementViewCode::Expression, fact).into()
}

fn option_value(
    payload_type: &ValueType,
    value: Option<Value>,
    caller: &dyn ReaderProvision,
) -> Result<Value, RefinementRowRefusal> {
    let payload_type = caller
        .copy_type(payload_type)
        .map_err(|_| caller.stopped())?;
    OptionValue::from_admitted_with_funding(payload_type, value, &mut |event| fund(caller, event))
        .map_err(|original| value_failure(original, caller))
}

fn fund(caller: &dyn ReaderProvision, event: ValueFundingRequest) -> Result<(), AdmissionStopped> {
    fsl_foundation::budget::admit_value_funding_request_using(
        event,
        &mut |units| caller.work(usize::try_from(units).map_err(|_| caller.overflow())?),
        &mut |bytes| caller.storage(bytes),
        &mut |bytes| caller.permit_allocation(bytes),
        &mut || caller.overflow(),
    )
}

fn value_failure(
    error: IdentityCopyError<AdmissionStopped>,
    caller: &dyn ReaderProvision,
) -> RefinementRowRefusal {
    use crate::wire_id::WireGraphPreparationError;
    match error {
        IdentityCopyError::Policy(_) => caller.stopped().into(),
        IdentityCopyError::Capacity { .. } => {
            BareProtocolPreparationError::from(WireGraphPreparationError::SizeOverflow).into()
        }
        IdentityCopyError::Allocation { requested } => {
            BareProtocolPreparationError::from(WireGraphPreparationError::Integer(
                filament_exact::IntegerReserveError::Allocation { requested },
            ))
            .into()
        }
    }
}
