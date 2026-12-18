// SPDX-License-Identifier: AGPL-3.0-or-later

use std::collections::BTreeSet;

use filament_contract_model::{
    BoundedDomainForm, CheckedMemberTypeReader, CheckedMemberTypeView, CheckedModelFieldReadError,
    CheckedModelRecordFieldsError, CheckedNativeTraversalBudget, CheckedNodeComparisonError,
    CheckedNodeId, CheckedNodeKind, CheckedOccurrence, CheckedTerm, CompositeTypeForm,
    ExactTypeProjectionErrorCode,
};
use filament_exact::{IntegerInterval, ValueType};

use super::{ProjectionResult, Reader, LOCUS};
use crate::export::{EntryValue, EntryValueDomain, EntryValueSlot, ProofInputError};

impl Reader<'_, '_> {
    pub(super) fn domain(
        &mut self,
        type_node: &CheckedNodeId,
        carrier: Option<&CheckedNodeId>,
    ) -> ProjectionResult<(EntryValueDomain, Option<CheckedNodeId>)> {
        self.work(1)?;
        let kind = self
            .package
            .node_kind(type_node)
            .ok_or_else(|| self.unavailable())?;
        if kind == CheckedNodeKind::CompositeType(CompositeTypeForm::Record) {
            self.own(2)?;
            return Ok((other("Composite", type_node), Some(type_node.clone())));
        }
        if carrier.is_none()
            && kind == CheckedNodeKind::BoundedDomain(BoundedDomainForm::IntegerRange)
        {
            // A declaration of Int[min,max] has Integer as its own semantic
            // type. For a field with only a type reference, read the original
            // declaration body. A formal's semantic type link already points
            // to the bounded declaration.
            let declaration = self.node(type_node)?;
            let CheckedTerm::Aggregate { members, .. } = &declaration.body else {
                return Err(self.unavailable());
            };
            for member in members {
                self.work(1)?;
                if let CheckedTerm::Binding { value, .. } = member {
                    if let CheckedTerm::Literal { value, .. } = value.as_ref() {
                        let bytes = value.as_str().map_or(0, str::len);
                        self.work(bytes as u128)?;
                        self.own(bytes)?;
                    }
                }
            }
            let exact = crate::reader_protocol_projection::integer_range_type(declaration)
                .map_err(|_| self.unavailable())?;
            return Ok((self.exact_domain(&exact, type_node)?, None));
        }
        let projection = self.package.project_exact_type(
            carrier.unwrap_or(type_node),
            self.identities,
            self.budget,
        );
        // Recheck the same ledger so it returns the original native stop,
        // including the operation and amount that the Exact projection denied.
        self.work(0)?;
        let project = match projection {
            Ok(project) => project,
            Err(error)
                if matches!(
                    error.code,
                    ExactTypeProjectionErrorCode::UnsupportedExactType
                        | ExactTypeProjectionErrorCode::UnavailableIdentityWitness
                ) && matches!(
                    kind,
                    CheckedNodeKind::CompositeType(
                        CompositeTypeForm::Reference
                            | CompositeTypeForm::Tuple
                            | CompositeTypeForm::Union
                    ) | CheckedNodeKind::ScalarType(_)
                ) =>
            {
                self.own(1)?;
                return Ok((other("checked-type", type_node), None));
            }
            Err(_) => return Err(self.unavailable()),
        };
        Ok((self.exact_domain(project.value_type(), type_node)?, None))
    }

    fn exact_domain(
        &mut self,
        mut exact: &ValueType,
        type_node: &CheckedNodeId,
    ) -> ProjectionResult<EntryValueDomain> {
        let mut collections = Vec::new();
        loop {
            self.work(1)?;
            if let ValueType::Collection(collection) = exact {
                let bound = collection.bound();
                self.own(1)?;
                collections.push((
                    bound.map(|bound| bound.minimum()),
                    bound.map(|bound| bound.maximum()),
                ));
                exact = collection.element();
            } else {
                break;
            }
        }
        let mut domain = match exact {
            ValueType::Boolean => EntryValueDomain::Boolean,
            ValueType::Integer => EntryValueDomain::Integer { bounds: None },
            ValueType::Int(bounds) => {
                self.own(1)?;
                EntryValueDomain::Integer {
                    bounds: Some(bounds.clone()),
                }
            }
            _ => {
                self.own(1)?;
                other("checked-type", type_node)
            }
        };
        for (lower, upper) in collections.into_iter().rev() {
            self.own(1)?;
            domain = EntryValueDomain::Sequence {
                lower,
                upper,
                element: Box::new(domain),
            };
        }
        Ok(domain)
    }

    pub(super) fn member_domain(
        &mut self,
        mut member: CheckedMemberTypeReader<'_>,
    ) -> ProjectionResult<EntryValueDomain> {
        use CheckedMemberTypeView as Kind;
        let mut collections = Vec::new();
        let mut base = loop {
            let kind = member
                .read(
                    &mut CheckedNativeTraversalBudget::new(self.budget, self.cancel),
                    LOCUS,
                )
                .map_err(ProofInputError::Stopped)?;
            match kind {
                Kind::Boolean => break EntryValueDomain::Boolean,
                Kind::Integer => break EntryValueDomain::Integer { bounds: None },
                Kind::IntRange { lower, upper } => {
                    let interval = IntegerInterval::new(lower.into(), upper.into())
                        .map_err(|_| self.unavailable())?;
                    self.own(1)?;
                    break EntryValueDomain::Integer {
                        bounds: Some(interval),
                    };
                }
                Kind::Reference(node)
                | Kind::Record(node)
                | Kind::Tuple(node)
                | Kind::Variant(node) => {
                    self.own(1)?;
                    let label = match kind {
                        Kind::Reference(_) => "Reference",
                        Kind::Record(_) => "Record",
                        Kind::Tuple(_) => "Tuple",
                        _ => "Variant",
                    };
                    break other(label, node);
                }
                Kind::Option(element) => {
                    // The option is opaque to the proof domain, but its checked
                    // element declaration still identifies the carrier.
                    member = element;
                    let node = loop {
                        match member
                            .read(
                                &mut CheckedNativeTraversalBudget::new(self.budget, self.cancel),
                                LOCUS,
                            )
                            .map_err(ProofInputError::Stopped)?
                        {
                            Kind::Option(inner) => member = inner,
                            Kind::Reference(id)
                            | Kind::Record(id)
                            | Kind::Tuple(id)
                            | Kind::Variant(id)
                            | Kind::Quantity(id) => {
                                self.own(1)?;
                                break id;
                            }
                            _ => return Err(self.unavailable()),
                        }
                    };
                    break other("Option", node);
                }
                Kind::Collection {
                    element, bounds, ..
                } => {
                    self.own(1)?;
                    collections.push(
                        bounds.map_or((None, None), |(lower, upper)| (Some(lower), Some(upper))),
                    );
                    member = element;
                }
                _ => return Err(self.unavailable()),
            }
        };
        for (lower, upper) in collections.into_iter().rev() {
            self.own(1)?;
            base = EntryValueDomain::Sequence {
                lower,
                upper,
                element: Box::new(base),
            };
        }
        Ok(base)
    }

    pub(super) fn record_leaves(
        &mut self,
        record: &CheckedNodeId,
        (slot, locus): (&EntryValueSlot, &CheckedOccurrence),
        read: &impl Fn(&[String]) -> bool,
        values: &mut Vec<EntryValue>,
    ) -> ProjectionResult<()> {
        enum Step {
            Enter(CheckedNodeId),
            Visit(String, Leaf),
            Exit(CheckedNodeId),
            Pop,
        }
        let mut path = Vec::new();
        let mut visited = BTreeSet::new();
        let mut steps = vec![Step::Enter(record.clone())];
        while let Some(step) = steps.pop() {
            self.work(1)?;
            match step {
                Step::Enter(record) => {
                    if visited.contains(&record) {
                        continue;
                    }
                    let fields = self.record_fields(&record)?;
                    self.own(fields.len() + 1)?;
                    visited.insert(record.clone());
                    steps.push(Step::Exit(record));
                    steps.extend(
                        fields
                            .into_iter()
                            .rev()
                            .map(|(name, leaf)| Step::Visit(name, leaf)),
                    );
                }
                Step::Visit(name, leaf) => {
                    self.own(1)?;
                    path.push(name);
                    steps.push(Step::Pop);
                    match leaf {
                        Leaf::Integer(bounds) => {
                            self.own(1 + path.len())?;
                            values.push(EntryValue::new(
                                slot.clone(),
                                path.clone(),
                                EntryValueDomain::Integer { bounds },
                                read(&path),
                                self.package.name(),
                                locus.clone(),
                            ));
                        }
                        Leaf::Record(record) => steps.push(Step::Enter(record)),
                    }
                }
                Step::Exit(record) => {
                    visited.remove(&record);
                }
                Step::Pop => {
                    path.pop();
                }
            }
        }
        Ok(())
    }

    fn record_fields(&mut self, record: &CheckedNodeId) -> ProjectionResult<Vec<(String, Leaf)>> {
        use CheckedMemberTypeView as Kind;
        let mut out = Vec::new();
        match self.package.model_record_fields_with_budget(
            record,
            &mut CheckedNativeTraversalBudget::new(self.budget, self.cancel),
            LOCUS,
        ) {
            Ok(fields) => {
                for field in fields.fields() {
                    let Some(member) = field.member_type() else {
                        continue;
                    };
                    let leaf = match member
                        .read(
                            &mut CheckedNativeTraversalBudget::new(self.budget, self.cancel),
                            LOCUS,
                        )
                        .map_err(ProofInputError::Stopped)?
                    {
                        Kind::Integer => Leaf::Integer(None),
                        Kind::IntRange { lower, upper } => Leaf::Integer(Some(
                            IntegerInterval::new(lower.into(), upper.into())
                                .map_err(|_| self.unavailable())?,
                        )),
                        Kind::Record(nested) => Leaf::Record(nested.clone()),
                        _ => continue,
                    };
                    self.own(1)?;
                    out.push((field.name().to_owned(), leaf));
                }
            }
            Err(CheckedModelFieldReadError::Record(
                CheckedModelRecordFieldsError::NotModelRecordType,
            )) => {
                let CheckedTerm::Aggregate { members, .. } = self.term(record)? else {
                    return Err(self.unavailable());
                };
                for member in members {
                    self.work(1)?;
                    let CheckedTerm::Binding { name, value, .. } = member else {
                        return Err(self.unavailable());
                    };
                    let target = super::contract::source_field_type(value)
                        .ok_or_else(|| self.unavailable())?;
                    let (domain, nested) = self.domain(target, None)?;
                    let leaf = match (domain, nested) {
                        (EntryValueDomain::Integer { bounds }, _) => Leaf::Integer(bounds),
                        (_, Some(record)) => Leaf::Record(record),
                        _ => continue,
                    };
                    self.own(1)?;
                    out.push((name.to_string(), leaf));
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
        Ok(out)
    }
}

enum Leaf {
    Integer(Option<IntegerInterval>),
    Record(CheckedNodeId),
}

fn other(type_name: &str, node: &CheckedNodeId) -> EntryValueDomain {
    EntryValueDomain::Other {
        type_name: type_name.to_owned(),
        type_node: node.clone(),
    }
}
