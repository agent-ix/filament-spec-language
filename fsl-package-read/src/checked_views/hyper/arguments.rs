// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared FR-488 selection for the model-backed reader and expression projections.

use super::{
    field, group_member, integer, malformed, normal, pending, text, BareClauseRefusal, BarePackage,
    FairnessWork, Nodes, PackageHyperForm, PackageHyperQuantifier, FORMULA_VISITS,
};
use filament_checked::key::DeclarationKey;
use filament_checked::model::hyper::{AtomSlot, StepRead};
use filament_checked::model::operation::OperationTable;
use filament_contract_model::{CheckedNodeId, CheckedNodeKind, SelectedExactIdentity, ValueForm};
use filament_exact::{EffectiveId, NodeKey, ValueType};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_semantics::model::state::StateModel;
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

mod traversal;

pub(super) enum Mode<'a, E> {
    #[cfg(feature = "test-support")]
    Bare,
    Projection,
    Model {
        model: &'a StateModel,
        types: &'a TypeEnvironment,
        operations: &'a OperationTable,
        shape: fn() -> E,
    },
}

pub(super) struct ProjectionConjunct {
    pub(super) condition: NodeKey,
    pub(super) binders: Vec<NodeKey>,
}
pub(super) struct ProjectionInputs {
    pub(super) atoms: Vec<(usize, NodeKey, usize)>,
    pub(super) atom_slots: Vec<AtomSlot>,
    pub(super) match_conjuncts: Vec<ProjectionConjunct>,
}
pub(super) enum View {
    Form(Box<PackageHyperForm>),
    Projection(ProjectionInputs),
}
impl View {
    pub(super) fn form(self, claim: &OccurrenceKey) -> Result<PackageHyperForm, BareClauseRefusal> {
        match self {
            Self::Form(form) => Ok(*form),
            Self::Projection(_) => Err(malformed(claim)),
        }
    }
}

#[derive(Debug, PartialEq)]
enum Label {
    Operation,
    Receiver,
    Argument {
        object: String,
        operation: String,
        parameter: String,
    },
}

/// Only a complete reserved spelling denotes a slot. Other parameters must
/// resolve to in-scope locals in the normal-form walk.
#[implements("FR-940-AC-84")]
#[ix_trace_rs::string_edge]
fn read_name(name: &str) -> Option<(String, Label)> {
    let (prefix, rest) = name.split_once("_s")?;
    let bytes = rest.as_bytes();
    let mut at = 0;
    let trace = field(bytes, &mut at)?;
    let mut next = || {
        if bytes.get(at..at.checked_add(2)?)? != b"_s" {
            return None;
        }
        at += 2;
        field(bytes, &mut at)
    };
    let label = match prefix {
        "op" => Label::Operation,
        "rcv" => Label::Receiver,
        "arg" => Label::Argument {
            object: next()?,
            operation: next()?,
            parameter: next()?,
        },
        _ => return None,
    };
    (at == bytes.len()).then_some((trace, label))
}

pub(super) struct Selection<'a, 'p> {
    pub(super) package: &'a BarePackage<'p>,
    pub(super) nodes: &'a Nodes<'p>,
    pub(super) quantifiers: &'a [PackageHyperQuantifier],
    pub(super) subjects: &'a BTreeMap<String, Arc<str>>,
    pub(super) claim: &'a OccurrenceKey,
}

impl<'a, 'p> Selection<'a, 'p> {
    #[implements("FR-940-AC-84")]
    fn object(
        &self,
        trace: usize,
        object: &str,
        budget: &mut normal::Budget<'_>,
    ) -> Result<(DeclarationKey, EffectiveId), BareClauseRefusal> {
        let bad = || malformed(self.claim);
        let alias = &self.quantifiers[trace].alias;
        budget.charge(
            alias
                .len()
                .saturating_add(1)
                .saturating_mul(self.subjects.len()),
            0,
        )?;
        let document = self.subjects.get(alias).ok_or_else(bad)?;
        let mut found = None;
        for row in self
            .package
            .identities()
            .ok_or_else(bad)?
            .declaration_rows()
        {
            budget.charge(1, 0)?;
            let SelectedExactIdentity::Object(owner) = &row.exact_identity else {
                continue;
            };
            budget.charge(row.selected_document.len().min(document.len()), 0)?;
            if row.selected_document.as_ref() != document.as_ref() {
                continue;
            }
            budget.charge(row.original_identity.len().saturating_mul(3), 0)?;
            if fsl_semantics::model::intake::type_identity_segment(document, &row.original_identity)
                != Some(object)
            {
                continue;
            }
            if found.is_some() {
                return Err(bad());
            }
            budget.effective(owner)?;
            budget.text(document)?;
            budget.text(&row.original_identity)?;
            found = Some((
                DeclarationKey {
                    package: document.to_string(),
                    node: row.original_identity.to_string(),
                },
                owner.clone(),
            ));
        }
        found.ok_or_else(bad)
    }

    #[implements("FR-940-AC-84")]
    fn payload(&self, id: &CheckedNodeId) -> Result<&ValueType, BareClauseRefusal> {
        let Some(ValueType::Option(value)) = self
            .package
            .exact_type_projections()
            .get(id)
            .and_then(|p| p.as_ref().ok())
            .map(|p| p.value_type())
        else {
            return Err(malformed(self.claim));
        };
        Ok(value)
    }

    #[implements("FR-940-AC-84")]
    fn slot<E: From<BareClauseRefusal>>(
        &self,
        id: &CheckedNodeId,
        trace: String,
        label: Label,
        mode: &Mode<'_, E>,
        budget: &mut normal::Budget<'_>,
    ) -> Result<(usize, normal::HyperNormalSlot, Option<StepRead>), E> {
        let bad = || malformed(self.claim);
        let mut known = None;
        for (index, q) in self.quantifiers.iter().enumerate() {
            budget.charge(1 + trace.len().min(q.variable.len()), 0)?;
            if q.variable == trace && known.replace(index).is_some() {
                return Err(bad().into());
            }
        }
        let index = known.ok_or_else(bad)?;
        let (slot, read) = match label {
            Label::Operation => (
                normal::HyperNormalSlot::Ordinary(0, index),
                Some(StepRead::Operation { trace }),
            ),
            Label::Receiver => {
                let ValueType::Reference(object) = self.payload(id)? else {
                    return Err(bad().into());
                };
                budget.effective(object)?;
                (
                    normal::HyperNormalSlot::Ordinary(1, index),
                    Some(StepRead::Receiver {
                        trace,
                        object: object.clone(),
                    }),
                )
            }
            Label::Argument {
                object,
                operation,
                parameter,
            } => {
                let payload = self.payload(id)?;
                let mut current = payload;
                while let ValueType::Option(inner) = current {
                    budget.charge(1, 0)?;
                    current = inner;
                }
                if !filament_checked::model::hyper::decodable_argument(current) {
                    return Err(bad().into());
                }
                let (key, owner) = self.object(index, &object, budget)?;
                let read = match mode {
                    Mode::Projection => None,
                    #[cfg(feature = "test-support")]
                    Mode::Bare => return Err(pending(id, "hyper-model-authority").into()),
                    Mode::Model {
                        model,
                        types,
                        operations,
                        shape,
                    } => {
                        let exact = (budget.bounds, budget.owner);
                        let admitted = fsl_semantics::source::package_argument_read(
                            (model, types, operations),
                            (&key, &owner),
                            trace,
                            &operation,
                            &parameter,
                            payload,
                            &mut |work, storage| budget.charge(work, storage),
                            exact,
                        )?;
                        Some(admitted.ok_or_else(shape)?)
                    }
                };
                (
                    normal::HyperNormalSlot::Argument {
                        trace: index,
                        object,
                        operation,
                        parameter,
                    },
                    read,
                )
            }
        };
        Ok((index, slot, read))
    }

    #[implements("FR-940-AC-16", "FR-940-AC-84")]
    pub(super) fn conjunct<E: From<BareClauseRefusal>>(
        &self,
        root: &'p CheckedNodeId,
        mode: &Mode<'_, E>,
        budget: &mut normal::Budget<'_>,
        mut bind: impl FnMut(&CheckedNodeId) -> Result<(), BareClauseRefusal>,
    ) -> Result<(normal::Conjunct<'p>, Vec<StepRead>), E> {
        let bad = || malformed(self.claim);
        let mut reads = Vec::new();
        let mut seen = BTreeSet::new();
        let mut slots = BTreeMap::new();
        let mut universal = true;
        budget.charge(1, size_of::<&CheckedNodeId>())?;
        let mut work = vec![root];
        while let Some(id) = work.pop() {
            budget.inspect(id)?;
            budget.charge(1, size_of::<&CheckedNodeId>())?;
            if !seen.insert(id) {
                continue;
            }
            if u64::try_from(seen.len()).map_or(true, |visits| visits > FORMULA_VISITS) {
                return Err(pending(root, "hyper-formula-work").into());
            }
            let node = self.nodes.get(id).ok_or_else(bad)?;
            if self.package.package().node_kind(id)
                == Some(CheckedNodeKind::Value(ValueForm::Parameter))
            {
                let name = group_member(&node.body, "name")
                    .and_then(text)
                    .ok_or_else(bad)?;
                budget.charge(name.len(), name.len().saturating_mul(2).saturating_add(32))?;
                if let Some((trace, label)) = read_name(name) {
                    let level = group_member(&node.body, "level");
                    let level = integer(level, budget.bounds, budget.owner)
                        .map_err(BareClauseRefusal::from)?
                        .ok_or_else(bad)?;
                    // S3 assigns each distinct written read its first-use
                    // position before any symmetric operand normalization.
                    if level != slots.len() {
                        return Err(bad().into());
                    }
                    budget.node(id)?;
                    budget.charge(
                        1,
                        size_of::<normal::HyperNormalSlot>()
                            + size_of::<StepRead>()
                            + size_of::<NodeKey>()
                            + size_of::<CheckedNodeId>(),
                    )?;
                    let (index, slot, read) = self.slot(id, trace, label, mode, budget)?;
                    for previous in slots.values() {
                        if same_label(previous, &slot, budget)? {
                            return Err(bad().into());
                        }
                    }
                    bind(id)?;
                    if let Some(read) = read {
                        reads.push(read);
                    }
                    universal &= self.quantifiers[index].kind
                        != fsl_semantics::check::QuantifierKind::Exists;
                    slots.insert(id.clone(), slot);
                    continue;
                }
            }
            traversal::push_children(&node.body, root, &mut work, budget)?;
        }
        Ok((
            normal::Conjunct {
                root,
                slots,
                universal,
            },
            reads,
        ))
    }
}

/// Compare decoded labels, retaining the written type even if two names
/// resolve to the same inherited declaration.
#[implements("FR-940-AC-84")]
fn same_label(
    left: &normal::HyperNormalSlot,
    right: &normal::HyperNormalSlot,
    budget: &mut normal::Budget<'_>,
) -> Result<bool, BareClauseRefusal> {
    use normal::HyperNormalSlot::{Argument, Ordinary};
    budget.charge(1, 0)?;
    match (left, right) {
        (Ordinary(kind, a), Ordinary(other, b)) => Ok(kind == other && a == b),
        (
            Argument {
                trace: a,
                object,
                operation,
                parameter,
            },
            Argument {
                trace: b,
                object: ty,
                operation: op,
                parameter: name,
            },
        ) if a == b => {
            for (x, y) in [(object, ty), (operation, op), (parameter, name)] {
                budget.charge(1 + x.len().min(y.len()), 0)?;
                if x != y {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

#[cfg(test)]
mod tests {
    use super::{read_name, Label};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-940-AC-84")]
    fn argument_slot_decodes_whole_fields_including_noncanonical_escapes() {
        let plain = read_name("arg_sa_sVault_sstep_si");
        assert_eq!(plain, read_name("arg_s_x61_sVault_sstep_si"));
        assert_eq!(
            plain,
            Some((
                "a".into(),
                Label::Argument {
                    object: "Vault".into(),
                    operation: "step".into(),
                    parameter: "i".into()
                }
            ))
        );
        assert_eq!(
            read_name("arg_s_xC3_xA9_sA__B_sop_s__"),
            Some((
                "é".into(),
                Label::Argument {
                    object: "A_B".into(),
                    operation: "op".into(),
                    parameter: "_".into()
                }
            ))
        );
        for name in [
            "arg_s",
            "arg_sa_sVault_sstep_s",
            "arg_sa_sVault_sstep_si_s",
            "arg_sa_sVault_sstep_s_xFF",
            "arg_sa_sVault_sstep_s_x0",
            "arg_sa_sVault_sstep_s_x6a",
        ] {
            assert_eq!(read_name(name), None, "{name}");
        }
    }
}
