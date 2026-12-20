// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: source-independent facts of a universal hyper clause.

mod arguments;
mod normal;
mod projection;

pub use projection::BareHyperTerm;

use arguments::{Mode, ProjectionConjunct, ProjectionInputs, View};
use filament_checked::model::temporal::UnaryTemporal;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use filament_checked::model::temporal::BinaryTemporal;
use filament_checked::model::temporal::TemporalProfile;
use filament_contract_model::{
    CheckedLiteralValue, CheckedNodeId, CheckedNodeKind, CheckedOccurrenceRole,
    CheckedOperationInterval, CheckedSemanticNodeV2, CheckedTerm, ValueForm,
};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_semantics::check::{
    PackageAlignSkip, PackageFormulaNode, PackageHyperForm, PackageHyperParameter,
    PackageHyperQuantifier, PackageMatchConjunct,
};
use ix_trace_rs::implements;

use super::{FormulaOperation, FORMULA_VISITS};
use crate::bare_term::{checked_interval, FairnessWork};
use crate::protocol_view::{group_member, reference, text};
use crate::{BareClauseRefusal, BarePackage};

type Nodes<'p> = BTreeMap<&'p CheckedNodeId, &'p CheckedSemanticNodeV2>;
type HyperSubjects = (Vec<String>, BTreeMap<String, Arc<str>>);

/// A selected wrapper and its resolved prefix. The body uses the same
/// claim, model identities and cumulative work as its quantifiers.
struct HyperBody<'p> {
    node: &'p CheckedSemanticNodeV2,
    nodes: Nodes<'p>,
    over: &'p CheckedTerm,
    formula_root: &'p CheckedNodeId,
    profile: TemporalProfile,
    name: String,
    span: fsl_foundation::Span,
    aliases: Vec<String>,
    subject_models: BTreeMap<String, Arc<str>>,
    quantifiers: Vec<PackageHyperQuantifier>,
    declared_parameters: Vec<(String, &'p CheckedNodeId, filament_exact::EffectiveId)>,
}

#[implements("FR-173-AC-2", "FR-940-AC-17")]
fn package_body_is_safety(
    nodes: &[super::subject::FormulaNodeUse<'_>],
    claim: &OccurrenceKey,
) -> Result<bool, BareClauseRefusal> {
    let mut negated = vec![false; nodes.len()];
    for (index, node) in nodes.iter().enumerate() {
        let here = *negated.get(index).ok_or_else(|| malformed(claim))?;
        let closed = matches!(
            node.interval.as_ref(),
            Some(CheckedOperationInterval::Integer { upper: Some(_), .. })
                | Some(CheckedOperationInterval::Timed { .. })
        );
        let (admitted, polarities): (bool, &[bool]) =
            match node.kind().ok_or_else(|| malformed(claim))? {
                // A leaf lists no formula operand: a `holds` node's operand
                // is its state atom, and an aggregate's is its argument.
                FormulaOperation::True
                | FormulaOperation::False
                | FormulaOperation::Holds
                | FormulaOperation::Aggregate => (true, &[]),
                FormulaOperation::And | FormulaOperation::Or => (true, &[here, here]),
                FormulaOperation::Not => (true, &[!here]),
                FormulaOperation::Implies => (true, &[!here, here]),
                FormulaOperation::Always => (!here || closed, &[here]),
                FormulaOperation::Eventually => (here || closed, &[here]),
                FormulaOperation::Once | FormulaOperation::Historically => (true, &[here]),
                FormulaOperation::Until => (here || closed, &[here, here]),
                FormulaOperation::Release => (!here || closed, &[here, here]),
                FormulaOperation::Since | FormulaOperation::Triggered => (true, &[here, here]),
            };
        if !admitted || node.operands.len() != polarities.len() {
            return Ok(false);
        }
        for (operand, polarity) in node.operands.iter().zip(polarities) {
            let Some(slot) = negated.get_mut(*operand) else {
                return Err(malformed(claim));
            };
            *slot = *polarity;
        }
    }
    Ok(true)
}

fn pending(node: &CheckedNodeId, fact: &'static str) -> BareClauseRefusal {
    BareClauseRefusal::Pending {
        fact,
        node: node.clone(),
    }
}

fn members(term: &CheckedTerm) -> Option<&[CheckedTerm]> {
    match term {
        CheckedTerm::Aggregate { members, .. } => Some(members),
        _ => None,
    }
}

fn binding(term: &CheckedTerm) -> Option<(&str, &CheckedTerm)> {
    match term {
        CheckedTerm::Binding {
            name,
            value,
            binder: None,
        } => Some((name.as_ref(), value)),
        _ => None,
    }
}

/// `term`'s literal as an index, read under the caller's bounds and storage
/// owner; a stop is the error.
fn integer(
    term: Option<&CheckedTerm>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<usize>, filament_exact::Stop> {
    let Some(term) = term else {
        return Ok(None);
    };
    Ok(match term.literal_read(bounds, storage)? {
        Some(filament_contract_model::CheckedLiteralRead {
            value: CheckedLiteralValue::Integer(value),
            ..
        }) => value.to_u64().and_then(|value| usize::try_from(value).ok()),
        _ => None,
    })
}

/// Decode FR-488's escaped identifier field, preserving UTF-8 bytes.
fn field(bytes: &[u8], at: &mut usize) -> Option<String> {
    let mut decoded = Vec::new();
    while let Some(&byte) = bytes.get(*at) {
        if byte != b'_' {
            if !byte.is_ascii_alphanumeric() {
                return None;
            }
            decoded.push(byte);
            *at += 1;
        } else {
            match bytes.get(*at + 1)? {
                b'_' => {
                    decoded.push(b'_');
                    *at += 2;
                }
                b's' => break,
                b'x' => {
                    let digit = |byte: u8| match byte {
                        b'0'..=b'9' => Some(byte - b'0'),
                        b'A'..=b'F' => Some(byte - b'A' + 10),
                        _ => None,
                    };
                    decoded.push(digit(*bytes.get(*at + 2)?)? * 16 + digit(*bytes.get(*at + 3)?)?);
                    *at += 4;
                }
                _ => return None,
            }
        }
    }
    String::from_utf8(decoded)
        .ok()
        .filter(|value| !value.is_empty())
}

#[ix_trace_rs::string_edge]
fn slot(name: &str) -> Option<(String, String)> {
    let bytes = name.strip_prefix("slot_s")?.as_bytes();
    let mut at = 0;
    let parameter = field(bytes, &mut at)?;
    if bytes.get(at..at.checked_add(2)?)? != b"_s" {
        return None;
    }
    at += 2;
    let trace = field(bytes, &mut at)?;
    (at == bytes.len()).then_some((parameter, trace))
}

impl BarePackage<'_> {
    #[implements("FR-173-AC-3", "FR-940-AC-16", "FR-940-AC-82")]
    fn hyper_subjects(
        &self,
        claim: &OccurrenceKey,
        node: &CheckedSemanticNodeV2,
        nodes: &Nodes<'_>,
    ) -> Result<HyperSubjects, BareClauseRefusal> {
        let selected_models = self.model_selections();
        let selected_identities: BTreeSet<&str> = selected_models
            .iter()
            .map(|model| model.identity.as_str())
            .collect();
        let mut aliases = Vec::new();
        // Each alias selects one model, even when several aliases share a root.
        let mut subject_models = BTreeMap::new();
        // An alias may repeat an identity, so allocate once per root.
        let mut model_identities: BTreeMap<&CheckedNodeId, Arc<str>> = BTreeMap::new();
        for entry in group_member(&node.body, "subjects")
            .and_then(members)
            .ok_or_else(|| malformed(claim))?
        {
            let (alias, root) = binding(entry).ok_or_else(|| malformed(claim))?;
            let root = reference(root).ok_or_else(|| malformed(claim))?;
            let identity = match model_identities.get(root) {
                Some(identity) => Arc::clone(identity),
                None => {
                    let selected = nodes.get(root).copied().ok_or_else(|| malformed(claim))?;
                    let Some(filament_contract_model::CheckedNodeOwner::ModelRoot { identity }) =
                        &selected.owner
                    else {
                        return Err(malformed(claim));
                    };
                    if !selected_identities.contains(identity.as_ref()) {
                        return Err(malformed(claim));
                    }
                    let identity: Arc<str> = Arc::from(identity.as_ref());
                    model_identities.insert(root, Arc::clone(&identity));
                    identity
                }
            };
            if subject_models.insert(alias.to_owned(), identity).is_some() {
                return Err(malformed(claim));
            }
            aliases.push(alias.to_owned());
        }
        Ok((aliases, subject_models))
    }

    /// Read the temporal profile of a selected hyper clause without building
    /// its package evaluation form.
    #[implements("FR-173-AC-3", "FR-940-AC-16")]
    pub fn hyper_clause_profile(
        &self,
        claim: &OccurrenceKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<TemporalProfile, BareClauseRefusal> {
        let package = self.package();
        let root = crate::resolve_hyper_root(package, claim, bounds, storage)?
            .map_err(|_| malformed(claim))?;
        let wrapper_key = root.body().ok_or_else(|| malformed(claim))?;
        let wrapper = self
            .node_by_key(wrapper_key, bounds, storage)?
            .ok_or_else(|| malformed(claim))?;
        let CheckedTerm::Application { operation, .. } = &wrapper.body else {
            return Err(malformed(claim));
        };
        operation
            .read()
            .ok()
            .and_then(|read| {
                read.laws
                    .iter()
                    .find(|law| law.role == filament_contract_model::LawRole::TemporalProfile)
            })
            .and_then(|law| {
                fsl_semantics::check::temporal_profile_from_identity(&law.definition.identity)
            })
            .ok_or_else(|| malformed(claim))
    }

    /// The HP-4 ordering reason available from the package's checked
    /// quantifier sequence. Other forms remain the responsibility of the
    /// source classifier or the package form reader.
    #[implements("FR-173-AC-5", "FR-940-AC-17")]
    pub fn hyper_clause_hp4_reason(
        &self,
        claim: &OccurrenceKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<filament_checked::model::hyper::HyperUnsupported>, BareClauseRefusal> {
        let package = self.package();
        let root = crate::resolve_hyper_root(package, claim, bounds, storage)?
            .map_err(|_| malformed(claim))?;
        let node = self
            .node_by_key(claim.node(), bounds, storage)?
            .ok_or_else(|| malformed(claim))?;
        let entries = group_member(&node.body, "quantifiers")
            .and_then(members)
            .ok_or_else(|| malformed(claim))?;
        let mut quantifiers = Vec::with_capacity(entries.len());
        for entry in entries {
            let kind = match group_member(entry, "quantifier").and_then(text) {
                Some("exists") => fsl_semantics::check::QuantifierKind::Exists,
                Some("forall") => fsl_semantics::check::QuantifierKind::Forall,
                _ => return Err(malformed(claim)),
            };
            let members = members(entry).ok_or_else(|| malformed(claim))?;
            if members.len() < 3 {
                return Err(malformed(claim));
            }
            quantifiers.push((kind, members.len() > 3));
        }
        let aligned = !group_member(&node.body, "align_skip")
            .and_then(members)
            .ok_or_else(|| malformed(claim))?
            .is_empty();
        let preliminary =
            fsl_semantics::check::classify_package_hyper_facts(&quantifiers, aligned, true);
        if let Some(reason) = fsl_semantics::check::hyper_unsupported_reason(&preliminary) {
            return Ok(Some(reason));
        }
        let wrapper_key = root.body().ok_or_else(|| malformed(claim))?;
        let wrapper = self
            .node_by_key(wrapper_key, bounds, storage)?
            .ok_or_else(|| malformed(claim))?;
        let CheckedTerm::Application { arguments, .. } = &wrapper.body else {
            return Err(malformed(claim));
        };
        let formula_root = arguments
            .get(5)
            .and_then(reference)
            .ok_or_else(|| malformed(claim))?;
        let formula = super::subject::formula_graph_of(package, formula_root)
            .map_err(|_| malformed(claim))?;
        // FR-173: a body under the event-position profile meets every rule
        // that requires the safety fragment.
        let safety = self.hyper_clause_profile(claim, bounds, storage)?
            == TemporalProfile::EventPositionFalseExtension
            || package_body_is_safety(&formula, claim)?;
        Ok(fsl_semantics::check::hyper_unsupported_reason(
            &fsl_semantics::check::classify_package_hyper_facts(&quantifiers, aligned, safety),
        ))
    }

    /// Structural tests without a model can inspect forms with no argument
    /// slots. Production admission uses `hyper_clause_form_with_model`.
    /// Every `holds` span is the selected claim row's declaration region;
    /// expression source-map regions never contribute to the form.
    ///
    /// # Errors
    /// A missing occurrence or inconsistent slot is `MalformedNode`; a
    /// source-checked feature this form does not read is `Pending`.
    #[cfg(feature = "test-support")]
    #[implements("FR-173-AC-3", "FR-940-AC-16", "FR-940-AC-82")]
    pub fn hyper_clause_form(
        &self,
        claim: &OccurrenceKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<PackageHyperForm, BareClauseRefusal> {
        self.read_hyper(
            claim,
            bounds,
            storage,
            Mode::<BareClauseRefusal>::Bare,
            |_, _, _| Ok(()),
        )?
        .form(claim)
    }

    /// Read the same package facts, lending the form's work and storage
    /// allowance to the model input for its exact declaration table check.
    ///
    /// # Errors
    /// Propagates the form reader's refusals and the check's first refusal.
    #[cfg(feature = "test-support")]
    #[implements("FR-173-AC-3", "FR-940-AC-16", "FR-940-AC-82")]
    pub fn hyper_clause_form_with_owner_check<E: From<BareClauseRefusal>>(
        &self,
        claim: &OccurrenceKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
        check: impl FnMut(
            filament_exact::EffectiveId,
            &str,
            &mut dyn FnMut(usize, usize) -> Result<(), BareClauseRefusal>,
        ) -> Result<(), E>,
    ) -> Result<PackageHyperForm, E> {
        self.read_hyper(claim, bounds, storage, Mode::Bare, check)?
            .form(claim)
            .map_err(E::from)
    }

    /// Read the selected claim against its admitted model, including inherited
    /// argument operations. The separate fairness check requires exact ownership.
    /// `model` is the admitted state model with its type environment and
    /// operation table.
    ///
    /// # Errors
    /// Returns the reader's first refusal or `shape` on a failed typed join.
    #[implements("FR-940-AC-84")]
    pub fn hyper_clause_form_with_model<E: From<BareClauseRefusal>>(
        &self,
        claim: &OccurrenceKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
        model: (
            &fsl_semantics::model::state::StateModel,
            &filament_semantic_value::declaration::TypeEnvironment,
            &filament_checked::model::operation::OperationTable,
        ),
        shape: fn() -> E,
        check: impl FnMut(
            filament_exact::EffectiveId,
            &str,
            &mut dyn FnMut(usize, usize) -> Result<(), BareClauseRefusal>,
        ) -> Result<(), E>,
    ) -> Result<PackageHyperForm, E> {
        let (model, types, operations) = model;
        self.read_hyper(
            claim,
            bounds,
            storage,
            Mode::Model {
                model,
                types,
                operations,
                shape,
            },
            check,
        )?
        .form(claim)
        .map_err(E::from)
    }

    #[implements("FR-173-AC-3", "FR-940-AC-16", "FR-940-AC-82", "FR-940-AC-84")]
    #[ix_trace_rs::string_edge]
    fn read_hyper<E: From<BareClauseRefusal>>(
        &self,
        claim: &OccurrenceKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
        mode: Mode<'_, E>,
        mut check: impl FnMut(
            filament_exact::EffectiveId,
            &str,
            &mut dyn FnMut(usize, usize) -> Result<(), BareClauseRefusal>,
        ) -> Result<(), E>,
    ) -> Result<View, E> {
        let package = self.package();
        let root = crate::resolve_hyper_root(package, claim, bounds, storage)
            .map_err(BareClauseRefusal::from)?
            .map_err(|_| malformed(claim))?;
        let node = self
            .node_by_key(claim.node(), bounds, storage)
            .map_err(BareClauseRefusal::from)?
            .ok_or_else(|| malformed(claim))?;
        let row = package
            .claim_names()
            .unwrap_or_default()
            .iter()
            .find(|row| {
                row.declaration == node.node_id
                    && row.occurrence.role == CheckedOccurrenceRole::Claim
                    && row.occurrence.ordinal == claim.origin().ordinal()
            })
            .ok_or_else(|| malformed(claim))?;
        let nodes: Nodes<'_> = package
            .resolved_graph()
            .nodes
            .iter()
            .map(|node| (&node.node_id, node))
            .collect();
        let wrapper_key = root.body().ok_or_else(|| malformed(claim))?;
        let wrapper = self
            .node_by_key(wrapper_key, bounds, storage)
            .map_err(BareClauseRefusal::from)?
            .ok_or_else(|| malformed(claim))?;
        let CheckedTerm::Application { arguments, .. } = &wrapper.body else {
            return Err(malformed(claim).into());
        };
        let profile = self.hyper_clause_profile(claim, bounds, storage)?;
        if !matches!(
            profile,
            TemporalProfile::InfiniteTrace | TemporalProfile::EventPositionFalseExtension
        ) {
            return Err(pending(&node.node_id, "hyper-profile").into());
        }
        let [over, _, _, _, _, formula] = arguments.as_slice() else {
            return Err(malformed(claim).into());
        };
        let formula_root = reference(formula).ok_or_else(|| malformed(claim))?;
        let (aliases, subject_models) = self.hyper_subjects(claim, node, &nodes)?;
        let quantifiers_term =
            group_member(&node.body, "quantifiers").ok_or_else(|| malformed(claim))?;
        let elements = members(quantifiers_term).ok_or_else(|| malformed(claim))?;
        let mut budget = normal::new_budget(&node.node_id, bounds, storage);
        let mut quantifiers = Vec::new();
        for entry in elements {
            let variable = group_member(entry, "variable")
                .and_then(text)
                .ok_or_else(|| malformed(claim))?;
            let alias = group_member(entry, "alias")
                .and_then(text)
                .ok_or_else(|| malformed(claim))?;
            let selected = subject_models.get(alias).ok_or_else(|| malformed(claim))?;
            let kind = match group_member(entry, "quantifier").and_then(text) {
                Some("forall") => fsl_semantics::check::QuantifierKind::Forall,
                Some("exists") => fsl_semantics::check::QuantifierKind::Exists,
                _ => return Err(pending(&node.node_id, "hyper-quantifier-form").into()),
            };
            let tail = members(entry)
                .and_then(|members| members.get(3..))
                .ok_or_else(|| malformed(claim))?;
            let fairness = if tail.is_empty() {
                Vec::new()
            } else {
                let constraints = self.read_fairness_members(
                    &node.node_id,
                    tail,
                    &mut budget,
                    false,
                    |_, document, name, owner, constraint, budget| -> Result<_, E> {
                        budget.charge(1 + selected.len().min(document.len()), 0)?;
                        if document != selected.as_ref() {
                            return Err(malformed(claim).into());
                        }
                        budget.effective(owner)?;
                        check(owner.clone(), name, &mut |work, storage| {
                            budget.charge(work, storage)
                        })?;
                        Ok(constraint)
                    },
                )?;
                normal::fairness_set(constraints, &mut budget)?
            };
            quantifiers.push(PackageHyperQuantifier {
                variable: variable.to_owned(),
                kind,
                alias: alias.to_owned(),
                fairness,
            });
        }
        let parameter_terms = group_member(&node.body, "parameters")
            .and_then(members)
            .ok_or_else(|| malformed(claim))?;
        let mut declared_parameters = Vec::new();
        for entry in parameter_terms {
            let (name, model) = binding(entry).ok_or_else(|| malformed(claim))?;
            let model = reference(model).ok_or_else(|| malformed(claim))?;
            declared_parameters.push((
                name.to_owned(),
                model,
                self.protocol_role_model(model, bounds, storage)
                    .map_err(BareClauseRefusal::from)?,
            ));
        }
        let body = HyperBody {
            declared_parameters,
            node,
            nodes,
            over,
            formula_root,
            profile,
            name: row.name.as_ref().to_owned(),
            span: fsl_foundation::Span {
                start: usize::try_from(row.declaration_region.start)
                    .map_err(|_| malformed(claim))?,
                end: usize::try_from(row.declaration_region.end).map_err(|_| malformed(claim))?,
            },
            aliases,
            subject_models,
            quantifiers,
        };
        self.hyper_body(claim, body, &mut budget, mode)
    }

    #[implements("FR-173-AC-3", "FR-940-AC-16", "FR-940-AC-82", "FR-940-AC-84")]
    #[ix_trace_rs::string_edge]
    fn hyper_body<E: From<BareClauseRefusal>>(
        &self,
        claim: &OccurrenceKey,
        body: HyperBody<'_>,
        budget: &mut normal::Budget<'_>,
        mode: Mode<'_, E>,
    ) -> Result<View, E> {
        let HyperBody {
            node,
            nodes,
            over,
            formula_root,
            profile,
            name,
            span,
            aliases,
            subject_models,
            quantifiers,
            declared_parameters,
        } = body;
        let package = self.package();
        let uses = super::subject::formula_graph_of(package, formula_root)
            .map_err(|_| malformed(claim))?;
        let mut formula = Vec::with_capacity(uses.len());
        let mut atoms = Vec::new();
        let (bounds, owner) = (budget.bounds, budget.owner);
        let graph =
            crate::read::wire_graph(package, bounds, owner).map_err(hyper_key(claim))?;
        let mut reachable = BTreeSet::new();
        let mut work = vec![reference(over).ok_or_else(|| malformed(claim))?];
        for (index, entry) in uses.iter().enumerate() {
            let kind = entry.kind().ok_or_else(|| malformed(claim))?;
            let interval = match &entry.interval {
                None => None,
                Some(interval @ CheckedOperationInterval::Integer { upper: Some(_), .. })
                    if kind.direction().is_some() =>
                {
                    budget.visit()?;
                    Some(
                        checked_interval(interval, budget.bounds, budget.owner)
                            .map_err(BareClauseRefusal::from)?
                            .ok_or_else(|| malformed(claim))?,
                    )
                }
                Some(_) => return Err(pending(entry.node, "hyper-interval").into()),
            };
            let operand = |at| {
                entry
                    .operands
                    .get(at)
                    .copied()
                    .ok_or_else(|| malformed(claim))
            };
            formula.push(match kind {
                FormulaOperation::True => PackageFormulaNode::Constant(true),
                FormulaOperation::False => PackageFormulaNode::Constant(false),
                FormulaOperation::Holds => {
                    let expression = nodes
                        .get(entry.node)
                        .and_then(|node| match &node.body {
                            CheckedTerm::Application { arguments, .. } => {
                                arguments.first().and_then(reference)
                            }
                            _ => None,
                        })
                        .ok_or_else(|| malformed(claim))?;
                    work.push(expression);
                    atoms.push((
                        index,
                        graph
                            .key(expression, bounds, owner)
                            .map_err(hyper_key(claim))?,
                        0,
                    ));
                    PackageFormulaNode::Holds { span }
                }
                FormulaOperation::Not => PackageFormulaNode::Not(operand(0)?),
                FormulaOperation::And => PackageFormulaNode::And(operand(0)?, operand(1)?),
                FormulaOperation::Or => PackageFormulaNode::Or(operand(0)?, operand(1)?),
                FormulaOperation::Implies => PackageFormulaNode::Implies(operand(0)?, operand(1)?),
                FormulaOperation::Always
                | FormulaOperation::Eventually
                | FormulaOperation::Once
                | FormulaOperation::Historically => PackageFormulaNode::Unary {
                    operator: match kind {
                        FormulaOperation::Always => UnaryTemporal::Always,
                        FormulaOperation::Eventually => UnaryTemporal::Eventually,
                        FormulaOperation::Once => UnaryTemporal::Once,
                        FormulaOperation::Historically => UnaryTemporal::Historically,
                        _ => return Err(malformed(claim).into()),
                    },
                    interval,
                    operand: operand(0)?,
                },
                FormulaOperation::Until
                | FormulaOperation::Release
                | FormulaOperation::Since
                | FormulaOperation::Triggered => PackageFormulaNode::Binary {
                    operator: match kind {
                        FormulaOperation::Until => BinaryTemporal::Until,
                        FormulaOperation::Release => BinaryTemporal::Release,
                        FormulaOperation::Since => BinaryTemporal::Since,
                        FormulaOperation::Triggered => BinaryTemporal::Triggered,
                        _ => return Err(malformed(claim).into()),
                    },
                    interval,
                    left: operand(0)?,
                    right: operand(1)?,
                },
                FormulaOperation::Aggregate => {
                    return Err(pending(entry.node, "hyper-aggregate").into())
                }
            });
        }
        let mut slots = BTreeMap::new();
        let mut slots_by_node = BTreeMap::new();
        while let Some(id) = work.pop() {
            if !reachable.insert(id) {
                continue;
            }
            if u64::try_from(reachable.len()).map_or(true, |visits| visits > FORMULA_VISITS) {
                return Err(pending(&node.node_id, "hyper-formula-work").into());
            }
            let found = nodes.get(id).ok_or_else(|| malformed(claim))?;
            if self.package().node_kind(&found.node_id)
                == Some(CheckedNodeKind::Value(ValueForm::Parameter))
            {
                let name = group_member(&found.body, "name")
                    .and_then(text)
                    .ok_or_else(|| malformed(claim))?;
                if name.starts_with("slot_") {
                    let (parameter, trace) = slot(name).ok_or_else(|| malformed(claim))?;
                    let parameter = declared_parameters
                        .iter()
                        .position(|(name, _, _)| *name == parameter)
                        .ok_or_else(|| malformed(claim))?;
                    let trace = quantifiers
                        .iter()
                        .position(|q| q.variable == trace)
                        .ok_or_else(|| malformed(claim))?;
                    let level = integer(group_member(&found.body, "level"), bounds, owner)
                        .map_err(BareClauseRefusal::from)?
                        .ok_or_else(|| malformed(claim))?;
                    if slots
                        .insert(
                            level,
                            fsl_semantics::check::package_atom_slot(trace, parameter),
                        )
                        .is_some()
                    {
                        return Err(malformed(claim).into());
                    }
                    slots_by_node.insert(
                        (*id).clone(),
                        normal::HyperNormalSlot::Ordinary(parameter, trace),
                    );
                    continue;
                }
            }
            work.extend(found.body.reference_targets());
        }
        let atom_slots: Vec<_> = slots
            .into_iter()
            .enumerate()
            .map(|(expected, (level, slot))| {
                if expected == level {
                    Ok(slot)
                } else {
                    Err(malformed(claim))
                }
            })
            .collect::<Result<_, _>>()?;
        for (_, _, count) in &mut atoms {
            *count = atom_slots.len();
        }
        let mut parameters = Vec::new();
        for (index, (name, model_node, object)) in declared_parameters.into_iter().enumerate() {
            let used_aliases: BTreeSet<_> = atom_slots
                .iter()
                .filter(|slot| slot.parameter() == index)
                .map(|slot| quantifiers[slot.trace()].alias.as_str())
                .collect();
            if used_aliases.len() > 1 {
                return Err(malformed(claim).into());
            }
            // FR-940: a parameter no atom slot reads takes the first subject
            // alias whose package declares its type.
            let alias = match used_aliases.first() {
                Some(used) => (*used).to_owned(),
                None => {
                    // A parameter's model node is the declared type (owned by the
                    // model), or the model root itself: both name the package.
                    let Some(
                        filament_contract_model::CheckedNodeOwner::ModelRoot { identity }
                        | filament_contract_model::CheckedNodeOwner::Model { identity, .. },
                    ) = nodes.get(model_node).and_then(|node| node.owner.as_ref())
                    else {
                        return Err(malformed(claim).into());
                    };
                    aliases
                        .iter()
                        .find(|alias| {
                            subject_models
                                .get(alias.as_str())
                                .is_some_and(|model| model.as_ref() == identity.as_ref())
                        })
                        .cloned()
                        .ok_or_else(|| malformed(claim))?
                }
            };
            parameters.push(PackageHyperParameter {
                name,
                alias,
                object,
                populations: Vec::new(),
            });
        }
        // FR-488 "Inputs": the `match` conjuncts in written order, each a
        // reference to its condition node, and the `align skip` operations,
        // each a reference to an operation anchor.
        let mut match_conjuncts = Vec::new();
        let mut projected = Vec::new();
        let mut conjunct_inputs = Vec::new();
        for term in group_member(&node.body, "match")
            .and_then(members)
            .ok_or_else(|| malformed(claim))?
        {
            let root = reference(term).ok_or_else(|| malformed(claim))?;
            let selection = arguments::Selection {
                package: self,
                nodes: &nodes,
                quantifiers: &quantifiers,
                subjects: &subject_models,
                claim,
            };
            let mut binders = Vec::new();
            let (input, reads) = selection.conjunct(root, &mode, budget, |id| {
                binders.push(graph.key(id, bounds, owner).map_err(hyper_key(claim))?);
                Ok(())
            })?;
            conjunct_inputs.push(input);
            let condition = graph
                .key(root, bounds, owner)
                .map_err(hyper_key(claim))?;
            if matches!(mode, Mode::Projection) {
                projected.push(ProjectionConjunct { condition, binders });
            } else {
                match_conjuncts.push(PackageMatchConjunct {
                    condition,
                    binders,
                    slots: reads,
                    normal: Vec::new(),
                });
            }
        }
        let align_skip = self.hyper_align_skip(node, &graph, claim, bounds, owner)?;
        let inputs = normal::Inputs {
            nodes: &nodes,
            graph: &graph,
            kind: &|id| self.package().node_kind(id),
        };
        let conjunct_normals = normal::conjunct_normals(&inputs, &conjunct_inputs, claim, budget)?;
        for (conjunct, normal) in match_conjuncts.iter_mut().zip(conjunct_normals) {
            conjunct.normal = normal;
        }
        let (normal_body, copy_group) = normal::copy_group_with_budget(
            inputs,
            &formula,
            &atoms,
            &slots_by_node,
            &quantifiers,
            &conjunct_inputs,
            claim,
            budget,
        )?;
        if matches!(mode, Mode::Projection) {
            return Ok(View::Projection(ProjectionInputs {
                atoms,
                atom_slots,
                match_conjuncts: projected,
            }));
        }
        budget.charge(1, size_of::<PackageHyperForm>())?;
        Ok(View::Form(Box::new(PackageHyperForm {
            name,
            span,
            occurrence: claim.clone(),
            profile,
            aliases,
            subject_models,
            parameters,
            quantifiers,
            atom_slots,
            formula,
            atoms,
            copy_group,
            normal_body,
            match_conjuncts,
            align_skip,
        })))
    }

    #[implements("FR-940-AC-16")]
    #[ix_trace_rs::string_edge]
    fn hyper_align_skip(
        &self,
        node: &CheckedSemanticNodeV2,
        graph: &crate::wire_id::WireGraph,
        claim: &OccurrenceKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Vec<PackageAlignSkip>, BareClauseRefusal> {
        let mut align_skip = Vec::new();
        for term in group_member(&node.body, "align_skip")
            .and_then(members)
            .ok_or_else(|| malformed(claim))?
        {
            let anchor = reference(term).ok_or_else(|| malformed(claim))?;
            let (context, operation) = self
                .operation_anchor_ref(anchor, bounds, storage)?
                .ok_or_else(|| malformed(claim))?;
            let declaring = self
                .object_declaration_key(context)
                .ok_or_else(|| pending(&node.node_id, "hyper-alignment-operation"))?;
            align_skip.push(PackageAlignSkip {
                operation: filament_checked::model::operation::OperationKey {
                    declaring,
                    operation: crate::exact::identifier(operation, bounds, storage)?
                        .ok_or_else(|| malformed(claim))?,
                },
                anchor: graph.key(anchor, bounds, storage).map_err(hyper_key(claim))?,
            });
        }
        Ok(align_skip)
    }
}

/// Builds the typed refusal for a missing hyper-clause identity.
/// A structural-key failure of the hyper read of `claim`: a stop stays a
/// stop, any other failure is a malformed claim.
pub(super) fn hyper_key(
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> impl Fn(crate::wire_id::WireIdError) -> crate::BareClauseRefusal + '_ {
    move |error| match error {
        crate::wire_id::WireIdError::Stopped(stop) => crate::BareClauseRefusal::Stopped(stop),
        _ => malformed(claim),
    }
}

fn malformed(
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> crate::BareClauseRefusal {
    crate::BareSelectionFailure::from(
        crate::protocol_selection::SlotSelectionFailure::MalformedNode(claim.node().clone()),
    )
    .into()
}
