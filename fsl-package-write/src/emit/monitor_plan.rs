// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-487 and FR-322-AC-308/309: the tick-monitor plan root and its
//! four state-passing entries on the checked-package/v2 wire.
//!
//! The entries are ordinary checked functions of the unit the producer
//! generated (FSL FR-251 "Transitions"); this writer makes them the plan's
//! declaration-less `function` nodes (their key is FR-322-AC-309's content
//! key), spells the record fields FR-487 names that the source surface
//! cannot, and appends the one `temporal`/`monitor_plan` node that names
//! them with the plan's premises. Nothing is read back here: the node form
//! is read by IR-721.

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use crate::UseEmissionBudget;
use filament_contract_model::CheckedNodePathSegment as Segment;
use filament_contract_model::{
    CheckedNodeKind, CheckedSemanticNodeV2, CheckedTerm, CompositeTypeForm, ScalarTypeForm,
    TemporalForm, ValueForm,
};
use filament_exact::Rational;
use ix_trace_rs::implements;
#[cfg(test)]
use ix_trace_rs::trace;

use super::body_locations::written_kind;
use super::{
    own_evidence, read_index_segments, write_index_segments, CheckedNodeId, CheckedOccurrence,
    CheckedOccurrenceRole, CheckedPackageSidecarsRef, CheckedPackageSourceCorrespondenceRef,
    CheckedPackageV2, CheckedSemanticGraphV2, CheckedSourceMapEntry, Emission, EmitRefusal,
    ForeignNodes, OmittedNode, StructuralIds, GRAPH_V2,
};

/// What the writer needs of one plan.
#[derive(Clone, Debug)]
pub struct MonitorPlanWire<'a> {
    /// The identity of the temporal clause the plan monitors (its checked
    /// node key). The root's `clause` member is bound by this identity, not
    /// by position, so a package with several clauses binds the right one.
    pub clause: &'a filament_exact::NodeKey,
    /// The clause's formula arena.
    pub formula: &'a filament_checked::model::temporal::CheckedFormula,
    /// The counter's name.
    pub counter: &'a str,
    /// `counter_width_bits`.
    pub counter_width_bits: u32,
    /// `max_reading_gap`.
    pub max_reading_gap: u64,
    /// `max_event_rate`, events per tick.
    pub max_event_rate: &'a Rational,
    /// `uncertainty`, in ticks.
    pub uncertainty: &'a Rational,
    /// `buffers`: formula arena index and capacity.
    pub buffers: &'a [(usize, u64)],
    /// The declared name of the `tick_unit` unit.
    pub tick_unit: &'a str,
    /// `activation_capacity`.
    pub activation_capacity: u64,
    /// The declared names of `state`, `inputs`, `scope` and the results
    /// sequence's element record.
    pub state: &'a str,
    /// See [`Self::state`].
    pub inputs: &'a str,
    /// See [`Self::state`].
    pub scope: &'a str,
    /// The declared name of the result record.
    pub result: &'a str,
    /// The entries' declared names: init, on_event, on_watermark, on_gap.
    pub entries: [&'a str; 4],
    /// The records whose fields are renamed, and the renames
    /// `(source spelling, wire spelling)`.
    pub renamed_records: &'a [&'a str],
    /// See [`Self::renamed_records`].
    pub renames: &'a [(&'a str, &'a str)],
}

fn invariant(reason: &'static str) -> EmitRefusal {
    fsl_package_base::EmitRefusal::MonitorPlanInvariant(reason)
}

/// The one node declared as `name`; two declarations of one name refuse
/// rather than bind the first (`missing` names the absent node).
fn declared(
    nodes: &[CheckedSemanticNodeV2],
    name: &str,
    missing: &'static str,
) -> Result<usize, EmitRefusal> {
    let mut found = nodes.iter().enumerate().filter(|(_, node)| {
        node.declaration.as_ref().is_some_and(|declaration| {
            declaration
                .qualified_name
                .iter()
                .map(AsRef::as_ref)
                .eq([name])
        })
    });
    let first = found.next().ok_or_else(|| invariant(missing))?;
    if found.next().is_some() {
        return Err(fsl_package_base::EmitRefusal::MonitorPlanAmbiguous {
            name: name.to_owned(),
        });
    }
    Ok(first.0)
}

fn canonical_rational(value: &Rational) -> String {
    if value.is_integer() {
        value.numerator().to_string()
    } else {
        format!("{}/{}", value.numerator(), value.denominator())
    }
}

/// `id` with every `Name` segment equal to a source spelling replaced.
fn renamed_id(id: &CheckedNodeId, renames: &[(&str, &str)]) -> CheckedNodeId {
    let path = id
        .path
        .iter()
        .map(|segment| match segment {
            Segment::Name(name) => renames
                .iter()
                .find(|(from, _)| *from == name.as_ref())
                .map_or_else(|| segment.clone(), |(_, to)| Segment::Name((*to).into())),
            other => other.clone(),
        })
        .collect();
    CheckedNodeId {
        package: id.package.clone(),
        path,
        ordinal: id.ordinal,
    }
}

fn rename_bindings(body: &mut CheckedTerm, renames: &[(&str, &str)]) {
    if let CheckedTerm::Aggregate { members, .. } = body {
        for member in members.iter_mut() {
            if let CheckedTerm::Binding { name, value, .. } = member {
                if let Some((_, to)) = renames.iter().find(|(from, _)| *from == name.as_ref()) {
                    *member = CheckedTerm::binding(*to, (**value).clone());
                }
            }
        }
    }
}

/// Renames, in every operation member of `root` that names one of
/// `declarations`, the field `renames` maps, from a heap stack so a document
/// nested to any depth uses constant native stack. Returns whether anything
/// changed.
fn rename_member_names(
    root: &mut serde_json::Value,
    declarations: &[serde_json::Value],
    renames: &[(&str, &str)],
) -> bool {
    let mut changed = false;
    let mut pending = vec![root];
    while let Some(value) = pending.pop() {
        match value {
            serde_json::Value::Object(map) => {
                if let Some(member) = map
                    .get_mut("operation")
                    .and_then(|operation| operation.get_mut("member"))
                    .and_then(serde_json::Value::as_object_mut)
                {
                    let owned = member
                        .get("declaration")
                        .is_some_and(|declaration| declarations.contains(declaration));
                    let renamed = member
                        .get("name")
                        .and_then(serde_json::Value::as_str)
                        .and_then(|name| renames.iter().find(|(from, _)| *from == name))
                        .map(|(_, to)| (*to).to_owned());
                    if let (true, Some(to)) = (owned, renamed) {
                        member.insert("name".to_owned(), serde_json::Value::String(to));
                        changed = true;
                    }
                }
                pending.extend(map.values_mut());
            }
            serde_json::Value::Array(items) => pending.extend(items.iter_mut()),
            _ => {}
        }
    }
    changed
}

/// Rename the field of every field projection (`filament.op.record.project`)
/// of a renamed record in `body`. The operation record is read-only in the
/// typed model, so the body goes through its wire form. Returns whether
/// `body` changed.
fn rename_projections(
    body: &mut CheckedTerm,
    renamed_types: &BTreeSet<CheckedNodeId>,
    renames: &[(&str, &str)],
) -> Result<bool, EmitRefusal> {
    let declarations = renamed_types
        .iter()
        .map(|id| serde_json::to_value(id).map_err(|_| invariant("a node id is JSON")))
        .collect::<Result<Vec<_>, _>>()?;
    let mut wire = serde_json::to_value(&*body).map_err(|_| invariant("a body is JSON"))?;
    if !rename_member_names(&mut wire, &declarations, renames) {
        return Ok(false);
    }
    *body =
        serde_json::from_value(wire).map_err(|_| invariant("a renamed body is a checked term"))?;
    Ok(true)
}

/// Replace every reference to a node id, and the node's own id, and its
/// source-map entries, by exact match. The graph is in wire form here, whose
/// operand segments are graph indices, so a re-keyed node changes no other
/// node's id.
fn rekey(
    nodes: &mut [CheckedSemanticNodeV2],
    source_map: &mut [CheckedSourceMapEntry],
    changes: &[(CheckedNodeId, CheckedNodeId)],
) {
    for (old, new) in changes {
        for node in nodes.iter_mut() {
            node.replace_node_id(old, new);
        }
        for entry in source_map.iter_mut() {
            if entry.node_id == *old {
                entry.node_id = new.clone();
            }
        }
    }
}

fn param_targets(
    node: &CheckedSemanticNodeV2,
) -> Result<(Vec<CheckedNodeId>, CheckedNodeId), EmitRefusal> {
    let CheckedTerm::Aggregate { members, .. } = &node.body else {
        return Err(invariant("a function body is an aggregate"));
    };
    let mut parameters = Vec::new();
    let mut root = None;
    for member in members {
        if let CheckedTerm::Binding { name, value, .. } = member {
            match (name.as_ref(), &**value) {
                ("parameters", CheckedTerm::Aggregate { members, .. }) => {
                    for parameter in members {
                        if let CheckedTerm::Reference { target } = parameter {
                            parameters.push(target.clone());
                        }
                    }
                }
                ("body", CheckedTerm::Reference { target }) => root = Some(target.clone()),
                _ => {}
            }
        }
    }
    Ok((
        parameters,
        root.ok_or_else(|| invariant("a function body names its root"))?,
    ))
}

/// FR-322-AC-309: `[function, form, parameter count text, parameter
/// operands, body root]`, ordinal 0, the operands as graph indices on the
/// wire.
pub fn declaration_less_function_id(
    package: &str,
    form: &str,
    parameters: &[u64],
    body: u64,
) -> CheckedNodeId {
    let mut path = vec![
        Segment::Name("function".into()),
        Segment::Name(form.into()),
        Segment::Name(parameters.len().to_string().into()),
    ];
    path.extend(
        parameters
            .iter()
            .map(|parameter| Segment::Index(*parameter)),
    );
    path.push(Segment::Index(body));
    CheckedNodeId {
        package: package.into(),
        path,
        ordinal: 0,
    }
}

/// The formula arena index of each wire formula node, found by walking the
/// clause's formula root against the arena.
fn formula_nodes(
    nodes: &[CheckedSemanticNodeV2],
    clause: &CheckedSemanticNodeV2,
    formula: &filament_checked::model::temporal::CheckedFormula,
) -> Result<Vec<Option<CheckedNodeId>>, EmitRefusal> {
    let CheckedTerm::Application { arguments, .. } = &clause.body else {
        return Err(invariant("the clause body is an application"));
    };
    let Some(CheckedTerm::Reference { target: root }) = arguments.last() else {
        return Err(invariant("the clause names its formula root"));
    };
    let by_id = |id: &CheckedNodeId| nodes.iter().find(|node| node.node_id == *id);
    let arena = formula.nodes();
    let mut out: Vec<Option<CheckedNodeId>> = vec![None; arena.len()];
    let mut stack = vec![(formula.root().index(), root.clone())];
    while let Some((index, wire)) = stack.pop() {
        out[index] = Some(wire.clone());
        let node = by_id(&wire).ok_or_else(|| invariant("a formula node is in the graph"))?;
        let children: Vec<CheckedNodeId> = node
            .body
            .reference_targets()
            .into_iter()
            .filter(|target| {
                by_id(target).is_some_and(|child| {
                    written_kind(child) == Some(CheckedNodeKind::Temporal(TemporalForm::Formula))
                })
            })
            .cloned()
            .collect();
        let operands: Vec<usize> = arena[index]
            .operands()
            .map(|operand| operand.index())
            .collect();
        if children.len() > operands.len() {
            return Err(invariant(
                "a formula node has more wire operands than arena operands",
            ));
        }
        let mut unique = Vec::new();
        for operand in &operands {
            if !unique.contains(operand) {
                unique.push(*operand);
            }
        }
        for (operand, child) in unique.into_iter().zip(children) {
            stack.push((operand, child));
        }
    }
    Ok(out)
}

/// Write the plan root and entries onto the package `base` was emitted as,
/// reading it back through IR first (the writer works on the admitted
/// graph) under the caller's `limits`, and writes the plan package under the
/// caller's `emit` ceiling.
///
/// `retained` is the emission `base` was written from. Every witness row it
/// retained from its acquisition (selected model rows, equality producer and
/// fact rows, temporal binding rows, omissions) is carried onto the returned
/// emission, re-keyed to the nodes this writer renames, so a consumer of the
/// plan root never rebuilds or re-acquires them.
pub fn emit_monitor_plan_over(
    retained: &Emission,
    identity: fsl_semantics::library::LibraryName,
    evidence: &filament_contract_model::CheckedPackageEvidence,
    plan: &MonitorPlanWire<'_>,
    limits: fsl_package_base::V2ReadLimits,
    emit: crate::checked::EmitLimits,
) -> Result<Emission, EmitRefusal> {
    let read = crate::read::read_versioned_checked_package_at(
        fsl_package_base::EmittedPackage::bytes(fsl_package_base::Emission::package(retained)),
        identity,
        fsl_package_base::Emission::artifact_identity(retained).clone(),
        limits,
        evidence,
    )
    .map_err(|failure| {
        use fsl_foundation::diagnostic::StageFailure;
        match failure {
            // The reader's own refusal of the producer's base package
            // (QSL-1822): a typed refusal, not a broken invariant.
            StageFailure::Refused(read) => {
                fsl_package_base::EmitRefusal::MonitorBaseRefused(Box::new(read))
            }
            StageFailure::RefusedWithPayload(read, ()) => {
                fsl_package_base::EmitRefusal::MonitorBaseRefused(read)
            }
            StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, ()) => {
                fsl_package_base::EmitRefusal::OutputLimit(limit)
            }
            StageFailure::Cancelled(cause) => fsl_package_base::EmitRefusal::Cancelled { cause },
            // The reader's own internal fault is a broken invariant.
            StageFailure::Fault(_) => invariant("the base package does not read back"),
        }
    })?;
    let base = read.into_value().admitted;
    super::require_accounting_policy(
        retained.package().name(),
        super::admitted_accounting_policy(&base)?,
        retained.package().accounting_policy(),
    )?;
    let mut emission = emit_monitor_plan(&base, retained, plan, emit)?;
    let mut evidence = evidence.clone();
    for feature in &base.lock().required_features {
        evidence.support_feature(feature.clone());
    }
    fsl_package_base::internal::set_emission_evidence(&mut emission, evidence);
    Ok(emission)
}

/// Write the plan root and entries onto the admitted package `base`.
#[implements("FSpec-FR-322-AC-308", "FSpec-FR-322-AC-309")]
fn emit_monitor_plan(
    base: &CheckedPackageV2,
    retained: &Emission,
    plan: &MonitorPlanWire<'_>,
    limits: crate::checked::EmitLimits,
) -> Result<Emission, EmitRefusal> {
    let cancel = filament_exact::Cancel::new();
    let mut use_budget = UseEmissionBudget::new(limits, &cancel);
    let ids = &StructuralIds::default();
    let mut probe = super::NoopEmitProbe;
    let mut nodes = base.resolved_graph().nodes.clone();
    let mut source_map = base.source_map().to_vec();
    read_index_segments(ids, &mut nodes, &mut source_map, &mut probe)?;
    // The inspection map is read from the structural form, before the
    // graph goes to wire form for the edits. The clause is selected in that
    // form too, by its own identity.
    let inspection = super::inspection_source_map(ids, &source_map, None, None, &mut use_budget)?;
    let clause_id = crate::wire_id::structural_id(plan.clause);
    let mut clauses = nodes
        .iter()
        .enumerate()
        .filter(|(_, node)| node.node_id == clause_id);
    let clause_at = clauses
        .next()
        .map(|(at, _)| at)
        .ok_or_else(|| invariant("the selected temporal clause is in the package"))?;
    if clauses.next().is_some() {
        return Err(fsl_package_base::EmitRefusal::MonitorPlanAmbiguous {
            name: "the selected temporal clause".to_owned(),
        });
    }
    write_index_segments(
        super::IndexSegmentInput {
            ids,
            nodes: &mut nodes,
            source_map: &mut source_map,
            step_rows: &mut [],
            schedulability_rows: &mut [],
            interned_aliases: &std::collections::HashMap::new(),
            foreign: &ForeignNodes::default(),
        },
        &mut probe,
        None,
    )?;
    // The generated nodes belong to the package being compiled, which the
    // selected clause is a node of (a domain package's nodes may come first).
    let package: String = nodes[clause_at].node_id.package.to_string();

    // 1. The record fields FR-487 names that the surface cannot spell.
    let mut all_changes = rename_record_fields(&mut nodes, &mut source_map, plan)?;

    // 2. The entries: declaration-less function nodes keyed by content. A
    // function the entries call stays a named declaration, keyed by its
    // name, so the entry's key carries the entry's own body and not the
    // bodies of the helpers it calls.
    let mut entry_ids = Vec::new();
    let mut changes = Vec::new();
    for name in plan.entries {
        let at = declared(&nodes, name, "an entry is declared")?;
        let (parameters, body) = param_targets(&nodes[at])?;
        let index_of = |id: &CheckedNodeId| -> Result<u64, EmitRefusal> {
            nodes
                .iter()
                .position(|node| node.node_id == *id)
                .map(|at| at as u64)
                .ok_or_else(|| invariant("a parameter or body node is in the graph"))
        };
        let parameters = parameters
            .iter()
            .map(index_of)
            .collect::<Result<Vec<_>, _>>()?;
        let body = index_of(&body)?;
        let new = declaration_less_function_id(
            &package,
            nodes[at].semantic_form.as_ref(),
            &parameters,
            body,
        );
        let old = nodes[at].node_id.clone();
        nodes[at].declaration = None;
        nodes[at].owner = None;
        nodes[at].occurrences = vec![CheckedOccurrence {
            role: CheckedOccurrenceRole::Generated,
            ordinal: 0,
        }];
        for entry in source_map.iter_mut().filter(|entry| entry.node_id == old) {
            entry.role = CheckedOccurrenceRole::Generated;
            entry.ordinal = 0;
        }
        changes.push((old, new.clone()));
        entry_ids.push(new);
    }
    rekey(&mut nodes, &mut source_map, &changes);
    all_changes.extend(changes);

    // 3. The nodes the root names.
    let node_of = |name: &str| -> Result<CheckedNodeId, EmitRefusal> {
        declared(&nodes, name, "a named type is declared").map(|at| nodes[at].node_id.clone())
    };
    let state = node_of(plan.state)?;
    let inputs = node_of(plan.inputs)?;
    let scope = node_of(plan.scope)?;
    let result = node_of(plan.result)?;
    let results = nodes
        .iter()
        .find(|node| {
            written_kind(node) == Some(CheckedNodeKind::CompositeType(CompositeTypeForm::Sequence))
                && node
                    .body
                    .reference_targets()
                    .iter()
                    .any(|target| **target == result)
        })
        .map(|node| node.node_id.clone())
        .ok_or_else(|| invariant("the results sequence is in the graph"))?;
    let scalar = |form: ScalarTypeForm| -> Option<CheckedNodeId> {
        nodes
            .iter()
            .find(|node| written_kind(node) == Some(CheckedNodeKind::ScalarType(form)))
            .map(|node| node.node_id.clone())
    };
    let integer = scalar(ScalarTypeForm::Integer)
        .ok_or_else(|| invariant("the integer type is in the graph"))?;
    let text =
        scalar(ScalarTypeForm::Text).ok_or_else(|| invariant("the text type is in the graph"))?;
    let clause_region = source_map
        .iter()
        .find(|entry| entry.node_id == nodes[clause_at].node_id)
        .map(|entry| entry.regions.clone())
        .ok_or_else(|| invariant("the clause is located"))?;
    let rational = match scalar(ScalarTypeForm::Rational) {
        Some(id) => id,
        None => {
            let id = CheckedNodeId {
                package: package.as_str().into(),
                path: fsl_semantics::value::node_path::builtin_scalar_names(
                    fsl_semantics::check::BuiltinScalar::Rational,
                )
                .into_iter()
                .map(|name| Segment::Name(name.into()))
                .collect(),
                ordinal: 0,
            };
            source_map.push(CheckedSourceMapEntry {
                temporal_intervals: None,
                node_id: id.clone(),
                role: CheckedOccurrenceRole::Generated,
                ordinal: 0,
                regions: clause_region.clone(),
            });
            nodes.push(CheckedSemanticNodeV2 {
                owner_model: None,
                check_mode: None,
                node_id: id.clone(),
                schema_version: GRAPH_V2.into(),
                node_tag: "scalar_type".into(),
                semantic_form: "rational".into(),
                semantic_type: id.clone(),
                dependencies: Vec::new(),
                occurrences: vec![CheckedOccurrence {
                    role: CheckedOccurrenceRole::Generated,
                    ordinal: 0,
                }],
                recursion_group: None,
                declaration: None,
                owner: None,
                body: CheckedTerm::aggregate(Vec::new()),
            });
            id
        }
    };
    let clause = nodes[clause_at].clone();
    if written_kind(&clause) != Some(CheckedNodeKind::Temporal(TemporalForm::TemporalClause)) {
        return Err(invariant("the selected node is a temporal clause"));
    }
    let tick_unit = nodes
        .iter()
        .find(|node| {
            written_kind(node) == Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Unit))
                && node.declaration.as_ref().is_some_and(|d| {
                    d.qualified_name
                        .iter()
                        .map(AsRef::as_ref)
                        .eq([plan.tick_unit])
                })
        })
        .map(|node| node.node_id.clone())
        .ok_or_else(|| invariant("the tick unit is a unit node of the graph"))?;
    let subformulas = formula_nodes(&nodes, &clause, plan.formula)?;

    // 4. The root.
    let mut buffers = Vec::new();
    for (index, capacity) in plan.buffers {
        let subformula = subformulas
            .get(*index)
            .and_then(Clone::clone)
            .ok_or_else(|| invariant("a buffered subformula is a wire formula node"))?;
        buffers.push((subformula, *capacity));
    }
    buffers.sort();
    let buffer_terms: Vec<CheckedTerm> = buffers
        .iter()
        .map(|(subformula, capacity)| {
            CheckedTerm::aggregate(vec![
                CheckedTerm::binding("subformula", CheckedTerm::reference(subformula.clone())),
                CheckedTerm::binding(
                    "capacity",
                    CheckedTerm::literal_integer(integer.clone(), *capacity),
                ),
            ])
        })
        .collect();
    let rate_text = canonical_rational(plan.max_event_rate);
    let uncertainty_text = canonical_rational(plan.uncertainty);
    let reference = |id: &CheckedNodeId| CheckedTerm::reference(id.clone());
    let members = vec![
        CheckedTerm::binding("clause", reference(&clause.node_id)),
        CheckedTerm::binding("state", reference(&state)),
        CheckedTerm::binding("inputs", reference(&inputs)),
        CheckedTerm::binding("scope", reference(&scope)),
        CheckedTerm::binding("results", reference(&results)),
        CheckedTerm::binding("init", reference(&entry_ids[0])),
        CheckedTerm::binding("on_event", reference(&entry_ids[1])),
        CheckedTerm::binding("on_watermark", reference(&entry_ids[2])),
        CheckedTerm::binding(
            "counter_width_bits",
            CheckedTerm::literal_integer(integer.clone(), u64::from(plan.counter_width_bits)),
        ),
        CheckedTerm::binding(
            "max_reading_gap",
            CheckedTerm::literal_integer(integer.clone(), plan.max_reading_gap),
        ),
        CheckedTerm::binding(
            "max_event_rate",
            CheckedTerm::literal_rational(rational.clone(), rate_text.clone()),
        ),
        CheckedTerm::binding("buffers", CheckedTerm::aggregate(buffer_terms)),
        CheckedTerm::binding(
            "counter",
            CheckedTerm::literal_text(text.clone(), plan.counter),
        ),
        CheckedTerm::binding("tick_unit", reference(&tick_unit)),
        CheckedTerm::binding(
            "uncertainty",
            CheckedTerm::literal_rational(rational.clone(), uncertainty_text.clone()),
        ),
        CheckedTerm::binding("on_gap", reference(&entry_ids[3])),
        CheckedTerm::binding(
            "activation_capacity",
            CheckedTerm::literal_integer(integer.clone(), plan.activation_capacity),
        ),
    ];
    let node = |id: &CheckedNodeId| -> Result<Segment, EmitRefusal> {
        nodes
            .iter()
            .position(|candidate| candidate.node_id == *id)
            .map(|at| Segment::Index(at as u64))
            .ok_or_else(|| invariant("a root operand is in the graph"))
    };
    let text_segment = |value: String| Segment::Name(value.into());
    let mut path = vec![
        Segment::Name("temporal".into()),
        Segment::Name("monitor_plan".into()),
    ];
    for id in [
        &clause.node_id,
        &state,
        &inputs,
        &scope,
        &results,
        &entry_ids[0],
        &entry_ids[1],
        &entry_ids[2],
    ] {
        path.push(node(id)?);
    }
    path.push(text_segment(plan.counter_width_bits.to_string()));
    path.push(text_segment(plan.max_reading_gap.to_string()));
    path.push(text_segment(rate_text));
    for (subformula, capacity) in &buffers {
        path.push(node(subformula)?);
        path.push(text_segment(capacity.to_string()));
    }
    path.push(text_segment(plan.counter.to_owned()));
    path.push(node(&tick_unit)?);
    path.push(text_segment(uncertainty_text));
    path.push(node(&entry_ids[3])?);
    path.push(text_segment(plan.activation_capacity.to_string()));
    let mut closure_roots: Vec<&CheckedNodeId> = entry_ids.iter().collect();
    closure_roots.push(&clause.node_id);
    for body_root in call_closure_body_roots(&nodes, &closure_roots)? {
        path.push(node(&body_root)?);
    }
    let root_id = CheckedNodeId {
        package: package.as_str().into(),
        path,
        ordinal: 0,
    };
    let body = CheckedTerm::aggregate(members);
    let mut dependencies: Vec<CheckedNodeId> =
        body.reference_targets().into_iter().cloned().collect();
    dependencies.sort();
    dependencies.dedup();
    source_map.push(CheckedSourceMapEntry {
        temporal_intervals: None,
        node_id: root_id.clone(),
        role: CheckedOccurrenceRole::Generated,
        ordinal: 0,
        regions: clause_region,
    });
    nodes.push(CheckedSemanticNodeV2 {
        owner_model: None,
        check_mode: None,
        node_id: root_id,
        schema_version: GRAPH_V2.into(),
        node_tag: "temporal".into(),
        semantic_form: "monitor_plan".into(),
        semantic_type: state,
        dependencies,
        occurrences: vec![CheckedOccurrence {
            role: CheckedOccurrenceRole::Generated,
            ordinal: 0,
        }],
        recursion_group: None,
        declaration: None,
        owner: None,
        body,
    });
    finish(
        base,
        retained,
        &all_changes,
        PlanGraph {
            nodes,
            source_map,
            inspection_source_map: inspection,
        },
        limits,
        &mut use_budget,
    )
}

fn rename_record_fields(
    nodes: &mut [CheckedSemanticNodeV2],
    source_map: &mut [CheckedSourceMapEntry],
    plan: &MonitorPlanWire<'_>,
) -> Result<Vec<(CheckedNodeId, CheckedNodeId)>, EmitRefusal> {
    let mut renamed_types: BTreeSet<CheckedNodeId> = BTreeSet::new();
    for name in plan.renamed_records {
        let at = declared(nodes, name, "a renamed record is declared")?;
        rename_bindings(&mut nodes[at].body, plan.renames);
        renamed_types.insert(nodes[at].node_id.clone());
    }
    let mut changes = Vec::new();
    for node in nodes.iter_mut() {
        if rename_projections(&mut node.body, &renamed_types, plan.renames)?
            && node.declaration.is_none()
        {
            let new = renamed_id(&node.node_id, plan.renames);
            if new != node.node_id {
                changes.push((node.node_id.clone(), new));
            }
        }
    }
    for node in nodes.iter_mut() {
        if written_kind(node) == Some(CheckedNodeKind::Value(ValueForm::RecordValue))
            && renamed_types.contains(&node.semantic_type)
        {
            rename_bindings(&mut node.body, plan.renames);
            let new = renamed_id(&node.node_id, plan.renames);
            if new != node.node_id {
                changes.push((node.node_id.clone(), new));
            }
        }
    }
    rekey(nodes, source_map, &changes);
    Ok(changes)
}

/// The body-root node of every declared `function` node the `roots` reach
/// through their bodies, directly or through the body of another reached
/// function, once each, in ascending node-id order of the called functions
/// (FSpec FR-487 "call closure"). A reached helper stays a declared node; its
/// body root is what the plan root's key covers.
fn call_closure_body_roots(
    nodes: &[CheckedSemanticNodeV2],
    roots: &[&CheckedNodeId],
) -> Result<Vec<CheckedNodeId>, EmitRefusal> {
    let by_id: std::collections::BTreeMap<&CheckedNodeId, &CheckedSemanticNodeV2> =
        nodes.iter().map(|node| (&node.node_id, node)).collect();
    let mut seen: BTreeSet<&CheckedNodeId> = BTreeSet::new();
    let mut stack: Vec<&CheckedNodeId> = roots.to_vec();
    let mut called: std::collections::BTreeMap<&CheckedNodeId, CheckedNodeId> =
        std::collections::BTreeMap::new();
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        let node = by_id
            .get(id)
            .ok_or_else(|| invariant("a node of the call closure is in the graph"))?;
        if matches!(written_kind(node), Some(CheckedNodeKind::Function(_)))
            && node.declaration.is_some()
        {
            let (_, body) = param_targets(node)?;
            called.insert(&node.node_id, body);
        }
        stack.extend(node.body.reference_targets());
    }
    Ok(called.into_values().collect())
}

/// The witness rows an emission retains, with every node id they hold.
pub(super) struct RetainedRows {
    pub(super) omitted: Vec<OmittedNode>,
    pub(super) selected_operation_member_rows:
        Vec<filament_contract_model::SelectedOperationMemberRow>,
    pub(super) selected_tuple_declaration_rows:
        Vec<filament_contract_model::SelectedTupleDeclarationRow>,
    pub(super) selected_source_unit_rows: Vec<filament_contract_model::SelectedSourceUnitRow>,
    pub(super) selected_model_enum_declaration_rows:
        Vec<filament_contract_model::SelectedModelEnumDeclarationRow>,
    pub(super) selected_model_enum_member_rows:
        Vec<filament_contract_model::SelectedModelEnumMemberRow>,
    pub(super) selected_enum_declaration_rows:
        Vec<filament_contract_model::SelectedEnumDeclarationRow>,
    pub(super) selected_enum_member_rows: Vec<filament_contract_model::SelectedEnumMemberRow>,
    pub(super) selected_source_union_rows: Vec<filament_contract_model::SelectedSourceUnionRow>,
    pub(super) selected_source_record_rows: Vec<super::SelectedSourceRecordRow>,
    pub(super) selected_source_object_rows: Vec<filament_contract_model::SelectedSourceObjectRow>,
    pub(super) source_object_member_facts: Vec<Vec<super::SourceObjectMemberFacts>>,
    pub(super) source_object_operations: Vec<Vec<super::SourceObjectOperationFacts>>,
    pub(super) selected_source_operation_rows:
        Vec<filament_contract_model::SelectedSourceOperationRow>,
    pub(super) selected_source_tuple_rows: Vec<filament_contract_model::SelectedSourceTupleRow>,
    pub(super) selected_model_enum_shape_rows: Vec<super::SelectedModelEnumShapeRow>,
    pub(super) selected_model_union_rows: Vec<filament_contract_model::SelectedModelUnionRow>,
    pub(super) selected_source_collection_rows: Vec<super::SelectedSourceCollectionRow>,
    pub(super) selected_exact_declaration_rows:
        Vec<filament_contract_model::SelectedExactDeclarationRow>,
    pub(super) selected_exact_field_rows: Vec<filament_contract_model::SelectedExactFieldRow>,
    pub(super) equality_producer_identity_rows: Vec<super::EqualityProducerEmissionRow>,
    pub(super) equality_fact_witness_rows: Vec<super::EqualityFactWitnessRow>,
    pub(super) temporal_binding_rows: super::TemporalBindingRows,
    pub(super) temporal_rows: super::TemporalRows,
}

/// Re-keys every node id a retained row holds through `changes`, in order.
/// Each row type is destructured without a rest pattern, so a field added to
/// a row refuses to compile until it is either re-keyed here or named as
/// holding no node id.
struct Rekey<'a>(&'a [(CheckedNodeId, CheckedNodeId)]);

impl Rekey<'_> {
    fn id(&self, id: &mut CheckedNodeId) {
        for (old, new) in self.0 {
            if *id == *old {
                *id = new.clone();
            }
        }
    }

    fn entry(&self, entry: &mut CheckedSourceMapEntry) {
        let CheckedSourceMapEntry {
            node_id,
            role: _,
            ordinal: _,
            regions: _,
            temporal_intervals: _,
        } = entry;
        self.id(node_id);
    }

    fn fact(&self, fact: &mut super::EqualityFactWitness) {
        use super::EqualityFactWitness as F;
        match fact {
            F::OperandType { .. } | F::DimensionDeclaration { .. } | F::TextPlanType { .. } => {}
            F::Unit { quantity_type, .. } => self.id(quantity_type),
            F::DimensionTerm { base_node, .. } => self.id(base_node),
            F::ConversionEdge { target_node, .. } => self.id(target_node),
            F::EnumMember {
                source_declaration_node,
                declaration_node,
                member_node,
                ..
            } => {
                self.id(source_declaration_node);
                self.id(declaration_node);
                self.id(member_node);
            }
        }
    }
}

/// The retained rows of `retained` with every node id they hold re-keyed
/// through `changes` (the writer's renames). No row is written anew.
pub(super) fn carry_rows(
    retained: &Emission,
    changes: &[(CheckedNodeId, CheckedNodeId)],
) -> RetainedRows {
    use filament_contract_model as m;
    let rekey = Rekey(changes);
    let mut omitted = fsl_package_base::Emission::omitted(retained).to_vec();
    for omitted_node in &mut omitted {
        rekey.id(fsl_package_base::internal::omitted_node_id_mut(
            omitted_node,
        ));
        match fsl_package_base::internal::omitted_node_cause_mut(omitted_node) {
            super::OmissionCause::UnsupportedForm { .. }
            | super::OmissionCause::DeclarationOccurrenceMismatch
            | super::OmissionCause::UnlockedOwner
            | super::OmissionCause::NoClauseNode => {}
            super::OmissionCause::NamesAbsentNode(id)
            | super::OmissionCause::NamesOmittedNode(id) => rekey.id(id),
        }
    }
    let mut operation =
        fsl_package_base::Emission::selected_operation_member_rows(retained).to_vec();
    for row in &mut operation {
        let m::SelectedOperationMemberRow {
            anchor,
            selected_document: _,
            declaring_form: _,
            original_model_identity: _,
            original_operation_identity: _,
            selected_operation_identity: _,
        } = row;
        rekey.id(anchor);
    }
    let mut tuples = fsl_package_base::Emission::selected_tuple_declaration_rows(retained).to_vec();
    for row in &mut tuples {
        let m::SelectedTupleDeclarationRow {
            structural_node,
            selected_document: _,
            original_identity: _,
            node_key: _,
        } = row;
        rekey.id(structural_node);
    }
    let mut units = fsl_package_base::Emission::selected_source_unit_rows(retained).to_vec();
    for row in &mut units {
        let m::SelectedSourceUnitRow {
            structural_node,
            source_authority: _,
            source_identity: _,
            qualified_declaration: _,
            unit_id: _,
        } = row;
        rekey.id(structural_node);
    }
    let mut enum_declarations =
        fsl_package_base::Emission::selected_model_enum_declaration_rows(retained).to_vec();
    for row in &mut enum_declarations {
        let m::SelectedModelEnumDeclarationRow {
            structural_node,
            selected_document: _,
            original_identity: _,
            node_key: _,
        } = row;
        rekey.id(structural_node);
    }
    let mut enum_members =
        fsl_package_base::Emission::selected_model_enum_member_rows(retained).to_vec();
    for row in &mut enum_members {
        let m::SelectedModelEnumMemberRow {
            structural_node,
            declaration_node,
            selected_document: _,
            enum_original_identity: _,
            member_original_identity: _,
            case: _,
            member_key: _,
        } = row;
        rekey.id(structural_node);
        rekey.id(declaration_node);
    }
    let mut source_enum_declarations =
        fsl_package_base::Emission::selected_enum_declaration_rows(retained).to_vec();
    for row in &mut source_enum_declarations {
        let m::SelectedEnumDeclarationRow {
            structural_node,
            source_authority: _,
            source_identity: _,
            qualified_declaration: _,
            node_key: _,
            shape: _,
        } = row;
        rekey.id(structural_node);
    }
    let mut source_enum_members =
        fsl_package_base::Emission::selected_enum_member_rows(retained).to_vec();
    for row in &mut source_enum_members {
        let m::SelectedEnumMemberRow {
            structural_node,
            source_authority: _,
            source_identity: _,
            declaration_node,
            declaration_qualified_name: _,
            case: _,
            member_key: _,
            variant: _,
        } = row;
        rekey.id(structural_node);
        rekey.id(declaration_node);
    }
    let mut source_unions =
        fsl_package_base::Emission::selected_source_union_rows(retained).to_vec();
    for row in &mut source_unions {
        let m::SelectedSourceUnionRow {
            structural_node,
            source_authority: _,
            source_identity: _,
            qualified_declaration: _,
            type_handle: _,
            settled_key: _,
            members,
        } = row;
        rekey.id(structural_node);
        for member in members {
            let m::SelectedUnionMemberRow {
                member: _,
                payload_nodes,
                payload: _,
                clock_payload: _,
            } = member;
            for node in payload_nodes {
                rekey.id(node);
            }
        }
    }
    let mut source_records =
        fsl_package_base::Emission::selected_source_record_rows(retained).to_vec();
    for row in &mut source_records {
        let (structural_node, members) =
            fsl_package_base::internal::source_record_node_and_members_mut(row);
        rekey.id(structural_node);
        for member in members {
            let type_node = fsl_package_base::internal::source_record_member_type_node_mut(member);
            if let Some(type_node) = type_node {
                rekey.id(type_node);
            }
        }
    }
    let mut source_objects =
        fsl_package_base::Emission::selected_source_object_rows(retained).to_vec();
    for row in &mut source_objects {
        rekey.id(&mut row.structural_node);
        for node in &mut row.supertypes {
            rekey.id(node);
        }
        for member in row.members.iter_mut().chain(
            row.operations
                .iter_mut()
                .flat_map(|operation| operation.parameters.iter_mut()),
        ) {
            if let Some(node) = member.type_node.as_mut() {
                rekey.id(node);
            }
        }
    }
    let mut source_operations =
        fsl_package_base::Emission::selected_source_operation_rows(retained).to_vec();
    for row in &mut source_operations {
        rekey.id(&mut row.anchor_id);
        rekey.id(&mut row.structural_node);
    }
    let mut source_tuples =
        fsl_package_base::Emission::selected_source_tuple_rows(retained).to_vec();
    for row in &mut source_tuples {
        let m::SelectedSourceTupleRow {
            structural_node,
            source_authority: _,
            source_identity: _,
            qualified_declaration: _,
            type_handle: _,
            positions,
        } = row;
        rekey.id(structural_node);
        for position in positions {
            let m::SelectedTuplePositionRow {
                ordinal: _,
                type_node,
                value_type: _,
                member_type: _,
                collections: _,
            } = position;
            if let Some(type_node) = type_node {
                rekey.id(type_node);
            }
        }
    }
    let mut model_enum_shapes =
        fsl_package_base::Emission::selected_model_enum_shape_rows(retained).to_vec();
    for row in &mut model_enum_shapes {
        let (structural_node, cases) = fsl_package_base::internal::model_enum_shape_nodes_mut(row);
        rekey.id(structural_node);
        for case in cases {
            let structural_node = fsl_package_base::internal::model_enum_shape_case_node_mut(case);
            rekey.id(structural_node);
        }
    }
    let mut model_unions = fsl_package_base::Emission::selected_model_union_rows(retained).to_vec();
    for row in &mut model_unions {
        let filament_contract_model::SelectedModelUnionRow {
            structural_node,
            selected_document: _,
            type_handle: _,
            settled_key: _,
            cases,
        } = row;
        rekey.id(structural_node);
        for case in cases {
            if let filament_contract_model::SelectedModelUnionPayload::Data { node, .. } =
                &mut case.payload
            {
                rekey.id(node);
            }
        }
    }
    let mut source_collections =
        fsl_package_base::Emission::selected_source_collection_rows(retained).to_vec();
    for row in &mut source_collections {
        let (structural_node, base_node, key_node, element_node) =
            fsl_package_base::internal::source_collection_fields_mut(row);
        rekey.id(structural_node);
        rekey.id(base_node);
        rekey.id(element_node);
        if let Some(key_node) = key_node {
            rekey.id(key_node);
        }
    }
    let mut exact_declarations =
        fsl_package_base::Emission::selected_exact_declaration_rows(retained).to_vec();
    for row in &mut exact_declarations {
        let m::SelectedExactDeclarationRow {
            structural_node,
            selected_document: _,
            form: _,
            original_identity: _,
            exact_identity: _,
        } = row;
        rekey.id(structural_node);
    }
    let mut exact_fields = fsl_package_base::Emission::selected_exact_field_rows(retained).to_vec();
    for row in &mut exact_fields {
        let m::SelectedExactFieldRow {
            record_node,
            selected_document: _,
            record_original_identity: _,
            field_original_identity: _,
            member_id: _,
        } = row;
        rekey.id(record_node);
    }
    let mut producers =
        fsl_package_base::Emission::equality_producer_identity_rows(retained).to_vec();
    for row in &mut producers {
        let (checked_node, source_map_entry) =
            fsl_package_base::internal::equality_producer_rekey_parts_mut(row);
        rekey.id(checked_node);
        rekey.entry(source_map_entry);
    }
    let mut facts = fsl_package_base::Emission::equality_fact_witness_rows(retained).to_vec();
    for row in &mut facts {
        let (checked_application, source_map_entry, structural_node, fact) =
            fsl_package_base::internal::equality_fact_rekey_parts_mut(row);
        rekey.id(checked_application);
        rekey.entry(source_map_entry);
        rekey.id(structural_node);
        rekey.fact(fact);
    }
    let mut temporal = fsl_package_base::Emission::temporal_binding_rows(retained).clone();
    let (temporal_rows, temporal_declarations) =
        fsl_package_base::internal::temporal_binding_rows_parts_mut(&mut temporal);
    for (_, row) in temporal_rows {
        let m::TemporalBinding {
            declaration,
            occurrence: _,
            clock_name: _,
            clock: _,
            source_unit: _,
            trace: _,
        } = row;
        rekey.id(declaration);
    }
    // The declaration lookup is re-keyed with the rows, for every rename the
    // writer performs or may perform. Today's renames name record value
    // nodes and the entry functions, never a clause declaration, so this is
    // an invariant of the carry and not a path the current writer reaches.
    for declaration in temporal_declarations {
        rekey.id(&mut declaration.2);
    }
    let mut temporal_rows = fsl_package_base::Emission::temporal_rows(retained).clone();
    let (clauses, bindings) =
        fsl_package_base::internal::temporal_rows_parts_mut(&mut temporal_rows);
    for clause in clauses {
        rekey.id(fsl_package_base::internal::temporal_clause_declaration_mut(
            clause,
        ));
    }
    for row in bindings {
        let m::TemporalBinding {
            declaration,
            occurrence: _,
            clock_name: _,
            clock: _,
            source_unit: _,
            trace: _,
        } = row;
        rekey.id(declaration);
    }
    RetainedRows {
        omitted,
        selected_operation_member_rows: operation,
        selected_tuple_declaration_rows: tuples,
        selected_source_unit_rows: units,
        selected_model_enum_declaration_rows: enum_declarations,
        selected_model_enum_member_rows: enum_members,
        selected_enum_declaration_rows: source_enum_declarations,
        selected_enum_member_rows: source_enum_members,
        selected_source_union_rows: source_unions,
        selected_source_record_rows: source_records,
        selected_source_object_rows: source_objects,
        source_object_member_facts: fsl_package_base::Emission::source_object_member_facts(
            retained,
        )
        .to_vec(),
        source_object_operations: fsl_package_base::Emission::source_object_operations(retained)
            .to_vec(),
        selected_source_operation_rows: source_operations,
        selected_source_tuple_rows: source_tuples,
        selected_model_enum_shape_rows: model_enum_shapes,
        selected_model_union_rows: model_unions,
        selected_source_collection_rows: source_collections,
        selected_exact_declaration_rows: exact_declarations,
        selected_exact_field_rows: exact_fields,
        equality_producer_identity_rows: producers,
        equality_fact_witness_rows: facts,
        temporal_binding_rows: temporal,
        temporal_rows,
    }
}

/// Sets every member's `admitted_name` of each source record row to the
/// binding name the final record node holds at that position, so a binding
/// the writer renamed is named by its final name and not the name the base
/// package gave it. Everything else in the row is left as carried. A row
/// whose node is absent, or whose node's bindings disagree with its members
/// in count, is a writer fault.
fn follow_final_bindings(
    rows: &mut [super::SelectedSourceRecordRow],
    nodes: &[CheckedSemanticNodeV2],
) -> Result<(), EmitRefusal> {
    for row in rows {
        let (structural_node, row_members) =
            fsl_package_base::internal::source_record_node_and_members_mut(row);
        let node = nodes
            .iter()
            .find(|node| node.node_id == *structural_node)
            .ok_or_else(|| invariant("a source record row names a node of the package"))?;
        let CheckedTerm::Aggregate { members, .. } = &node.body else {
            return Err(invariant("a source record node's body is an aggregate"));
        };
        let names: Vec<&str> = members
            .iter()
            .filter_map(|member| match member {
                CheckedTerm::Binding { name, .. } => Some(name.as_ref()),
                _ => None,
            })
            .collect();
        if names.len() != row_members.len() || names.len() != members.len() {
            return Err(invariant("a source record node binds each row member"));
        }
        for (member, name) in row_members.iter_mut().zip(names) {
            *fsl_package_base::internal::source_record_member_admitted_name_mut(member) =
                name.into();
        }
    }
    Ok(())
}

/// Sets every position's `type_node` of each source tuple row to the node the
/// final tuple node references at that ordinal, so a position the writer
/// re-pointed is named by its final node and not the one the base package
/// gave it. Everything else in the row is left as carried. A row whose node
/// is absent, or whose node's references disagree with its positions in
/// count or form, is a writer fault.
pub(super) fn follow_final_positions(
    rows: &mut [filament_contract_model::SelectedSourceTupleRow],
    nodes: &[CheckedSemanticNodeV2],
) -> Result<(), EmitRefusal> {
    let by_id: BTreeMap<&CheckedNodeId, &CheckedSemanticNodeV2> =
        nodes.iter().map(|node| (&node.node_id, node)).collect();
    for row in rows {
        let node = by_id
            .get(&row.structural_node)
            .ok_or_else(|| invariant("a source tuple row names a node of the package"))?;
        let CheckedTerm::Aggregate { members, .. } = &node.body else {
            return Err(invariant("a source tuple node's body is an aggregate"));
        };
        let targets: Vec<&CheckedNodeId> = members
            .iter()
            .filter_map(|member| match member {
                CheckedTerm::Reference { target } => Some(target),
                _ => None,
            })
            .collect();
        if targets.len() != row.positions.len() || targets.len() != members.len() {
            return Err(invariant(
                "a source tuple node references each row position",
            ));
        }
        for (position, target) in row.positions.iter_mut().zip(targets) {
            position.type_node = Some(target.clone());
        }
    }
    Ok(())
}

/// Sets each collection row's `element_node` (and a map row's `key_node`) to
/// the node the final collection node references, and requires a bounded collection's domain node to be
/// typed by that collection node, so a re-pointed element or bound is named
/// by its final node. A row whose nodes are absent or malformed is a writer
/// fault.
pub(super) fn follow_final_collections(
    rows: &mut [super::SelectedSourceCollectionRow],
    nodes: &[CheckedSemanticNodeV2],
) -> Result<(), EmitRefusal> {
    let by_id: BTreeMap<&CheckedNodeId, &CheckedSemanticNodeV2> =
        nodes.iter().map(|node| (&node.node_id, node)).collect();
    let find = |id: &CheckedNodeId| {
        by_id
            .get(id)
            .copied()
            .ok_or_else(|| invariant("a collection row names a node of the package"))
    };
    for row in rows {
        let (structural_node, base_node, key_node, element_node) =
            fsl_package_base::internal::source_collection_fields_mut(row);
        let base = find(base_node)?;
        let CheckedTerm::Aggregate { members, .. } = &base.body else {
            return Err(invariant("a collection node's body is an aggregate"));
        };
        match (key_node.as_ref(), members.as_slice()) {
            (None, [CheckedTerm::Reference { target }]) => *element_node = target.clone(),
            (Some(_), [key, value]) => {
                let (Some(key), Some(value)) = (
                    binding_reference(key, "key"),
                    binding_reference(value, "value"),
                ) else {
                    return Err(invariant("a map node binds its key then its value"));
                };
                *key_node = Some(key.clone());
                *element_node = value.clone();
            }
            _ => return Err(invariant("a collection node references its element")),
        }
        if structural_node != base_node && find(structural_node)?.semantic_type != *base_node {
            return Err(invariant("a bounded collection is typed by its collection"));
        }
    }
    Ok(())
}

// The shared tail: index the graph, encode and wrap the bytes.
#[cfg(test)]
thread_local! {
    /// The typed nodes, with document-held operand indices, of the last plan
    /// root this thread wrote. An [`Emission`] does not retain its typed nodes,
    /// and IR refuses some writer fixtures' bytes, so tests read them here.
    pub(super) static WRITTEN_NODES: std::cell::RefCell<Vec<CheckedSemanticNodeV2>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// The rewritten graph and both source-map views passed to the final writer.
pub(super) struct PlanGraph {
    pub nodes: Vec<CheckedSemanticNodeV2>,
    pub source_map: Vec<CheckedSourceMapEntry>,
    pub inspection_source_map: fsl_foundation::source::provenance::PackageSourceMap,
}

#[implements("FSpec-FR-322-AC-309")]
pub(super) fn finish(
    base: &CheckedPackageV2,
    retained: &Emission,
    changes: &[(CheckedNodeId, CheckedNodeId)],
    graph: PlanGraph,
    limits: crate::checked::EmitLimits,
    use_budget: &mut UseEmissionBudget,
) -> Result<Emission, EmitRefusal> {
    let PlanGraph {
        mut nodes,
        mut source_map,
        inspection_source_map,
    } = graph;
    let lock = base.lock().clone();
    super::order_dependencies(&mut nodes, invariant)?;
    let (requirement_rows, path_condition_frames, renumbered, synthetics) =
        super::value_validity_requirements::carry_rows(base, &mut nodes, &mut source_map)?;
    let operand_rows = super::write_operand_slots(&mut nodes, limits)?;
    let semantic_graph = CheckedSemanticGraphV2 {
        graph_version: base.graph().graph_version().into(),
        nodes,
        operand_rows,
    };
    let capability_report = base.capability_report().to_vec();
    let diagnostics = base.diagnostics().clone();
    let operation_effects = base.operation_effects().map(|rows| {
        rows.map(|row| filament_contract_model::CheckedOperationEffectRow {
            document: row.document().into(),
            declaring: row.declaring().clone(),
            operation: row.operation().into(),
            effect: row.effect().clone(),
            provenance: row.provenance().clone(),
        })
        .collect::<Vec<_>>()
    });
    let rekey = Rekey(changes);
    let mut checked_term_data = base
        .checked_term_data()
        .map(|data| use_budget.copy_term_data(data))
        .transpose()?;
    if let Some(data) = &mut checked_term_data {
        super::replace_term_data_node(data, changes, Some(&mut *use_budget))?;
        super::value_validity_requirements::ordinals::relabel_term_data_with_budget(
            &renumbered,
            &synthetics,
            data,
            use_budget,
        )?;
    }
    let operation_bodies = base.operation_body_rows().map(|rows| {
        let mut rows = rows.to_vec();
        for row in &mut rows {
            rekey.id(&mut row.declaring);
            if let filament_contract_model::OperationBody::Function { node } = &mut row.body {
                rekey.id(node);
            }
        }
        // The rows are written in key order, which a rename can change.
        rows.sort_by(|left, right| {
            left.document
                .as_bytes()
                .cmp(right.document.as_bytes())
                .then_with(|| left.declaring.cmp(&right.declaring))
                .then_with(|| left.operation.as_bytes().cmp(right.operation.as_bytes()))
        });
        rows
    });
    let correlation_rows = match base.protocol_correlation_provenance() {
        filament_contract_model::ProtocolCorrelationProvenance::Complete(table) => {
            let mut rows = table
                .groups()
                .flat_map(|group| group.clauses().iter().cloned())
                .collect::<Vec<_>>();
            for row in &mut rows {
                rekey.id(&mut row.control);
            }
            rows.sort_by(|left, right| {
                (&left.control, left.occurrence.ordinal, left.source_ordinal).cmp(&(
                    &right.control,
                    right.occurrence.ordinal,
                    right.source_ordinal,
                ))
            });
            Some(rows)
        }
        filament_contract_model::ProtocolCorrelationProvenance::Unavailable(_) => None,
    };
    let mut protocol_requirements = super::protocol_requirements::carried_rows(base, use_budget)?;
    if let Some(rows) = &mut protocol_requirements {
        super::protocol_requirements::rekey(rows, changes, use_budget)?;
    }
    let accounting_policy = super::admitted_accounting_policy(base)?;
    let encode = match accounting_policy {
        fsl_foundation::budget::AccountingPolicy::V1 => {
            filament_contract_model::encode_checked_package_v2_with_protocol_requirement_occurrences
        }
        fsl_foundation::budget::AccountingPolicy::V2 => {
            filament_contract_model::encode_checked_package_v3_with_protocol_requirement_occurrences
        }
    };
    let package = fsl_package_base::internal::emitted_package(
        base.name(),
        &lock,
        accounting_policy,
        |name| {
            encode(
                name,
                &lock,
                &semantic_graph,
                CheckedPackageSourceCorrespondenceRef {
                    source_map: &source_map,
                    refinement_step_rows: base.refinement_step_rows(),
                },
                CheckedPackageSidecarsRef {
                    checked_term_data: checked_term_data.as_ref(),
                    temporal_bindings: base.temporal_bindings(),
                    temporal_clause_names: base.temporal_clause_names(),
                    claim_names: base.claim_names(),
                    operation_effects: operation_effects.as_deref(),
                    schedulability_claims: None,
                    operation_bodies: operation_bodies.as_deref(),
                },
                (!requirement_rows.is_empty()).then_some(requirement_rows.as_slice()),
                correlation_rows.as_deref(),
                (!path_condition_frames.is_empty()).then_some(path_condition_frames.as_slice()),
                None,
                protocol_requirements.as_deref(),
                &capability_report,
                &diagnostics,
                fsl_package_base::internal::canonical_limits(limits),
            )
            .map_err(fsl_package_base::EmitRefusal::from)
        },
    )?;
    let retained_nodes = super::retained_nodes(&semantic_graph);
    let mut probe = super::NoopEmitProbe;
    let nodes = super::document_nodes(semantic_graph, &mut probe)?;
    #[cfg(test)]
    WRITTEN_NODES.with(|written| *written.borrow_mut() = nodes.clone());
    let mut rows = carry_rows(retained, changes);
    super::value_validity_requirements::ordinals::relabel_equality_rows(
        &mut rows.equality_producer_identity_rows,
        &mut rows.equality_fact_witness_rows,
        &renumbered,
        &synthetics,
        &source_map,
    );
    follow_final_bindings(&mut rows.selected_source_record_rows, &nodes)?;
    follow_final_positions(&mut rows.selected_source_tuple_rows, &nodes)?;
    follow_final_collections(&mut rows.selected_source_collection_rows, &nodes)?;
    refresh_equality_membership(&mut rows.equality_fact_witness_rows, &nodes);
    let selected_rows: fsl_package_base::internal::SelectedEmissionRows = (
        rows.selected_operation_member_rows,
        rows.selected_tuple_declaration_rows,
        rows.selected_source_unit_rows,
        rows.selected_model_enum_declaration_rows,
        rows.selected_model_enum_member_rows,
        rows.selected_enum_declaration_rows,
        rows.selected_enum_member_rows,
        rows.selected_source_union_rows,
        rows.selected_source_record_rows,
        rows.selected_source_object_rows,
        rows.source_object_member_facts,
        rows.source_object_operations,
        rows.selected_source_operation_rows,
        rows.selected_source_tuple_rows,
        rows.selected_model_enum_shape_rows,
        rows.selected_model_union_rows,
        rows.selected_source_collection_rows,
        rows.selected_exact_declaration_rows,
        rows.selected_exact_field_rows,
    );
    let parts = fsl_package_base::internal::EmissionParts::new(
        package,
        fsl_package_base::Emission::artifact_identity(retained).clone(),
        rows.omitted,
        own_evidence(&lock),
        capability_report,
        Arc::new(inspection_source_map),
    )
    .selected_rows(selected_rows)
    .identity_row_selection(super::IdentityRowSelection::default())
    .equality_rows(
        rows.equality_producer_identity_rows,
        rows.equality_fact_witness_rows,
    )
    .retained_nodes(retained_nodes)
    .temporal_rows(rows.temporal_binding_rows, rows.temporal_rows);
    Ok(super::identity_rows::with_identity_row_selection(
        fsl_package_base::internal::emission(parts),
        &nodes,
    ))
}

/// Carry the original package-local/emitted filter onto final rows. This is
/// only a materialization hint: IR still validates every returned native row.
pub(super) fn refresh_equality_membership(
    rows: &mut [super::EqualityFactWitnessRow],
    nodes: &[CheckedSemanticNodeV2],
) {
    for row in rows {
        let selected = row.checked_application().package == row.structural_node().package
            && nodes
                .iter()
                .any(|node| node.node_id == *row.structural_node());
        fsl_package_base::internal::set_equality_fact_selected_for_emission(row, selected);
    }
}

/// The node a `binding` term named `name` references, or `None` for any other
/// term.
fn binding_reference<'t>(term: &'t CheckedTerm, name: &str) -> Option<&'t CheckedNodeId> {
    let CheckedTerm::Binding {
        name: found, value, ..
    } = term
    else {
        return None;
    };
    match (found.as_ref() == name, value.as_ref()) {
        (true, CheckedTerm::Reference { target }) => Some(target),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_contract_model::{
        read_checked_package, CheckedBodyLocationOrigin, CheckedDeclaration,
        CheckedPackageDispatchResult, CheckedPackageRefusalCause, CheckedPackageRefusalCode,
    };

    /// The production final writer rekeys body origins with all four entries,
    /// keeping helper rows and checker coordinates intact. Scalar bodies let
    /// the strict reader check this independently of record-value traversal.
    #[trace("FSpec-FR-322-AC-309")]
    #[test]
    fn final_writer_rekeys_four_entry_body_origins_and_refuses_a_stale_origin() {
        let (_, checked) = super::super::tests::package_from_text(
            "function init using v(x: Integer): Integer pure { x + 1 }\n\
             function on_event using v(x: Integer): Integer pure { x + 2 }\n\
             function on_watermark using v(x: Integer): Integer pure { x + 3 }\n\
             function on_gap using v(x: Integer): Integer pure { x + 4 }\n\
             function helper using v(x: Integer): Integer pure { x + 5 }\n",
        );
        let limits = crate::checked::EmitLimits::new(1 << 20);
        let retained = super::super::emit(&checked, &crate::EmitRequest::new(limits))
            .expect("scalar functions emit");
        let read_limits = fsl_package_base::V2ReadLimits::fixture().for_ir();
        let base = match read_checked_package(
            retained.package().bytes(),
            read_limits,
            retained.evidence(),
        ) {
            CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("the authentic scalar base must read: {other:?}"),
        };
        let mut nodes = base.resolved_graph().nodes.clone();
        let mut source_map = base.source_map().to_vec();
        let mut changes = Vec::new();
        for name in ["init", "on_event", "on_watermark", "on_gap"] {
            let at = declared(&nodes, name, "a scalar entry is declared").unwrap();
            let (parameters, body) = param_targets(&nodes[at]).unwrap();
            let position = |id: &CheckedNodeId| -> u64 {
                u64::try_from(nodes.iter().position(|node| node.node_id == *id).unwrap()).unwrap()
            };
            let parameters: Vec<_> = parameters.iter().map(position).collect();
            let new = declaration_less_function_id(
                base.name(),
                &nodes[at].semantic_form,
                &parameters,
                position(&body),
            );
            let old = nodes[at].node_id.clone();
            assert_ne!(old, new);
            nodes[at].declaration = None;
            nodes[at].owner = None;
            nodes[at].occurrences = vec![CheckedOccurrence {
                role: CheckedOccurrenceRole::Generated,
                ordinal: 0,
            }];
            for entry in source_map.iter_mut().filter(|entry| entry.node_id == old) {
                entry.role = CheckedOccurrenceRole::Generated;
                entry.ordinal = 0;
            }
            changes.push((old, new));
        }
        rekey(&mut nodes, &mut source_map, &changes);
        let final_emission = finish(
            &base,
            &retained,
            &changes,
            PlanGraph {
                nodes,
                source_map,
                inspection_source_map: retained.source_map().clone(),
            },
            limits,
            &mut UseEmissionBudget::new(limits, &filament_exact::Cancel::new()),
        )
        .expect("the actual final writer emits rekeyed scalar functions");
        let final_package = match read_checked_package(
            final_emission.package().bytes(),
            read_limits,
            final_emission.evidence(),
        ) {
            CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("the final writer's body origins must read: {other:?}"),
        };
        let before = base.checked_term_data().expect("authentic body locations");
        let after = final_package
            .checked_term_data()
            .expect("retained body locations");
        assert_eq!(before.body_locations.len(), after.body_locations.len());
        let mut seen = [false; 4];
        let mut helper_seen = false;
        let mut stale_origin = None;
        for (row_index, (before, after)) in before
            .body_locations
            .iter()
            .zip(&after.body_locations)
            .enumerate()
        {
            let mut expected = before.clone();
            let CheckedBodyLocationOrigin::FunctionBody { function, name, .. } =
                &mut expected.location.origin;
            if let Some(at) = changes.iter().position(|(old, _)| old == function) {
                if stale_origin.is_none() {
                    stale_origin = Some((row_index, function.clone()));
                }
                *function = changes[at].1.clone();
                seen[at] = true;
            } else if name.as_ref() == "helper" {
                helper_seen = true;
            }
            assert_eq!(*after, expected, "only entry origin identities change");
            assert_eq!(after.application, before.application);
        }
        assert_eq!(seen, [true; 4]);
        assert!(helper_seen, "the declared helper retains genuine body rows");
        let (row_index, old_function) = stale_origin.expect("a rekeyed origin to corrupt");
        let mut stale: serde_json::Value =
            serde_json::from_slice(final_emission.package().bytes()).unwrap();
        stale["checked_term_data"]["body_locations"][row_index]["location"]["origin"]["function"] =
            serde_json::to_value(old_function).unwrap();
        let stale_bytes = serde_json::to_vec(&stale).unwrap();
        let refusal =
            match read_checked_package(&stale_bytes, read_limits, final_emission.evidence()) {
                CheckedPackageDispatchResult::Refused(refusal) => refusal,
                other => panic!("the stale function origin must be refused: {other:?}"),
            };
        assert_eq!(
            refusal.code,
            CheckedPackageRefusalCode::InvalidPackage,
            "{refusal:?}"
        );
        assert_eq!(
            refusal.cause,
            Some(CheckedPackageRefusalCause::InvalidValue),
            "{refusal:?}"
        );
        let expected_path =
            format!("/checked_term_data/body_locations/{row_index}/location/origin/function");
        assert_eq!(
            refusal
                .loci
                .first()
                .and_then(|locus| locus.path.as_ref())
                .map(|path| path.as_str()),
            Some(expected_path.as_str()),
            "{refusal:?}"
        );
    }

    /// The base package of `text`, read strictly, and the final writer's
    /// package after the four monitor entries are rekeyed, read strictly.
    struct Rekeyed {
        base: filament_contract_model::CheckedPackageV2,
        final_package: filament_contract_model::CheckedPackageV2,
        final_bytes: Vec<u8>,
        evidence: filament_contract_model::CheckedPackageEvidence,
        changes: Vec<(CheckedNodeId, CheckedNodeId)>,
    }

    fn rekeyed_final(text: &str) -> Rekeyed {
        rekeyed_final_with_policy(text, fsl_foundation::budget::AccountingPolicy::V1)
    }

    fn rekeyed_final_with_policy(
        text: &str,
        policy: fsl_foundation::budget::AccountingPolicy,
    ) -> Rekeyed {
        let (_, checked) = super::super::tests::package_from_text(text);
        let limits = crate::checked::EmitLimits::new(1 << 20);
        let retained = super::super::emit(
            &checked,
            &crate::EmitRequest::new(limits).accounting_policy(policy),
        )
        .expect("scalar functions emit");
        let read_limits = fsl_package_base::V2ReadLimits::fixture().for_ir();
        let base = match CheckedPackageV2::read_versioned(
            retained.package().bytes(),
            read_limits,
            retained.evidence(),
        ) {
            filament_contract_model::CheckedPackageV2ReadResult::Admitted(package) => package,
            other => panic!("the scalar base must read: {other:?}"),
        };
        let mut nodes = base.resolved_graph().nodes.clone();
        let mut source_map = base.source_map().to_vec();
        let mut changes = Vec::new();
        for name in ["init", "on_event", "on_watermark", "on_gap"] {
            let at = declared(&nodes, name, "a scalar entry is declared").unwrap();
            let (parameters, body) = param_targets(&nodes[at]).unwrap();
            let position = |id: &CheckedNodeId| -> u64 {
                u64::try_from(nodes.iter().position(|node| node.node_id == *id).unwrap()).unwrap()
            };
            let parameters: Vec<_> = parameters.iter().map(position).collect();
            let new = declaration_less_function_id(
                base.name(),
                &nodes[at].semantic_form,
                &parameters,
                position(&body),
            );
            let old = nodes[at].node_id.clone();
            nodes[at].declaration = None;
            nodes[at].owner = None;
            nodes[at].occurrences = vec![CheckedOccurrence {
                role: CheckedOccurrenceRole::Generated,
                ordinal: 0,
            }];
            for entry in source_map.iter_mut().filter(|entry| entry.node_id == old) {
                entry.role = CheckedOccurrenceRole::Generated;
                entry.ordinal = 0;
            }
            changes.push((old, new));
        }
        rekey(&mut nodes, &mut source_map, &changes);
        let final_emission = finish(
            &base,
            &retained,
            &changes,
            PlanGraph {
                nodes,
                source_map,
                inspection_source_map: retained.source_map().clone(),
            },
            limits,
            &mut UseEmissionBudget::new(limits, &filament_exact::Cancel::new()),
        )
        .expect("the final writer emits rekeyed scalar functions");
        let final_package = match CheckedPackageV2::read_versioned(
            final_emission.package().bytes(),
            read_limits,
            final_emission.evidence(),
        ) {
            filament_contract_model::CheckedPackageV2ReadResult::Admitted(package) => package,
            other => panic!("the final writer's value-validity rows must read: {other:?}"),
        };
        Rekeyed {
            base: *base,
            final_package: *final_package,
            final_bytes: final_emission.package().bytes().to_vec(),
            evidence: final_emission.evidence().clone(),
            changes,
        }
    }

    #[trace("FSpec-FR-322-AC-309", "FSpec-FR-322-AC-684")]
    #[test]
    fn accounting_policy_survives_monitor_entry_rekey() {
        let policy = fsl_foundation::budget::AccountingPolicy::V2;
        let changed = rekeyed_final_with_policy(
            "function init using v(x: Integer): Integer pure { x + 1 }\n\
             function on_event using v(x: Integer): Integer pure { x + 2 }\n\
             function on_watermark using v(x: Integer): Integer pure { x + 3 }\n\
             function on_gap using v(x: Integer): Integer pure { x + 4 }\n",
            policy,
        );
        assert!(changed.changes.iter().all(|(old, new)| old != new));
        assert_eq!(changed.base.lock(), changed.final_package.lock());
        assert_eq!(
            changed.final_package.contract_version(),
            "filament.checked-package/v3"
        );
        assert_eq!(changed.final_package.accounting_policy(), policy.identity());
    }

    /// The guards from the outermost to frame `at`, as (guard, holds, region of
    /// the use the frame's occurrence names). A guard's occurrence is the walk's
    /// next one, so it follows the final owner order, and the region it names
    /// is what stays the same across a rekey.
    fn frame_chain(
        frames: &[filament_contract_model::PathConditionFrame],
        source_map: &[filament_contract_model::CheckedSourceMapEntry],
        at: Option<filament_contract_model::PathConditionFrameId>,
    ) -> Vec<(CheckedNodeId, bool, (u64, u64))> {
        let mut chain = Vec::new();
        let mut at = at;
        while let Some(id) = at {
            let frame = &frames[id.0];
            let used: Vec<_> = source_map
                .iter()
                .filter(|entry| {
                    entry.node_id == frame.guard
                        && entry.role == CheckedOccurrenceRole::Expression
                        && entry.ordinal == frame.occurrence
                })
                .collect();
            assert_eq!(
                used.len(),
                1,
                "a frame's occurrence is a source-map entry of its guard"
            );
            let region = &used[0].regions[0];
            chain.push((frame.guard.clone(), frame.holds, (region.start, region.end)));
            at = frame.parent;
        }
        chain.reverse();
        chain
    }

    /// `id` with the terminal frame its identity path cites replaced by `frame`.
    fn cited(
        id: &CheckedNodeId,
        frame: Option<filament_contract_model::PathConditionFrameId>,
    ) -> CheckedNodeId {
        let mut id = id.clone();
        let Some(frame) = frame else {
            return id;
        };
        let mut segments = id.path.iter_mut();
        let cited = segments
            .by_ref()
            .find(|segment| {
                matches!(segment, filament_contract_model::CheckedNodePathSegment::Name(name) if name.as_ref() == "path_condition")
            })
            .and_then(|_| segments.next())
            .expect("a guarded record's identity path cites its frame");
        *cited = filament_contract_model::CheckedNodePathSegment::Name(frame.0.to_string().into());
        id
    }

    impl Rekeyed {
        /// Asserts that the final rows are the base rows with each rekeyed
        /// entry renamed in every id a row holds, that `renamed` records are
        /// owned by a rekeyed entry, and that each record node keeps its
        /// `generated` source-map entry. Returns the final records.
        fn assert_rows_follow_the_rekey(
            &self,
            renamed: usize,
        ) -> Vec<filament_contract_model::ValueValidityRecord> {
            let rename = |id: &CheckedNodeId| {
                self.changes
                    .iter()
                    .find(|(old, _)| old == id)
                    .map_or_else(|| id.clone(), |(_, new)| new.clone())
            };
            let before = self.base.requirement_items();
            let after = self.final_package.requirement_items();
            assert_eq!(before.len(), after.len());
            let mut renamed_owners = 0;
            // The writer re-sorts rows by the final structural key, so each
            // base row is matched by its renamed claim, occurrence and kind.
            for before in before {
                let matching = after
                    .iter()
                    .filter(|row| {
                        row.claim == rename(&before.claim)
                            && row.occurrence == before.occurrence
                            && row.kind == before.kind
                    })
                    .collect::<Vec<_>>();
                let [after] = matching.as_slice() else {
                    panic!("one final row per base row, got {}", matching.len());
                };
                let (Some(before), Some(after)) = (
                    crate::emit::value_validity_requirements::value_record(before),
                    crate::emit::value_validity_requirements::value_record(after),
                ) else {
                    assert_eq!(before.record.is_none(), after.record.is_none());
                    continue;
                };
                if self.changes.iter().any(|(old, _)| *old == before.owner) {
                    renamed_owners += 1;
                }
                let mut expected = before.clone();
                for id in [
                    &mut expected.node,
                    &mut expected.owner,
                    &mut expected.application,
                    &mut expected.result_bound,
                ] {
                    *id = rename(id);
                }
                if let Some((narrow, _)) = &mut expected.conversion {
                    *narrow = rename(narrow);
                }
                for id in expected
                    .extent_roots
                    .iter_mut()
                    .chain(expected.objects.iter_mut())
                {
                    *id = rename(id);
                }
                // FSpec FR-825: the table is in the reader's canonical order, which
                // follows the owners' final order, so a rekey may move a record to
                // another frame id (its identity path cites the id). The record
                // stands on the same guard chain at the new id.
                assert_eq!(
                    frame_chain(
                        self.base.path_condition_frames(),
                        self.base.source_map(),
                        before.path_condition_frame
                    )
                    .into_iter()
                    .map(|(guard, holds, region)| (rename(&guard), holds, region))
                    .collect::<Vec<_>>(),
                    frame_chain(
                        self.final_package.path_condition_frames(),
                        self.final_package.source_map(),
                        after.path_condition_frame
                    ),
                    "a rekey keeps each record's guards, outcomes and the uses they read"
                );
                expected.path_condition_frame = after.path_condition_frame;
                expected.node = cited(&expected.node, after.path_condition_frame);
                assert_eq!(*after, expected);
                let regions = self
                    .final_package
                    .source_map()
                    .iter()
                    .filter(|entry| {
                        entry.node_id == after.node
                            && entry.role == CheckedOccurrenceRole::Generated
                    })
                    .count();
                assert_eq!(
                    regions, 1,
                    "each record keeps its generated source-map entry"
                );
            }
            assert_eq!(
                renamed_owners, renamed,
                "records of rekeyed entries name the new owner"
            );
            // The shared frames keep their guard chains and outcomes, each guard names its renamed node, and the table is
            // re-derived in the final canonical order (FSpec FR-825).
            let frames_before = self.base.path_condition_frames();
            let frames_after = self.final_package.path_condition_frames();
            assert_eq!(frames_before.len(), frames_after.len());
            let mut chains_before = (0..frames_before.len())
                .map(|at| {
                    frame_chain(
                        frames_before,
                        self.base.source_map(),
                        Some(filament_contract_model::PathConditionFrameId(at)),
                    )
                    .into_iter()
                    .map(|(guard, holds, region)| (rename(&guard), holds, region))
                    .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            let mut chains_after = (0..frames_after.len())
                .map(|at| {
                    frame_chain(
                        frames_after,
                        self.final_package.source_map(),
                        Some(filament_contract_model::PathConditionFrameId(at)),
                    )
                })
                .collect::<Vec<_>>();
            chains_before.sort();
            chains_after.sort();
            assert_eq!(chains_before, chains_after);
            after
                .iter()
                .filter_map(crate::emit::value_validity_requirements::value_record)
                .cloned()
                .collect()
        }
    }

    /// FSpec FR-825: each `claim`/`value_validity` node the final writer
    /// carries from the base keeps the requirement row that names it, and a
    /// record whose owner is a rekeyed entry names the entry's new id. A
    /// package carrying the record nodes without their rows is refused at
    /// `/requirement_items`.
    #[ix_trace_rs::trace("FR-251-AC-9", "FR-940")]
    #[test]
    fn final_writer_carries_value_validity_rows_through_entry_rekey() {
        let rekeyed = rekeyed_final(
            "function init using v(x: Int[0, 9]): Integer pure { x + 1 }\n\
             function on_event using v(x: Int[0, 9]): Integer pure { x + 2 }\n\
             function on_watermark using v(x: Int[0, 9]): Integer pure { x + 3 }\n\
             function on_gap using v(x: Int[0, 9]): Integer pure { x + 4 }\n\
             function helper using v(x: Int[0, 9]): Integer pure { x + 5 }\n",
        );
        let records = rekeyed.assert_rows_follow_the_rekey(4);
        assert_eq!(records.len(), 5, "one record per bounded addition");

        let mut stripped: serde_json::Value = serde_json::from_slice(&rekeyed.final_bytes).unwrap();
        stripped
            .as_object_mut()
            .unwrap()
            .remove("requirement_items")
            .expect("the final package carries requirement_items");
        let stripped = serde_json::to_vec(&stripped).unwrap();
        let read_limits = fsl_package_base::V2ReadLimits::fixture().for_ir();
        let refusal = match read_checked_package(&stripped, read_limits, &rekeyed.evidence) {
            CheckedPackageDispatchResult::Refused(refusal) => refusal,
            other => panic!("record nodes without rows must be refused: {other:?}"),
        };
        assert_eq!(refusal.code, CheckedPackageRefusalCode::InvalidPackage);
        assert_eq!(
            refusal.cause,
            Some(CheckedPackageRefusalCause::InvalidValue)
        );
        assert_eq!(
            refusal
                .loci
                .first()
                .and_then(|locus| locus.path.as_ref())
                .map(|path| path.as_str()),
            Some("/requirement_items"),
            "{refusal:?}"
        );
    }

    /// An entry that calls another entry: the call's application holds the
    /// rekeyed callee as an operand, and the carried rows still read in the
    /// reader's package order.
    #[ix_trace_rs::trace("FR-251-AC-9", "FR-940")]
    #[test]
    fn final_writer_rows_read_in_order_when_an_entry_calls_another() {
        let rekeyed = rekeyed_final(
            "function init using v(x: Int[0, 9]): Int[0, 10] pure { x + 1 }\n\
             function on_event using v(x: Int[0, 9]): Integer pure { init(x) + 2 }\n\
             function on_watermark using v(x: Int[0, 9]): Integer pure { init(x) * 3 }\n\
             function on_gap using v(x: Int[0, 9]): Integer pure { on_event(x) + 4 }\n",
        );
        rekeyed.assert_rows_follow_the_rekey(4);
    }

    /// Guarded, narrowed and unbounded records owned by rekeyed entries carry
    /// every id they hold through the rekey.
    #[ix_trace_rs::trace("FR-251-AC-9", "FR-940")]
    #[test]
    fn final_writer_carries_guards_conversions_and_unbounded_extents() {
        // contract-ir reader defect A (QSL-2776 chain): `init`'s else branch
        // holds a scalar operation (`x * 1`, not `x`) until the reader accepts
        // a branch frame no record cites.
        let rekeyed = rekeyed_final(
            "function init using v(x: Int[0, 9], p: Boolean): Int[0, 10] pure { if p then x + 1 else x * 1 }\n\
             function on_event using v(n: Integer): Integer pure { n + 1 }\n\
             function on_watermark using v(x: Int[0, 9], p: Boolean): Integer pure { if p then x * 2 else x - 1 }\n\
             function on_gap using v(x: Int[0, 9]): Integer pure { x + 4 }\n",
        );
        let records = rekeyed.assert_rows_follow_the_rekey(records_of_entries(&rekeyed));
        assert!(records
            .iter()
            .any(|record| record.path_condition_frame.is_some()));
        assert!(records.iter().any(|record| record.conversion.is_some()));
        assert!(records.iter().all(|record| !record.extent_roots.is_empty()));
        assert!(rekeyed
            .final_package
            .requirement_items()
            .iter()
            .any(|row| matches!(
                row.extent,
                filament_contract_model::RequirementExtent::Unbounded(_)
            )));
    }

    /// The claims of `owner`'s records, in the package's row order.
    fn owner_claims(
        package: &filament_contract_model::CheckedPackageV2,
        owner: &CheckedNodeId,
    ) -> Vec<CheckedNodeId> {
        package
            .requirement_items()
            .iter()
            .filter(|row| {
                crate::emit::value_validity_requirements::value_record(row)
                    .is_some_and(|record| record.owner == *owner)
            })
            .map(|row| row.claim.clone())
            .collect()
    }

    /// FSpec FR-825: one rekeyed entry holds records of applications that
    /// call two different rekeyed entries. Renaming the callees changes those
    /// applications' structural keys, which reorders the owner's rows; the
    /// owner's `generated` record ordinals follow the new row order and the
    /// strict reader admits the package. The two body assignments of the
    /// callees are tried, and at least one must reorder the rows, so the test
    /// cannot pass on an unchanged order.
    #[ix_trace_rs::trace("FR-251-AC-9", "FR-940")]
    #[test]
    fn final_writer_renumbers_records_when_callee_renames_reorder_an_owner() {
        let mut reordered = 0;
        for (init_body, gap_body) in [("x + 1", "x * 1"), ("x * 1", "x + 1")] {
            let rekeyed = rekeyed_final(&format!(
                "function init using v(x: Int[0, 9]): Int[0, 10] pure {{ {init_body} }}\n\
                 function on_gap using v(x: Int[0, 9]): Int[0, 10] pure {{ {gap_body} }}\n\
                 function on_event using v(x: Int[0, 9]): Integer pure {{ (init(x) + 1) * (on_gap(x) + 2) }}\n\
                 function on_watermark using v(x: Int[0, 9]): Integer pure {{ x - 1 }}\n",
            ));
            rekeyed.assert_rows_follow_the_rekey(records_of_entries(&rekeyed));
            let at = declared(
                &rekeyed.base.resolved_graph().nodes,
                "on_event",
                "the owner is declared",
            )
            .unwrap();
            let old_owner = rekeyed.base.resolved_graph().nodes[at].node_id.clone();
            let new_owner = rekeyed
                .changes
                .iter()
                .find(|(old, _)| *old == old_owner)
                .map(|(_, new)| new.clone())
                .expect("the owner is a rekeyed entry");
            let before = owner_claims(&rekeyed.base, &old_owner);
            let after = owner_claims(&rekeyed.final_package, &new_owner);
            assert_eq!(before.len(), 3, "three scalar operations in the owner");
            let mut sorted_before = before.clone();
            sorted_before.sort();
            let mut sorted_after = after.clone();
            sorted_after.sort();
            assert_eq!(
                sorted_before, sorted_after,
                "the same claims, maybe reordered"
            );
            if before != after {
                reordered += 1;
            }
        }
        assert!(reordered > 0, "a callee rename reorders the owner's rows");
    }

    /// The number of base records whose owner is a rekeyed entry.
    fn records_of_entries(rekeyed: &Rekeyed) -> usize {
        rekeyed
            .base
            .requirement_items()
            .iter()
            .filter_map(crate::emit::value_validity_requirements::value_record)
            .filter(|record| rekeyed.changes.iter().any(|(old, _)| *old == record.owner))
            .count()
    }

    fn node(name: &str, form: &str) -> CheckedSemanticNodeV2 {
        let id = CheckedNodeId {
            package: "p".into(),
            path: vec![Segment::Name(name.into()), Segment::Name(form.into())],
            ordinal: 0,
        };
        CheckedSemanticNodeV2 {
            owner_model: None,
            check_mode: None,
            node_id: id.clone(),
            schema_version: GRAPH_V2.into(),
            node_tag: "scalar_type".into(),
            semantic_form: form.into(),
            semantic_type: id,
            dependencies: Vec::new(),
            occurrences: Vec::new(),
            recursion_group: None,
            declaration: Some(CheckedDeclaration {
                qualified_name: vec![name.into()],
            }),
            owner: None,
            body: CheckedTerm::aggregate(Vec::new()),
        }
    }

    /// A name binds only when exactly one node declares it.
    #[test]
    fn a_declared_name_binds_only_when_exactly_one_node_declares_it() {
        let nodes = [node("State", "record"), node("Other", "record")];
        assert_eq!(declared(&nodes, "State", "missing").ok(), Some(0));
        assert_eq!(declared(&nodes, "Other", "missing").ok(), Some(1));
        assert!(matches!(
            declared(&nodes, "Absent", "missing"),
            Err(fsl_package_base::EmitRefusal::MonitorPlanInvariant(
                "missing"
            ))
        ));
        let twice = [node("State", "record"), node("State", "function")];
        assert!(matches!(
            declared(&twice, "State", "missing"),
            Err(fsl_package_base::EmitRefusal::MonitorPlanAmbiguous { name }) if name == "State"
        ));
    }
}

#[cfg(test)]
mod stack_safety {
    use super::rename_member_names;
    use crate::term_scan::deep::{on_small_stack, DEPTH};
    use serde_json::{json, Value};

    /// The recursive form this module replaced.
    fn recursive_rename(
        value: &mut Value,
        declarations: &[Value],
        renames: &[(&str, &str)],
    ) -> bool {
        let mut changed = false;
        match value {
            Value::Object(map) => {
                if let Some(member) = map
                    .get_mut("operation")
                    .and_then(|operation| operation.get_mut("member"))
                    .and_then(Value::as_object_mut)
                {
                    let owned = member
                        .get("declaration")
                        .is_some_and(|declaration| declarations.contains(declaration));
                    let renamed = member
                        .get("name")
                        .and_then(Value::as_str)
                        .and_then(|name| renames.iter().find(|(from, _)| *from == name))
                        .map(|(_, to)| (*to).to_owned());
                    if let (true, Some(to)) = (owned, renamed) {
                        member.insert("name".to_owned(), Value::String(to));
                        changed = true;
                    }
                }
                for child in map.values_mut() {
                    changed |= recursive_rename(child, declarations, renames);
                }
            }
            Value::Array(items) => {
                for child in items {
                    changed |= recursive_rename(child, declarations, renames);
                }
            }
            _ => {}
        }
        changed
    }

    fn projection(declaration: &str, name: &str) -> Value {
        json!({ "operation": { "member": { "declaration": declaration, "name": name } } })
    }

    fn document() -> Value {
        json!({
            "term": "application",
            "arguments": [
                projection("A", "old"),
                { "term": "binding", "value": projection("B", "old") },
                [projection("A", "other"), projection("A", "old")],
            ],
            "operation": { "member": { "declaration": "A", "name": "old" } },
        })
    }

    /// Both forms rename the same members of an ordinary document.
    #[test]
    fn rename_member_names_matches_the_recursive_form() {
        let declarations = [json!("A")];
        let renames = [("old", "new")];
        let (mut walked, mut recursed) = (document(), document());
        assert!(rename_member_names(&mut walked, &declarations, &renames));
        assert!(recursive_rename(&mut recursed, &declarations, &renames));
        assert_eq!(walked, recursed);
        assert_ne!(walked, document());
        let mut untouched = document();
        assert!(!rename_member_names(
            &mut untouched,
            &[json!("Z")],
            &renames
        ));
        assert_eq!(untouched, document());
    }

    /// A member under 100,000 nested arrays and objects is renamed on a
    /// 512 KiB stack. `serde_json::Value` drops recursively, so the test
    /// discards the document from a heap stack.
    #[test]
    fn rename_member_names_walks_a_deep_document_on_a_small_stack() {
        on_small_stack(|| {
            let mut value = projection("A", "old");
            for level in 0..DEPTH {
                value = if level % 2 == 0 {
                    Value::Array(vec![value])
                } else {
                    Value::Object(std::iter::once(("n".to_owned(), value)).collect())
                };
            }
            assert!(rename_member_names(
                &mut value,
                &[json!("A")],
                &[("old", "new")]
            ));
            fsl_foundation::node_wire::discard_node_json(value);
        });
    }
}
