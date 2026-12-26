// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-322 "Aggregate order" (FR-322-AC-260, FR-322-AC-265): the
//! declared order of the reference aggregates a timed model's nodes list.
//!
//! The six aggregates of a `timed_model` root, the constraints of each part
//! of a `clock_guard` and the bounds of a `time_invariant` list their
//! members strictly ascending by the member's **order key**: the minimum
//! (`source.identity`, `start`, `end`) over every region of every
//! `source_map` entry of the member node, then, between members that share
//! that triple, a key of the member's structure. A `clock_place` is keyed
//! by its place path; any other member by the member key FR-322 lists for
//! its form, in which a term is keyed by its structure (its form and the
//! shape of its body, a reference replaced by the key of its target). No
//! digest and no region of a shared term enters a key.
//!
//! [`order_timed_aggregates`] writes that order; [`first_out_of_order`]
//! finds the first member a reader refuses, which the conformance tests
//! replay against FSpec's published `AO` and `CL` vectors.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use super::id_map::IdMap;
use filament_contract_model::{
    CheckedNodeId, CheckedNodeTag, CheckedSemanticNodeV2, CheckedSourceMapEntry, CheckedTerm,
    LiteralKind, TimedModelForm,
};
use filament_exact::{
    Bounds, Integer, OrderedOperands, OrderingOperator, Outcome, Rational, Stop, StorageBudget,
};
use fsl_package_base::{EmitRefusal, OrderFault};
use fsl_semantics::check::{
    clock_part_order, sort_clock_constraints, ClockConstraintOrder, ClockStepOrder, SlotMaximum,
};
use ix_trace_rs::implements;

/// The `timed_model` root's reference aggregates, by binding index.
const ROOT_AGGREGATES: [usize; 6] = [3, 4, 5, 6, 7, 8];

/// One element of a key, compared element by element. `Close` sorts below
/// every other element, so a list that is a prefix of another is below it.
#[derive(Debug)]
enum Token {
    Close,
    Open,
    Number(Rational),
    Text(Box<str>),
    Boolean(bool),
}

/// The region triple of an order key.
type Triple<'g> = (&'g str, u64, u64);

/// An order key that cannot be built, or the caller's stop.
#[derive(Debug)]
pub(crate) enum OrderError {
    /// The key cannot be built from the graph.
    Fault(OrderFault),
    /// The caller's bounds, cancellation or storage stopped the read.
    Stopped(Stop),
}

impl From<OrderFault> for OrderError {
    fn from(fault: OrderFault) -> Self {
        Self::Fault(fault)
    }
}

impl From<Stop> for OrderError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<OrderError> for EmitRefusal {
    fn from(error: OrderError) -> Self {
        match error {
            OrderError::Fault(fault) => Self::TimedOrder(fault),
            OrderError::Stopped(stop) => Self::from(stop),
        }
    }
}

/// The graph an order key is read from, under the caller's bounds and
/// storage owner.
struct Graph<'g> {
    nodes: IdMap<'g, &'g CheckedSemanticNodeV2>,
    triples: IdMap<'g, Triple<'g>>,
    bounds: &'g Bounds,
    storage: &'g StorageBudget,
}

impl<'g> Graph<'g> {
    #[implements("FR-356-AC-5", "FSpec-FR-322-AC-260", "FSpec-FR-322-AC-265")]
    fn new(
        nodes: &'g [CheckedSemanticNodeV2],
        source_map: &'g [CheckedSourceMapEntry],
        bounds: &'g Bounds,
        storage: &'g StorageBudget,
    ) -> Self {
        let triples = source_map
            .iter()
            .flat_map(|entry| {
                entry.regions.iter().map(move |region| {
                    (
                        &entry.node_id,
                        (region.source.identity.as_ref(), region.start, region.end),
                    )
                })
            })
            .collect::<IdMap<'_, Triple<'_>>>()
            .with_minimum_values();
        Self {
            nodes: nodes.iter().map(|node| (&node.node_id, node)).collect(),
            triples,
            bounds,
            storage,
        }
    }

    #[implements("FSpec-FR-322-AC-265")]
    fn node(&self, id: &CheckedNodeId) -> Result<&'g CheckedSemanticNodeV2, OrderFault> {
        self.nodes.get(id).copied().ok_or(OrderFault::Dangling)
    }

    #[implements("FSpec-FR-322-AC-260")]
    fn triple(&self, id: &CheckedNodeId) -> Result<Triple<'g>, OrderFault> {
        self.triples.get(id).copied().ok_or(OrderFault::Unlocated)
    }

    /// The kernel number `value`.
    fn number(&self, value: u64) -> Result<Token, Stop> {
        Ok(Token::Number(Rational::from_parts(
            &Integer::from(value),
            &Integer::from(1_u64),
            self.bounds,
            self.storage,
        )?))
    }

    /// The rank of `term`'s comparison, as a number token.
    fn comparison(&self, term: &CheckedTerm, key: &mut Vec<Token>) -> Result<(), OrderError> {
        // The comparisons are declared in their rank.
        let rank = crate::read::ClockComparison::from_wire(text(term)?)
            .ok_or(OrderFault::Malformed)? as u64;
        key.push(self.number(rank)?);
        Ok(())
    }

    /// A literal's value: a number as an exact rational, text by its bytes.
    fn literal_token(
        &self,
        kind: LiteralKind,
        value: &filament_contract_model::CheckedJson,
    ) -> Result<Token, Stop> {
        if let Some(flag) = value.as_bool() {
            return Ok(Token::Boolean(flag));
        }
        let spelled = match value.as_str() {
            Some(text) => text.to_owned(),
            None => value
                .number_text()
                .map_or_else(|| format!("{:?}", value), str::to_owned),
        };
        if kind == LiteralKind::Text {
            return Ok(Token::Text(spelled.into()));
        }
        Ok(match self.parse_rational(&spelled)? {
            Some(number) => Token::Number(number),
            None => Token::Text(spelled.into()),
        })
    }

    #[implements("FSpec-FR-322-AC-265")]
    fn parse_rational(&self, spelled: &str) -> Result<Option<Rational>, Stop> {
        fsl_foundation::scalar_wire::rational(spelled, self.bounds, self.storage)
    }

    /// The rational literal `term` holds.
    fn rational(&self, term: &CheckedTerm) -> Result<Rational, OrderError> {
        match term {
            CheckedTerm::Literal { value, .. } => {
                let spelled = value
                    .as_str()
                    .or_else(|| value.number_text())
                    .ok_or(OrderFault::Malformed)?;
                Ok(self.parse_rational(spelled)?.ok_or(OrderFault::Malformed)?)
            }
            _ => Err(OrderFault::Malformed.into()),
        }
    }

    /// The order of `left` before `right`: by region triple, then by the
    /// member key.
    #[implements("FSpec-FR-322-AC-260", "FSpec-FR-322-AC-265")]
    fn compare(&self, left: &CheckedNodeId, right: &CheckedNodeId) -> Result<Ordering, OrderError> {
        match self.triple(left)?.cmp(&self.triple(right)?) {
            Ordering::Equal => Ok(compare_keys(
                &self.member_key(left)?,
                &self.member_key(right)?,
                self.bounds,
                self.storage,
            )?),
            other => Ok(other),
        }
    }

    /// FR-322-AC-265's member key of the timed node `id`.
    // Intake proof: conformance_the_clause_member_key_vectors_replay and
    // conformance_the_aggregate_order_vectors_replay.
    #[ix_trace_rs::string_edge]
    #[implements("FSpec-FR-322-AC-265")]
    fn member_key(&self, id: &CheckedNodeId) -> Result<Vec<Token>, OrderError> {
        let node = self.node(id)?;
        let form = TimedModelForm::from_wire(&node.semantic_form).ok_or(OrderFault::Malformed)?;
        let body = &node.body;
        let mut key = Vec::new();
        match form {
            TimedModelForm::Place => self.path_key(binding(body, "path")?, &mut key)?,
            TimedModelForm::Constraint => match text(binding(body, "kind")?)? {
                "place" => {
                    key.push(self.number(0)?);
                    self.place_path(binding(body, "place")?, &mut key)?;
                    self.term(binding(body, "owner")?, &mut key)?;
                    self.term(binding(body, "slots")?, &mut key)?;
                    self.comparison(binding(body, "comparison")?, &mut key)?;
                    key.push(Token::Number(self.rational(binding(body, "bound")?)?));
                }
                "parameter" => {
                    key.push(self.number(1)?);
                    key.push(Token::Text(
                        self.operation_name(binding(body, "operation")?)?,
                    ));
                    key.push(Token::Text(text(binding(body, "parameter")?)?.into()));
                    self.comparison(binding(body, "comparison")?, &mut key)?;
                    key.push(Token::Number(self.rational(binding(body, "bound")?)?));
                }
                _ => return Err(OrderFault::Malformed.into()),
            },
            TimedModelForm::Reset => match text(binding(body, "kind")?)? {
                "place" => {
                    key.push(self.number(0)?);
                    self.place_path(binding(body, "place")?, &mut key)?;
                    key.push(Token::Text(
                        self.operation_name(binding(body, "operation")?)?,
                    ));
                    self.term(binding(body, "condition")?, &mut key)?;
                    self.term(binding(body, "binders")?, &mut key)?;
                    self.term(binding(body, "owner")?, &mut key)?;
                    self.term(binding(body, "slots")?, &mut key)?;
                    key.push(Token::Number(self.rational(binding(body, "value")?)?));
                }
                "parameter" => {
                    key.push(self.number(1)?);
                    key.push(Token::Text(
                        self.operation_name(binding(body, "operation")?)?,
                    ));
                    key.push(Token::Text(text(binding(body, "parameter")?)?.into()));
                    key.push(Token::Number(self.rational(binding(body, "value")?)?));
                }
                _ => return Err(OrderFault::Malformed.into()),
            },
            TimedModelForm::Invariant => {
                key.push(Token::Open);
                for bound in references(binding(body, "bounds")?)? {
                    key.push(Token::Open);
                    key.extend(self.member_key(bound)?);
                    key.push(Token::Close);
                }
                key.push(Token::Close);
                self.term(binding(body, "predicate")?, &mut key)?;
            }
            TimedModelForm::Guard => {
                key.push(Token::Text(
                    self.operation_name(binding(body, "operation")?)?,
                ));
            }
            TimedModelForm::Urgency => {
                key.push(Token::Text(text(binding(body, "kind")?)?.into()));
                if let Ok(name) = binding(body, "operation_name") {
                    key.push(Token::Text(text(name)?.into()));
                }
            }
            TimedModelForm::Model | TimedModelForm::Source => {
                return Err(OrderFault::Malformed.into())
            }
        }
        Ok(key)
    }

    /// The order key of the place-kind `clock_constraint` `id` names, which
    /// the checker builds from the same values to list a part's constraints.
    /// A constraint of a `clock_predicate` part shares its owner and holds no
    /// slot, so neither is read.
    #[implements("FR-254-AC-14")]
    fn constraint_order(&self, id: &CheckedNodeId) -> Result<ClockConstraintOrder, OrderError> {
        let node = self.node(id)?;
        if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Constraint) {
            return Err(OrderFault::Malformed.into());
        }
        let body = &node.body;
        if text(binding(body, "kind")?)? != "place" {
            return Err(OrderFault::Malformed.into());
        }
        let place = self.node(target(binding(body, "place")?)?)?;
        let mut path = Vec::new();
        for step in members_of(binding(&place.body, "path")?)? {
            path.push(match text(binding(step, "kind")?)? {
                "field" => ClockStepOrder::Field(text(binding(step, "name")?)?.into()),
                "tuple" => ClockStepOrder::Tuple(self.rational(binding(step, "index")?)?),
                "union" => ClockStepOrder::Union(text(binding(step, "case")?)?.into()),
                "slot" => {
                    let maximum = binding(step, "maximum")?;
                    ClockStepOrder::Slot {
                        collection: text(binding(step, "collection")?)?.into(),
                        minimum: self.rational(binding(step, "minimum")?)?,
                        maximum: if text(maximum).is_ok_and(|word| word == "unbounded") {
                            SlotMaximum::Unbounded
                        } else {
                            SlotMaximum::Bounded(self.rational(maximum)?)
                        },
                    }
                }
                _ => return Err(OrderFault::Malformed.into()),
            });
        }
        let rank = crate::read::ClockComparison::from_wire(text(binding(body, "comparison")?)?)
            .ok_or(OrderFault::Malformed)? as u64;
        Ok(ClockConstraintOrder::new(
            path,
            rank,
            self.rational(binding(body, "bound")?)?,
        ))
    }

    /// The place path key of the `clock_place` `reference` names.
    fn place_path(&self, reference: &CheckedTerm, key: &mut Vec<Token>) -> Result<(), OrderError> {
        let place = self.node(target(reference)?)?;
        self.path_key(binding(&place.body, "path")?, key)
    }

    /// The place path key of `path`: each step by its kind, then a field
    /// by its name, a tuple by its index, a union by its case, a slot by
    /// its collection, minimum and maximum, `unbounded` above every
    /// integer. Neither the selector nor `resolved_path` is read.
    // Intake proof: conformance_the_clause_member_key_vectors_replay and
    // conformance_the_aggregate_order_vectors_replay.
    #[ix_trace_rs::string_edge]
    fn path_key(&self, path: &CheckedTerm, key: &mut Vec<Token>) -> Result<(), OrderError> {
        key.push(Token::Open);
        for step in members_of(path)? {
            key.push(Token::Open);
            match text(binding(step, "kind")?)? {
                "field" => {
                    key.push(self.number(0)?);
                    key.push(Token::Text(text(binding(step, "name")?)?.into()));
                }
                "tuple" => {
                    key.push(self.number(1)?);
                    key.push(Token::Number(self.rational(binding(step, "index")?)?));
                }
                "union" => {
                    key.push(self.number(2)?);
                    key.push(Token::Text(text(binding(step, "case")?)?.into()));
                }
                "slot" => {
                    key.push(self.number(3)?);
                    key.push(Token::Text(text(binding(step, "collection")?)?.into()));
                    key.push(Token::Number(self.rational(binding(step, "minimum")?)?));
                    let maximum = binding(step, "maximum")?;
                    if text(maximum).is_ok_and(|word| word == "unbounded") {
                        key.push(self.number(1)?);
                    } else {
                        key.push(self.number(0)?);
                        key.push(Token::Number(self.rational(maximum)?));
                    }
                }
                _ => return Err(OrderFault::Malformed.into()),
            }
            key.push(Token::Close);
        }
        key.push(Token::Close);
        Ok(())
    }

    /// The operation name of the `operation_anchor` `reference` names.
    // Intake proof: conformance_the_clause_member_key_vectors_replay and
    // conformance_the_aggregate_order_vectors_replay.
    #[ix_trace_rs::string_edge]
    fn operation_name(&self, reference: &CheckedTerm) -> Result<Box<str>, OrderFault> {
        let anchor = self.node(target(reference)?)?;
        let members = match &anchor.body {
            CheckedTerm::Aggregate { members, .. } => members.as_slice(),
            CheckedTerm::OperationAnchorBody(body) => body.members.as_slice(),
            _ => return Err(OrderFault::Malformed),
        };
        members
            .iter()
            .find_map(|member| match member {
                CheckedTerm::Binding { name, value, .. } if name.as_ref() == "operation" => {
                    text(value).ok()
                }
                _ => None,
            })
            .map(Box::from)
            .ok_or(OrderFault::Malformed)
    }

    /// The structural key of `term`: a reference by the key of its target
    /// node (its form, then its body), a literal by its kind and value, an
    /// aggregate by its members in order. No digest, region or literal
    /// type is read.
    ///
    /// The walk keeps its pending work on the heap, so a term of any depth
    /// is keyed on a bounded stack. A reference that leads back to a node
    /// still being keyed is a cycle: its key has no end, so it is
    /// `Malformed`.
    #[implements("FSpec-FR-322-AC-260", "FSpec-FR-322-AC-265")]
    fn term(&self, term: &CheckedTerm, key: &mut Vec<Token>) -> Result<(), OrderError> {
        /// One pending step: key a term, close a list, or leave a node.
        enum Step<'t> {
            Term(&'t CheckedTerm),
            Close,
            Leave(&'t CheckedNodeId),
        }
        let mut work = vec![Step::Term(term)];
        let mut active: BTreeSet<&CheckedNodeId> = BTreeSet::new();
        while let Some(step) = work.pop() {
            let term = match step {
                Step::Term(term) => term,
                Step::Close => {
                    key.push(Token::Close);
                    continue;
                }
                Step::Leave(target) => {
                    active.remove(target);
                    continue;
                }
            };
            match term {
                CheckedTerm::Reference { target } => {
                    let node = self.node(target)?;
                    if !active.insert(target) {
                        return Err(OrderFault::Malformed.into());
                    }
                    key.push(Token::Open);
                    key.push(Token::Text(node.semantic_form.as_ref().into()));
                    work.push(Step::Leave(target));
                    work.push(Step::Close);
                    work.push(Step::Term(&node.body));
                }
                CheckedTerm::Literal {
                    value_kind, value, ..
                } => {
                    key.push(Token::Text(value_kind.as_wire().into()));
                    key.push(self.literal_token(*value_kind, value)?);
                }
                CheckedTerm::Aggregate { members, .. } => {
                    key.push(Token::Open);
                    work.push(Step::Close);
                    work.extend(members.iter().rev().map(Step::Term));
                }
                CheckedTerm::Binding { name, value, .. } => {
                    key.push(Token::Text(name.as_ref().into()));
                    work.push(Step::Term(value));
                }
                CheckedTerm::Application {
                    operation,
                    arguments,
                    ..
                } => {
                    let identity = serde_json::to_value(operation)
                        .ok()
                        .and_then(|record| record["identity"].as_str().map(Box::from))
                        .unwrap_or_default();
                    key.push(Token::Text(identity));
                    key.push(Token::Open);
                    work.push(Step::Close);
                    work.extend(arguments.iter().rev().map(Step::Term));
                }
                CheckedTerm::OperationAnchorBody(body) => {
                    key.push(Token::Open);
                    work.push(Step::Close);
                    work.extend(body.members.iter().rev().map(Step::Term));
                }
                CheckedTerm::DependencyReference { .. }
                | CheckedTerm::StepRead { .. }
                | CheckedTerm::StepIdentityType { .. }
                | CheckedTerm::Frame { .. }
                | CheckedTerm::AbstractionRelation { .. }
                | CheckedTerm::Refinement { .. }
                | CheckedTerm::ImplementationGuarantee { .. }
                | CheckedTerm::ComponentComposition { .. }
                | CheckedTerm::ExtensionForm { .. }
                | CheckedTerm::ModelCorrespondence { .. }
                | CheckedTerm::NominalBody(_) => return Err(OrderFault::Malformed.into()),
            }
        }
        Ok(())
    }
}

/// Each ordered aggregate of the timed nodes of `nodes`: the node's graph
/// index, the pointer of the aggregate's members below the node, the index
/// of its first ordered member, and the member references.
fn aggregates(nodes: &[CheckedSemanticNodeV2]) -> Vec<(usize, String, usize, Vec<&CheckedNodeId>)> {
    let mut found = Vec::new();
    for (index, node) in nodes.iter().enumerate() {
        if CheckedNodeTag::from_wire(&node.node_tag) != Some(CheckedNodeTag::TimedModel) {
            continue;
        }
        let Ok(members) = members_of(&node.body) else {
            continue;
        };
        match TimedModelForm::from_wire(&node.semantic_form) {
            Some(TimedModelForm::Model) => {
                for at in ROOT_AGGREGATES {
                    if let Some(Ok(list)) = members.get(at).map(bound_references) {
                        found.push((index, format!("body/members/{at}/value/members"), 0, list));
                    }
                }
            }
            Some(TimedModelForm::Guard) => {
                let parts = members
                    .get(1)
                    .map(bound_value)
                    .and_then(|parts| parts.and_then(members_of).ok());
                for (part, entry) in parts.unwrap_or_default().iter().enumerate() {
                    let Ok(entries) = members_of(entry) else {
                        continue;
                    };
                    let list = entries
                        .iter()
                        .skip(1)
                        .filter_map(|member| target(member).ok())
                        .collect();
                    found.push((
                        index,
                        format!("body/members/1/value/members/{part}/members"),
                        1,
                        list,
                    ));
                }
            }
            Some(TimedModelForm::Invariant) => {
                if let Some(Ok(list)) = members.get(1).map(bound_references) {
                    found.push((index, "body/members/1/value/members".to_owned(), 0, list));
                }
            }
            _ => {}
        }
    }
    found
}

/// The pointer of the first member of an ordered timed aggregate that is
/// not strictly above its predecessor (FSpec FR-322 "Aggregate order"),
/// `None` when every aggregate is in order.
///
/// # Errors
///
/// An [`OrderFault`] when a member's key cannot be built.
#[cfg(test)]
pub(crate) fn first_out_of_order(
    nodes: &[CheckedSemanticNodeV2],
    source_map: &[CheckedSourceMapEntry],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<String>, OrderError> {
    let graph = Graph::new(nodes, source_map, bounds, storage);
    for (index, pointer, first, list) in aggregates(nodes) {
        for (at, pair) in list.windows(2).enumerate() {
            if graph.compare(pair[0], pair[1])? != Ordering::Less {
                return Ok(Some(format!(
                    "/semantic_graph/nodes/{index}/{pointer}/{}",
                    first + at + 1
                )));
            }
        }
    }
    Ok(None)
}

/// Each clock-predicate node index with its ordered part ids.
pub(crate) type ClockPredicateOrder = Vec<(usize, Vec<Vec<CheckedNodeId>>)>;

/// Put the constraints of each part and the parts of every
/// `clock_predicate` of `nodes` in declared order (FSpec FR-322
/// "Clock-reading predicate expression"): constraints by the structural
/// `clock_constraint` member key alone, with no source region, and parts by
/// the shared [`clock_part_order`] over each part's predicate and
/// constraint ids. Returns each such node's index with those ids, in order.
///
/// # Errors
///
/// An [`OrderFault`] when a body is not the closed form, a key cannot be
/// built, or two members have one key.
#[implements("FR-254-AC-14")]
pub(crate) fn order_clock_predicates(
    nodes: &mut [CheckedSemanticNodeV2],
    source_map: &[CheckedSourceMapEntry],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ClockPredicateOrder, OrderError> {
    let mut settled: ClockPredicateOrder = Vec::new();
    {
        let graph = Graph::new(nodes, source_map, bounds, storage);
        for (index, node) in nodes.iter().enumerate() {
            if CheckedNodeTag::from_wire(&node.node_tag) != Some(CheckedNodeTag::Expression)
                || node.semantic_form.as_ref() != CLOCK_PREDICATE
            {
                continue;
            }
            let mut parts: Vec<Vec<CheckedNodeId>> = Vec::new();
            for part in members_of(binding(&node.body, "parts")?)? {
                let (first, rest) = members_of(part)?
                    .split_first()
                    .ok_or(OrderFault::Malformed)?;
                let mut keyed = Vec::with_capacity(rest.len());
                for constraint in rest {
                    let id = target(constraint)?;
                    keyed.push((graph.constraint_order(id)?, id.clone()));
                }
                sort_clock_constraints(&mut keyed, bounds, storage)?;
                for pair in keyed.windows(2) {
                    if pair[0].0.compare(&pair[1].0, bounds, storage)?.is_eq() {
                        return Err(OrderFault::EqualKeys.into());
                    }
                }
                let predicate = target(bound_value(first)?)?.clone();
                parts.push(
                    std::iter::once(predicate)
                        .chain(keyed.into_iter().map(|(_, id)| id))
                        .collect(),
                );
            }
            let order = |left: &Vec<CheckedNodeId>, right: &Vec<CheckedNodeId>| {
                clock_part_order(left, right)
            };
            parts.sort_by(order);
            if parts
                .windows(2)
                .any(|pair| order(&pair[0], &pair[1]) != Ordering::Less)
            {
                return Err(OrderFault::EqualKeys.into());
            }
            settled.push((index, parts));
        }
    }
    for (index, parts) in &settled {
        let node = nodes.get_mut(*index).ok_or(OrderFault::Malformed)?;
        let list = aggregate_at(&mut node.body, "body/members/0/value/members")
            .ok_or(OrderFault::Malformed)?;
        for (part, ids) in list.iter_mut().zip(parts) {
            let CheckedTerm::Aggregate { members, .. } = part else {
                return Err(OrderFault::Malformed.into());
            };
            let (first, rest) = members.split_first_mut().ok_or(OrderFault::Malformed)?;
            let (predicate, constraints) = ids.split_first().ok_or(OrderFault::Malformed)?;
            let CheckedTerm::Binding { value, .. } = first else {
                return Err(OrderFault::Malformed.into());
            };
            **value = CheckedTerm::reference(predicate.clone());
            for (member, id) in rest.iter_mut().zip(constraints) {
                *member = CheckedTerm::reference(id.clone());
            }
            if rest.len() != constraints.len() {
                members.truncate(1);
                members.extend(constraints.iter().cloned().map(CheckedTerm::reference));
            }
        }
    }
    Ok(settled)
}

/// The semantic form of a `clock_predicate` expression node.
const CLOCK_PREDICATE: &str = "clock_predicate";

/// Put every ordered aggregate of the timed nodes of `nodes` in declared
/// order. Returns whether any member moved; the caller rekeys the nodes it
/// changed.
///
/// # Errors
///
/// An [`OrderFault`] when a key cannot be built, or two members of one
/// aggregate have one key, which is a producer defect.
#[implements("FSpec-FR-322-AC-260", "FSpec-FR-322-AC-265")]
pub(crate) fn order_timed_aggregates(
    nodes: &mut [CheckedSemanticNodeV2],
    source_map: &[CheckedSourceMapEntry],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, OrderError> {
    let mut orders: Vec<(usize, String, usize, Vec<CheckedNodeId>)> = Vec::new();
    {
        let graph = Graph::new(nodes, source_map, bounds, storage);
        for (index, pointer, first, list) in aggregates(nodes) {
            let mut sorted: Vec<&CheckedNodeId> = list.clone();
            let mut fault = None;
            sorted.sort_by(|left, right| match graph.compare(left, right) {
                Ok(order) => order,
                Err(error) => {
                    fault.get_or_insert(error);
                    Ordering::Equal
                }
            });
            if let Some(fault) = fault {
                return Err(fault);
            }
            for pair in sorted.windows(2) {
                if graph.compare(pair[0], pair[1])? != Ordering::Less {
                    return Err(OrderFault::EqualKeys.into());
                }
            }
            if sorted != list {
                orders.push((index, pointer, first, sorted.into_iter().cloned().collect()));
            }
        }
    }
    let moved = !orders.is_empty();
    for (index, pointer, first, sorted) in orders {
        let Some(node) = nodes.get_mut(index) else {
            return Err(OrderFault::Malformed.into());
        };
        let list = aggregate_at(&mut node.body, &pointer).ok_or(OrderFault::Malformed)?;
        let ordered = list
            .iter()
            .take(first)
            .cloned()
            .chain(sorted.into_iter().map(CheckedTerm::reference))
            .collect();
        *list = ordered;
    }
    Ok(moved)
}

/// The member list at `pointer` (`body/members/{b}/value/members` or
/// `body/members/1/value/members/{p}/members`) below a node.
fn aggregate_at<'t>(body: &'t mut CheckedTerm, pointer: &str) -> Option<&'t mut Vec<CheckedTerm>> {
    let mut steps = pointer.split('/').skip(1);
    let mut at = body;
    while let Some(step) = steps.next() {
        at = match (step, at) {
            ("members", CheckedTerm::Aggregate { members, .. }) => match steps.next() {
                None => return Some(members),
                Some(index) => members.get_mut(index.parse::<usize>().ok()?)?,
            },
            ("value", CheckedTerm::Binding { value, .. }) => value,
            _ => return None,
        };
    }
    None
}

/// The order of two numbers under the caller's bounds and storage.
fn rational_order(
    left: &Rational,
    right: &Rational,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Ordering, Stop> {
    let less = |left: &Rational, right: &Rational| match filament_exact::order_numbers(
        OrderingOperator::Less,
        OrderedOperands::Rationals(left, right),
        bounds,
        storage,
    ) {
        Outcome::Completed(less) => Ok(less),
        Outcome::Stopped(stop) => Err(stop),
    };
    Ok(if less(left, right)? {
        Ordering::Less
    } else if less(right, left)? {
        Ordering::Greater
    } else {
        Ordering::Equal
    })
}

/// The order of two key elements: `Close`, `Open`, numbers, text, flags.
fn compare_tokens(
    left: &Token,
    right: &Token,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Ordering, Stop> {
    let rank = |token: &Token| match token {
        Token::Close => 0_u8,
        Token::Open => 1,
        Token::Number(_) => 2,
        Token::Text(_) => 3,
        Token::Boolean(_) => 4,
    };
    match (left, right) {
        (Token::Number(left), Token::Number(right)) => rational_order(left, right, bounds, storage),
        (Token::Text(left), Token::Text(right)) => Ok(left.cmp(right)),
        (Token::Boolean(left), Token::Boolean(right)) => Ok(left.cmp(right)),
        _ => Ok(rank(left).cmp(&rank(right))),
    }
}

/// The order of two keys element by element, a prefix first.
fn compare_keys(
    left: &[Token],
    right: &[Token],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Ordering, Stop> {
    for (left, right) in left.iter().zip(right) {
        let order = compare_tokens(left, right, bounds, storage)?;
        if order.is_ne() {
            return Ok(order);
        }
    }
    Ok(left.len().cmp(&right.len()))
}

fn members_of(term: &CheckedTerm) -> Result<&[CheckedTerm], OrderFault> {
    match term {
        CheckedTerm::Aggregate { members, .. } => Ok(members),
        _ => Err(OrderFault::Malformed),
    }
}

fn bound_value(term: &CheckedTerm) -> Result<&CheckedTerm, OrderFault> {
    match term {
        CheckedTerm::Binding { value, .. } => Ok(value),
        _ => Err(OrderFault::Malformed),
    }
}

fn bound_references(term: &CheckedTerm) -> Result<Vec<&CheckedNodeId>, OrderFault> {
    references(bound_value(term)?)
}

fn references(term: &CheckedTerm) -> Result<Vec<&CheckedNodeId>, OrderFault> {
    members_of(term)?.iter().map(target).collect()
}

fn binding<'t>(term: &'t CheckedTerm, name: &str) -> Result<&'t CheckedTerm, OrderFault> {
    members_of(term)?
        .iter()
        .find_map(|member| match member {
            CheckedTerm::Binding {
                name: held, value, ..
            } if held.as_ref() == name => Some(&**value),
            _ => None,
        })
        .ok_or(OrderFault::Malformed)
}

fn target(term: &CheckedTerm) -> Result<&CheckedNodeId, OrderFault> {
    match term {
        CheckedTerm::Reference { target } => Ok(target),
        _ => Err(OrderFault::Malformed),
    }
}

fn text(term: &CheckedTerm) -> Result<&str, OrderFault> {
    match term {
        CheckedTerm::Literal {
            value_kind: LiteralKind::Text,
            value,
            ..
        } => value.as_str().ok_or(OrderFault::Malformed),
        _ => Err(OrderFault::Malformed),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::read::internal::test_support::reader_fixtures::FixtureSupportError;
    use ix_trace_rs::trace;
    use serde_json::Value;
    use std::collections::BTreeMap;

    fn nested_id(ordinal: u64, leaf: &str) -> CheckedNodeId {
        use filament_contract_model::CheckedNodePathSegment as Segment;
        let mut id = CheckedNodeId {
            package: "p".into(),
            path: vec![Segment::Name(leaf.into())],
            ordinal: 0,
        };
        for _ in 0..4 {
            id = CheckedNodeId {
                package: "p".into(),
                path: vec![Segment::Node(std::sync::Arc::new(id))],
                ordinal: 0,
            };
        }
        id.ordinal = ordinal;
        id
    }

    fn source_entry(id: CheckedNodeId, regions: &[(&str, u64, u64)]) -> CheckedSourceMapEntry {
        use filament_contract_model::{
            CheckedOccurrenceRole, CheckedSourceRef, CheckedSourceRegion,
        };
        CheckedSourceMapEntry {
            temporal_intervals: None,
            node_id: id,
            role: CheckedOccurrenceRole::Expression,
            ordinal: 0,
            regions: regions
                .iter()
                .map(|&(identity, start, end)| CheckedSourceRegion {
                    source: CheckedSourceRef {
                        authority: "a".into(),
                        identity: identity.into(),
                    },
                    start,
                    end,
                })
                .collect(),
        }
    }

    #[trace("FSpec-FR-322-AC-260", "FSpec-FR-322-AC-265")]
    #[test]
    fn graph_indices_match_ordered_oracle_for_aliases_regions_and_missing_data() {
        use filament_contract_model::CheckedNodePathSegment as Segment;
        let a = nested_id(7, "a");
        let b = nested_id(7, "b");
        let empty = nested_id(7, "empty");
        let ghost = nested_id(7, "ghost");
        let absent = nested_id(7, "absent");
        let ordinal_miss = nested_id(8, "a");
        let operand_miss = nested_id(7, "other");
        let indexed = CheckedNodeId {
            package: "p".into(),
            path: vec![
                Segment::Index(3),
                Segment::Operand(2),
                Segment::Dependency {
                    package: "q".into(),
                    node: 7,
                },
            ],
            ordinal: 4,
        };
        for reversed in [false, true] {
            let mut nodes: Vec<_> = [
                (a.clone(), "first"),
                (b.clone(), "b"),
                (empty.clone(), "empty"),
                (indexed.clone(), "indexed"),
                (nested_id(7, "a"), "last"),
            ]
            .into_iter()
            .map(|(id, form)| {
                let mut node = node_with(0, form, CheckedTerm::aggregate(vec![]));
                node.node_id = id;
                node
            })
            .collect();
            let mut source_map = vec![
                source_entry(a.clone(), &[("z", 0, 1), ("a", 5, 8)]),
                source_entry(b.clone(), &[("a", 0, 1)]),
                source_entry(nested_id(7, "a"), &[("a", 5, 9), ("ä", 0, 1)]),
                source_entry(nested_id(7, "a"), &[("a", 6, 7)]),
                source_entry(a.clone(), &[]),
                source_entry(empty.clone(), &[]),
                source_entry(ghost.clone(), &[("x", 2, 3)]),
            ];
            if reversed {
                nodes.reverse();
                source_map.reverse();
            }
            let old_nodes: BTreeMap<_, _> =
                nodes.iter().map(|node| (&node.node_id, node)).collect();
            let mut old_triples = BTreeMap::new();
            for entry in &source_map {
                for region in &entry.regions {
                    let triple = (region.source.identity.as_ref(), region.start, region.end);
                    old_triples
                        .entry(&entry.node_id)
                        .and_modify(|held: &mut Triple<'_>| *held = (*held).min(triple))
                        .or_insert(triple);
                }
            }
            let (bounds, storage) = crate::emit::tests::execution();
            let graph = Graph::new(&nodes, &source_map, &bounds, &storage);
            let apart = nested_id(7, "a");
            for query in [
                &apart,
                &b,
                &empty,
                &ghost,
                &absent,
                &ordinal_miss,
                &operand_miss,
                &indexed,
            ] {
                assert_eq!(
                    graph.node(query).map(|node| node.semantic_form.clone()),
                    old_nodes
                        .get(query)
                        .map(|node| node.semantic_form.clone())
                        .ok_or(OrderFault::Dangling)
                );
                assert_eq!(
                    graph.triple(query),
                    old_triples.get(query).copied().ok_or(OrderFault::Unlocated)
                );
            }
            assert_eq!(
                graph.node(&apart).unwrap().semantic_form.as_ref(),
                if reversed { "first" } else { "last" }
            );
            assert_eq!(graph.triple(&apart), Ok(("a", 5, 8)));
            assert_eq!(graph.triple(&b), Ok(("a", 0, 1)));
            assert_eq!(graph.triple(&empty), Err(OrderFault::Unlocated));
            assert!(matches!(graph.node(&ghost), Err(OrderFault::Dangling)));
        }
    }

    /// The FSpec checked-package V2 proposal directory, materialized from the
    /// published files; the view lives as long as the returned handle.
    fn proposals() -> (tempfile::TempDir, std::path::PathBuf) {
        let view = crate::read::internal::test_support::reader_fixtures::fspec_directory()
            .expect("published files materialize");
        let proposals = view.path().join("proposals/checked-package-v2");
        (view, proposals)
    }

    fn read(path: &std::path::Path) -> Value {
        serde_json::from_slice(
            &std::fs::read(path).unwrap_or_else(|failure| panic!("{}: {failure}", path.display())),
        )
        .expect("published JSON")
    }

    fn graph(
        fixture: &str,
        patch: Option<&Value>,
    ) -> (Vec<CheckedSemanticNodeV2>, Vec<CheckedSourceMapEntry>) {
        crate::read::internal::test_support::reader_fixtures::admitted_fixture_graph(fixture, patch)
            .expect("the published fixture is admitted")
    }

    /// A model-correspondence body is not a timed aggregate order-key term.
    #[trace("FSpec-FR-322-AC-265", "FSpec-TC-367")]
    #[test]
    fn model_correspondence_is_malformed_for_timed_order_key() {
        let nodes: [CheckedSemanticNodeV2; 0] = [];
        let source_map: [CheckedSourceMapEntry; 0] = [];
        let (bounds, storage) = crate::emit::tests::execution();
        let graph = Graph::new(&nodes, &source_map, &bounds, &storage);
        let term = CheckedTerm::ModelCorrespondence {
            literal_types: Vec::new(),
            members: Vec::new(),
        };
        let mut key = Vec::new();

        assert_eq!(
            term_key(&graph, &term, &mut key),
            Err(OrderFault::Malformed)
        );
    }

    /// A node of `ordinal` whose body is `body`.
    fn node_with(ordinal: u64, form: &str, body: CheckedTerm) -> CheckedSemanticNodeV2 {
        let id = crate::term_scan::deep::id(ordinal);
        CheckedSemanticNodeV2 {
            owner_model: None,
            check_mode: None,
            node_id: id.clone(),
            schema_version: crate::emit::GRAPH_V2.into(),
            node_tag: CheckedNodeTag::Correspondence.as_wire().into(),
            semantic_form: form.into(),
            semantic_type: id,
            dependencies: Vec::new(),
            occurrences: Vec::new(),
            recursion_group: None,
            declaration: None,
            owner: None,
            body,
        }
    }

    /// The member key of `term`, under limits no fixture reaches.
    fn term_key(
        graph: &Graph<'_>,
        term: &CheckedTerm,
        key: &mut Vec<Token>,
    ) -> Result<(), OrderFault> {
        graph.term(term, key).map_err(|error| match error {
            OrderError::Fault(fault) => fault,
            OrderError::Stopped(stop) => panic!("generous limits: {stop:?}"),
        })
    }

    /// The recursive form this walk replaced, without its depth guard.
    fn recursive_term(
        graph: &Graph<'_>,
        term: &CheckedTerm,
        key: &mut Vec<Token>,
    ) -> Result<(), OrderFault> {
        match term {
            CheckedTerm::Reference { target } => {
                let node = graph.node(target)?;
                key.push(Token::Open);
                key.push(Token::Text(node.semantic_form.as_ref().into()));
                recursive_term(graph, &node.body, key)?;
                key.push(Token::Close);
            }
            CheckedTerm::Literal {
                value_kind, value, ..
            } => {
                key.push(Token::Text(value_kind.as_wire().into()));
                key.push(
                    graph
                        .literal_token(*value_kind, value)
                        .expect("generous limits"),
                );
            }
            CheckedTerm::Aggregate { members, .. } => {
                key.push(Token::Open);
                for member in members {
                    recursive_term(graph, member, key)?;
                }
                key.push(Token::Close);
            }
            CheckedTerm::Binding { name, value, .. } => {
                key.push(Token::Text(name.as_ref().into()));
                recursive_term(graph, value, key)?;
            }
            CheckedTerm::Application {
                operation,
                arguments,
                ..
            } => {
                let identity = serde_json::to_value(operation)
                    .ok()
                    .and_then(|record| record["identity"].as_str().map(Box::from))
                    .unwrap_or_default();
                key.push(Token::Text(identity));
                key.push(Token::Open);
                for argument in arguments {
                    recursive_term(graph, argument, key)?;
                }
                key.push(Token::Close);
            }
            CheckedTerm::OperationAnchorBody(body) => {
                key.push(Token::Open);
                for member in &body.members {
                    recursive_term(graph, member, key)?;
                }
                key.push(Token::Close);
            }
            _ => return Err(OrderFault::Malformed),
        }
        Ok(())
    }

    /// The iterative key equals the recursive form's key and refusal on
    /// ordinary terms: references, literals, aggregates, bindings, a
    /// dangling reference and a refused form, with the partial key of a
    /// refusal included.
    #[trace("FSpec-FR-322-AC-265")]
    #[test]
    fn term_key_matches_the_recursive_form() {
        let nodes = [node_with(
            1,
            "place",
            CheckedTerm::aggregate(vec![CheckedTerm::literal_text(
                crate::term_scan::deep::id(50),
                "p",
            )]),
        )];
        let source_map: [CheckedSourceMapEntry; 0] = [];
        let (bounds, storage) = crate::emit::tests::execution();
        let graph = Graph::new(&nodes, &source_map, &bounds, &storage);
        let ordinary = CheckedTerm::aggregate(vec![
            CheckedTerm::reference(crate::term_scan::deep::id(1)),
            CheckedTerm::binding(
                "a",
                CheckedTerm::aggregate(vec![
                    CheckedTerm::literal_text(crate::term_scan::deep::id(51), "x"),
                    CheckedTerm::literal_rational(crate::term_scan::deep::id(52), "1/2"),
                ]),
            ),
        ]);
        let dangling = CheckedTerm::aggregate(vec![
            CheckedTerm::literal_text(crate::term_scan::deep::id(51), "x"),
            CheckedTerm::reference(crate::term_scan::deep::id(99)),
            CheckedTerm::literal_text(crate::term_scan::deep::id(51), "never"),
        ]);
        let refused = CheckedTerm::aggregate(vec![
            CheckedTerm::literal_text(crate::term_scan::deep::id(51), "x"),
            CheckedTerm::ModelCorrespondence {
                literal_types: Vec::new(),
                members: Vec::new(),
            },
        ]);
        let application = application(
            "add",
            vec![
                CheckedTerm::literal_text(crate::term_scan::deep::id(51), "x"),
                CheckedTerm::reference(crate::term_scan::deep::id(1)),
            ],
        );
        let anchor = CheckedTerm::OperationAnchorBody(Box::new(
            filament_contract_model::CheckedOperationAnchorBody {
                members: [
                    CheckedTerm::reference(crate::term_scan::deep::id(1)),
                    application.clone(),
                    CheckedTerm::binding(
                        "f",
                        CheckedTerm::literal_text(crate::term_scan::deep::id(51), "y"),
                    ),
                ],
                execution_point: None,
            },
        ));
        for term in [ordinary, dangling, refused, application, anchor] {
            let (mut expected, mut actual) = (Vec::new(), Vec::new());
            let want = recursive_term(&graph, &term, &mut expected);
            let got = term_key(&graph, &term, &mut actual);
            assert_eq!(got, want);
            assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
        }
    }

    /// An application of the operation `identity` to `arguments`.
    fn application(identity: &str, arguments: Vec<CheckedTerm>) -> CheckedTerm {
        let operation = filament_contract_model::CheckedApplicationOperation::from_test_fixture(
            filament_contract_model::CheckedApplicationOperationFixture {
                identity: Some(identity.into()),
                ..Default::default()
            },
        )
        .expect("a valid test operation");
        CheckedTerm::Application {
            operator: filament_contract_model::ApplicationOperator::Call,
            operation,
            result_type: crate::term_scan::deep::id(60),
            arguments,
            temporal_profile: None,
        }
    }

    /// A node reached twice is not a cycle: leaving a node frees it, so a
    /// term that references one finished node twice, and a diamond
    /// (A to B and C, both to D), key as the recursive form does.
    #[trace("FSpec-FR-322-AC-265")]
    #[test]
    fn term_key_accepts_a_shared_node_and_a_diamond() {
        use crate::term_scan::deep::id;
        let nodes = [
            node_with(
                1,
                "a",
                CheckedTerm::aggregate(vec![
                    CheckedTerm::reference(id(2)),
                    CheckedTerm::reference(id(3)),
                ]),
            ),
            node_with(2, "b", CheckedTerm::reference(id(4))),
            node_with(3, "c", CheckedTerm::reference(id(4))),
            node_with(4, "d", CheckedTerm::literal_text(id(50), "end")),
        ];
        let source_map: [CheckedSourceMapEntry; 0] = [];
        let (bounds, storage) = crate::emit::tests::execution();
        let graph = Graph::new(&nodes, &source_map, &bounds, &storage);
        let twice = CheckedTerm::aggregate(vec![
            CheckedTerm::reference(id(4)),
            CheckedTerm::reference(id(4)),
        ]);
        let diamond = CheckedTerm::reference(id(1));
        for term in [twice, diamond] {
            let (mut expected, mut actual) = (Vec::new(), Vec::new());
            assert_eq!(recursive_term(&graph, &term, &mut expected), Ok(()));
            assert_eq!(term_key(&graph, &term, &mut actual), Ok(()));
            assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
        }
    }

    /// A term 100,000 levels deep is keyed on a 512 KiB stack, with no
    /// depth refusal, and its key closes every level it opened.
    #[test]
    fn term_key_walks_a_deep_term_on_a_small_stack() {
        use crate::term_scan::deep::{aggregate_chain, binding_chain, id, on_small_stack, DEPTH};
        on_small_stack(|| {
            let leaf = CheckedTerm::literal_text(id(51), "leaf");
            let term = aggregate_chain(DEPTH, binding_chain(DEPTH, "b", leaf));
            let nodes: [CheckedSemanticNodeV2; 0] = [];
            let source_map: [CheckedSourceMapEntry; 0] = [];
            let (bounds, storage) = crate::emit::tests::execution();
            let graph = Graph::new(&nodes, &source_map, &bounds, &storage);
            let mut key = Vec::new();
            assert_eq!(term_key(&graph, &term, &mut key), Ok(()));
            let opens = key.iter().filter(|t| matches!(t, Token::Open)).count();
            let closes = key.iter().filter(|t| matches!(t, Token::Close)).count();
            assert_eq!((opens, closes), (DEPTH, DEPTH));
            assert_eq!(key.len(), 2 * DEPTH + DEPTH + 2);
            assert!(key
                .iter()
                .any(|t| matches!(t, Token::Text(value) if &**value == "leaf")));
            crate::term_scan::deep::dismantle(term);
        });
    }

    /// A reference chain 100,000 nodes long is keyed on a small stack, and a
    /// reference cycle is `Malformed`, where it once ran to the depth guard.
    #[test]
    fn term_key_follows_a_long_reference_chain_and_refuses_a_cycle() {
        use crate::term_scan::deep::{id, on_small_stack, DEPTH};
        on_small_stack(|| {
            let mut nodes: Vec<CheckedSemanticNodeV2> = (1..DEPTH as u64)
                .map(|n| node_with(n, "place", CheckedTerm::reference(id(n + 1))))
                .collect();
            nodes.push(node_with(
                DEPTH as u64,
                "place",
                CheckedTerm::literal_text(id(DEPTH as u64 + 1), "end"),
            ));
            let source_map: [CheckedSourceMapEntry; 0] = [];
            let (bounds, storage) = crate::emit::tests::execution();
            let graph = Graph::new(&nodes, &source_map, &bounds, &storage);
            let mut key = Vec::new();
            let start = CheckedTerm::reference(id(1));
            assert_eq!(term_key(&graph, &start, &mut key), Ok(()));
            assert_eq!(key.len(), DEPTH * 3 + 2);

            let cycle = [
                node_with(1, "place", CheckedTerm::reference(id(2))),
                node_with(2, "place", CheckedTerm::reference(id(1))),
            ];
            let (bounds, storage) = crate::emit::tests::execution();
            let graph = Graph::new(&cycle, &source_map, &bounds, &storage);
            assert_eq!(
                term_key(&graph, &start, &mut Vec::new()),
                Err(OrderFault::Malformed)
            );
        });
    }

    /// Replay each case of `cases` on its fixture. IR's reader enforces
    /// declared order: an ordered case is admitted and its typed graph is in
    /// order; a refused case is refused `invalid_semantic_graph` at the
    /// case's locus.
    fn replay(cases: &[Value], selected: impl Fn(&Value) -> bool) {
        let (bounds, storage) = crate::emit::tests::execution();
        let mut replayed = 0;
        for case in cases.iter().filter(|case| selected(case)) {
            let id = &case["id"];
            let fixture = case["fixture"]
                .as_str()
                .unwrap_or("fixtures/positive-timed-clause-nodes.json");
            let outcome = crate::read::internal::test_support::reader_fixtures::read_fixture_graph(
                fixture,
                case.get("patch"),
            );
            if case["schema"] == "invalid" && case.get("expected").is_none() {
                let Err(FixtureSupportError::Admission { code, locus }) = outcome else {
                    panic!("{id}: expected a typed refusal");
                };
                assert_eq!(
                    code,
                    filament_contract_model::CheckedPackageRefusalCode::InvalidSemanticGraph,
                    "{id}"
                );
                assert!(
                    locus
                        .as_deref()
                        .is_some_and(|pointer| { pointer.starts_with("/semantic_graph/nodes/70") }),
                    "{id} refuses at the execution point node, got {locus:?}"
                );
                replayed += 1;
                continue;
            }
            match (case["expected"].as_str(), outcome) {
                (Some("admitted"), Ok((nodes, source_map))) => {
                    let found = first_out_of_order(&nodes, &source_map, &bounds, &storage)
                        .unwrap_or_else(|fault| panic!("{id}: {fault:?}"));
                    assert_eq!(found, None, "{id} is in declared order");
                }
                (Some("admitted"), Err(refusal)) => panic!("{id} is admitted: {refusal:?}"),
                (_, Err(FixtureSupportError::Admission { code, locus })) => {
                    let expected_code = serde_json::from_value::<
                        filament_contract_model::CheckedPackageRefusalCode,
                    >(case["expected_code"].clone())
                    .unwrap_or_else(|_| panic!("{id}: unrecognized refusal code"));
                    assert_eq!(code, expected_code, "{id}");
                    assert_eq!(
                        locus.as_deref(),
                        case["locus"].as_str(),
                        "{id} refuses at its locus"
                    );
                }
                (_, Err(refusal)) => panic!("{id}: fixture setup failed: {refusal:?}"),
                (_, Ok(_)) => panic!("{id} is refused"),
            }
            replayed += 1;
        }
        assert!(replayed > 0, "the vectors publish order cases");
    }

    /// FSpec FR-322-AC-260 (TC-367 CK-30): the slot vectors' `AO-01`..`AO-10`
    /// are in declared order exactly where published, the first member out
    /// of order at each refused case's locus: by minimum source region, then
    /// by the place path key for places of one region.
    #[trace("FSpec-FR-322-AC-260", "FSpec-TC-367")]
    #[test]
    fn conformance_the_aggregate_order_vectors_replay() {
        let (_view, directory) = proposals();
        let vectors = read(&directory.join("timed-slot-selector-vectors.json"));
        let cases = vectors["aggregate_order"]["cases"]
            .as_array()
            .expect("AO cases");
        replay(cases, |_| true);
    }

    /// FSpec FR-322-AC-265 (TC-367 CK-36): clause member-key cases and
    /// quantified binder vectors replay, including admitted guard/invariant
    /// binders and the published typed refusals.
    #[trace("FSpec-FR-322-AC-265", "FSpec-TC-367")]
    #[trace("FSpec-FR-322-AC-295")]
    #[test]
    fn conformance_the_clause_member_key_vectors_replay() {
        let (_view, directory) = proposals();
        let vectors = read(&directory.join("timed-clause-node-vectors.json"));
        let cases = vectors["cases"].as_array().expect("CL cases");
        replay(cases, |case| {
            // CL-65/CL-66 belong to FR-322-AC-484; their reader refusal is
            // tracked by QSL-2769, outside this member-key-order probe.
            case["rule"]
                .as_str()
                .is_some_and(|rule| rule.contains("AC-265") || rule.contains("AC-295"))
        });
    }

    /// FSpec FR-322 "Aggregate order": the producer writes the declared
    /// order whatever order the members were collected in. The clause
    /// package with every ordered list reversed is put back in the
    /// published order.
    #[trace("FSpec-FR-322-AC-260", "FSpec-FR-322-AC-265")]
    #[test]
    fn the_producer_writes_the_declared_order() {
        let (bounds, storage) = crate::emit::tests::execution();
        for fixture in [
            "fixtures/positive-timed-clause-nodes.json",
            "fixtures/positive-timed-slot-nodes.json",
        ] {
            let (published, source_map) = graph(fixture, None);
            let mut nodes = published.clone();
            for (index, pointer, first, _) in aggregates(&published) {
                let list = aggregate_at(&mut nodes[index].body, &pointer).expect("an aggregate");
                list[first..].reverse();
            }
            assert_ne!(nodes, published, "{fixture}: some list moved");
            assert!(
                matches!(
                    order_timed_aggregates(&mut nodes, &source_map, &bounds, &storage),
                    Ok(true)
                ),
                "{fixture}"
            );
            assert_eq!(
                nodes, published,
                "{fixture}: the published order is restored"
            );
            assert!(
                matches!(
                    order_timed_aggregates(&mut nodes, &source_map, &bounds, &storage),
                    Ok(false)
                ),
                "{fixture}: an ordered package does not move"
            );
        }
    }
}
