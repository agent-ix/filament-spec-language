// SPDX-License-Identifier: AGPL-3.0-or-later
//! The binders an expression introduces itself (FR-390 "Selection and supply
//! admission", rule 3).
//!
//! A `let`, a collection query (`map`, `filter`, `forall`, `exists`, `count`,
//! `sum`, `only`, `flat_map`, `fold`, `reduce`) and a `case` arm each open a scope. Within that scope the binder they
//! name hides every other binder of the same name, so a `value`/`parameter`
//! node reached under it is the introduced binder and is not a source of the
//! slot. This module walks the admitted terms with that scoping, and the slot's
//! source discovery and the reader's binder choice both use the one walk.

use ix_trace_rs::implements;

use std::collections::BTreeSet;
use std::rc::Rc;

use filament_contract_model::{CheckedNodeId, CheckedSemanticNodeV2, CheckedTerm};

/// The binders in force at a point of a walk: the names `let` and collection
/// queries bound, and the nodes `case` arms bound.
#[derive(Clone, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct Shadow<'w> {
    names: BTreeSet<String>,
    nodes: NodeSet<'w>,
}

/// The ordinary route keeps its original tree. The paid route stores the
/// same sorted, unique native IDs without invoking an unfunded raw-ID Ord.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum NodeSet<'w> {
    Existing(BTreeSet<&'w CheckedNodeId>),
    Caller(Vec<&'w CheckedNodeId>),
}

impl Default for NodeSet<'_> {
    #[implements("FR-226-AC-13")]
    fn default() -> Self {
        Self::Existing(BTreeSet::new())
    }
}

impl<'w> NodeSet<'w> {
    #[implements("FR-226-AC-13")]
    fn iter(&self) -> impl Iterator<Item = &'w CheckedNodeId> + '_ {
        let (existing, caller) = match self {
            Self::Existing(ids) => (Some(ids.iter()), None),
            Self::Caller(ids) => (None, Some(ids.iter())),
        };
        existing
            .into_iter()
            .flatten()
            .copied()
            .chain(caller.into_iter().flatten().copied())
    }
}

enum Seen<'w> {
    Existing(BTreeSet<(&'w CheckedNodeId, Shadow<'w>)>),
    Caller(Vec<(&'w CheckedNodeId, Shadow<'w>)>),
}

/// The scopes an application opens.
enum Opening<'t> {
    /// `let`: the bound value is outside the scope, the body inside.
    Let {
        name: &'t str,
        binder: Option<&'t CheckedNodeId>,
        value: &'t CheckedTerm,
        body: &'t CheckedTerm,
    },
    Query(Query<'t>),
    /// `seq`: the two bounds are outside the scope, the body inside.
    Seq {
        bounds: [&'t CheckedTerm; 2],
        name: &'t str,
        body: &'t CheckedTerm,
    },
    /// `case`: the scrutinee is outside, each arm's binders and body inside.
    Case(&'t [CheckedTerm]),
    /// No scope.
    None,
}

/// Source and seed are outside both bindings. Only the step sees the
/// accumulator and element for a fold or reduction.
struct Query<'t> {
    source: &'t CheckedTerm,
    name: &'t str,
    element: Option<&'t str>,
    body: &'t CheckedTerm,
    seed: Option<&'t CheckedTerm>,
}

/// Whether `name` is the checker's reserved name of the operand binders an
/// IEEE ordering lowers to.
///
/// `#[string_edge]`: binder names are the admitted wire's fixed vocabulary.
#[ix_trace_rs::string_edge]
pub(crate) fn is_ieee_operand(name: &str) -> bool {
    name == "#ieee_operand"
}

/// The accumulator holds a group with one named leaf, the element binding.
#[implements("FR-390-AC-41", "FR-940-AC-86")]
pub(crate) fn fold_binding(value: &CheckedTerm) -> Option<&CheckedTerm> {
    let CheckedTerm::Aggregate { members, .. } = value else {
        return None;
    };
    let [element] = members.as_slice() else {
        return None;
    };
    Some(element)
}

/// `#[string_edge]`: operation identities are the admitted wire's fixed
/// operation vocabulary.
#[ix_trace_rs::string_edge]
#[implements("FR-390-AC-41", "FR-940-AC-86")]
fn opening<'t>(identity: Option<&str>, arguments: &'t [CheckedTerm]) -> Opening<'t> {
    use crate::reader_protocol_projection::operation::{resolve, Collection, Operation};
    match (identity, arguments) {
        (
            Some("filament.op.control.let"),
            [CheckedTerm::Binding {
                name,
                binder,
                value,
            }, body],
        ) => Opening::Let {
            name: name.as_ref(),
            binder: binder.as_ref(),
            value,
            body,
        },
        (Some("filament.op.control.case"), [_, ..]) => Opening::Case(arguments),
        (Some(identity), [source, CheckedTerm::Binding { name, value, .. }, rest @ ..]) => {
            let Some(Operation::Collection(kind)) = resolve(identity) else {
                return Opening::None;
            };
            use Collection::*;
            let (element, body, seed) = match (kind, rest, value.as_ref()) {
                (Map | FlatMap | Filter | Forall | Exists | Count | Sum | Only, [], body) => {
                    (None, body, None)
                }
                (Fold, [_], group) | (Reduce, [], group) => {
                    let Some(CheckedTerm::Binding { name, value, .. }) = fold_binding(group) else {
                        return Opening::None;
                    };
                    (Some(name.as_ref()), value.as_ref(), rest.first())
                }
                _ => return Opening::None,
            };
            Opening::Query(Query {
                source,
                name: name.as_ref(),
                element,
                body,
                seed,
            })
        }
        (
            Some("filament.op.collection.seq"),
            [low, high, CheckedTerm::Binding { name, value, .. }],
        ) => Opening::Seq {
            bounds: [low, high],
            name: name.as_ref(),
            body: value,
        },
        _ => Opening::None,
    }
}

/// What a walk reports: each parameter node reached outside every scope that
/// hides it.
pub(crate) type OnParameter<'a, 'w> = dyn FnMut(&'w CheckedSemanticNodeV2) + 'a;

/// The lookup of a node by id.
pub(crate) type Lookup<'a, 'w> = dyn Fn(&CheckedNodeId) -> Option<&'w CheckedSemanticNodeV2> + 'a;

// This private capability selects the existing ordinary walk or borrows the
// actual caller. It creates no allowance, work scope, defaults or counter.
enum BinderProvision<'budget> {
    Existing,
    Caller(&'budget mut dyn filament_exact::IntegerDecimalBudget),
    Input {
        native: &'budget dyn crate::reader_protocol_projection::native_index::NativeLookup,
        failure: &'budget std::cell::RefCell<Option<crate::reader_protocol_projection::BuildError>>,
    },
    Native {
        budget: &'budget mut filament_contract_model::NativeJoinBudget,
        locus: filament_contract_model::NativeJoinLocus,
    },
}

impl BinderProvision<'_> {
    #[implements("FR-226-AC-13")]
    fn work(&mut self, amount: usize) -> Result<(), crate::wire_id::WireGraphPreparationError> {
        use crate::wire_id::WireGraphPreparationError as Error;
        if let Self::Input { native, failure } = self {
            native
                .work(amount)
                .map_err(|original| retain_input_failure(failure, original.into()))?;
        }
        if let Self::Caller(budget) = self {
            budget
                .work(u64::try_from(amount).map_err(|_| Error::SizeOverflow)?)
                .map_err(|_| Error::Denied)?;
        }
        if let Self::Native { budget, locus } = self {
            crate::native_row::work(budget, *locus, amount as u128).map_err(|_| Error::Denied)?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn storage(
        &mut self,
        bytes: usize,
        logical: usize,
    ) -> Result<(), crate::wire_id::WireGraphPreparationError> {
        if let Self::Input { native, failure } = self {
            native
                .storage(logical, bytes)
                .map_err(|original| retain_input_failure(failure, original.into()))?;
            native
                .permit(bytes)
                .map_err(|original| retain_input_failure(failure, original.into()))?;
        }
        if let Self::Caller(budget) = self {
            budget
                .reserve(bytes)
                .map_err(|_| crate::wire_id::WireGraphPreparationError::Denied)?;
        }
        if let Self::Native { budget, locus } = self {
            budget
                .accounted_charge(
                    filament_contract_model::NativeJoinChargeKind::Storage,
                    logical as u128,
                    *locus,
                )
                .map_err(|_| crate::wire_id::WireGraphPreparationError::Denied)?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn room<T>(
        &mut self,
        values: &mut Vec<T>,
    ) -> Result<(), crate::wire_id::WireGraphPreparationError> {
        if matches!(self, Self::Existing) {
            values.reserve(1);
            return Ok(());
        }
        self.work(1)?;
        match self {
            Self::Native { budget, locus } => crate::native_row::items(budget, *locus, 1)
                .map_err(|_| crate::wire_id::WireGraphPreparationError::Denied)?,
            Self::Caller(_) | Self::Input { .. } | Self::Existing => {
                self.storage(std::mem::size_of::<T>(), 1)?
            }
        }
        values.try_reserve_exact(1)?;
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn id<'w>(
        &mut self,
        id: &'w CheckedNodeId,
    ) -> Result<&'w CheckedNodeId, crate::wire_id::WireGraphPreparationError> {
        self.work(1)?;
        Ok(id)
    }
    #[implements("FR-226-AC-13")]
    fn text(&mut self, text: &str) -> Result<String, crate::wire_id::WireGraphPreparationError> {
        if matches!(self, Self::Existing) {
            return Ok(text.to_owned());
        }
        self.work(text.len())?;
        self.storage(text.len(), 1 + text.len())?;
        let mut copy = String::new();
        copy.try_reserve_exact(text.len())?;
        copy.push_str(text);
        Ok(copy)
    }
    #[implements("FR-226-AC-13")]
    fn reference<'w>(
        &mut self,
        shadow: &Rc<Shadow<'w>>,
    ) -> Result<Rc<Shadow<'w>>, crate::wire_id::WireGraphPreparationError> {
        self.storage(8, 1)?;
        Ok(Rc::clone(shadow))
    }
    #[implements("FR-226-AC-13")]
    fn shadow<'w>(
        &mut self,
        shadow: Shadow<'w>,
    ) -> Result<Rc<Shadow<'w>>, crate::wire_id::WireGraphPreparationError> {
        self.storage(256, 1)?;
        self.storage(8, 1)?;
        Ok(Rc::new(shadow))
    }
    #[implements("FR-226-AC-13")]
    fn copy_shadow<'w>(
        &mut self,
        shadow: &Shadow<'w>,
    ) -> Result<Shadow<'w>, crate::wire_id::WireGraphPreparationError> {
        if matches!(self, Self::Existing) {
            return Ok(shadow.clone());
        }
        let mut result = Shadow {
            names: BTreeSet::new(),
            nodes: self.empty_ids(),
        };
        for name in &shadow.names {
            self.work(1)?;
            let name = self.text(name)?;
            self.name_comparisons(&name, result.names.len())?;
            self.storage(256, 1)?;
            result.names.insert(name);
        }
        for node in shadow.nodes.iter() {
            self.work(1)?;
            self.insert_id(&mut result.nodes, node)?;
        }
        Ok(result)
    }
    #[implements("FR-226-AC-13")]
    fn name_comparisons(
        &mut self,
        name: &str,
        entries: usize,
    ) -> Result<(), crate::wire_id::WireGraphPreparationError> {
        if matches!(self, Self::Existing) {
            return Ok(());
        }
        for _ in 0..entries {
            self.work(name.len())?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn empty_ids<'w>(&self) -> NodeSet<'w> {
        match self {
            Self::Existing => NodeSet::default(),
            Self::Caller(_) | Self::Input { .. } | Self::Native { .. } => {
                NodeSet::Caller(Vec::new())
            }
        }
    }
    #[implements("FR-226-AC-13")]
    fn empty_seen<'w>(&self) -> Seen<'w> {
        match self {
            Self::Existing => Seen::Existing(BTreeSet::new()),
            Self::Caller(_) | Self::Input { .. } | Self::Native { .. } => Seen::Caller(Vec::new()),
        }
    }
    #[implements("FR-226-AC-13")]
    fn compare_ids(
        &mut self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> WalkResult<std::cmp::Ordering> {
        match self {
            Self::Existing => Ok(left.cmp(right)),
            Self::Input { native, failure } => native
                .compare_ids(left, right)
                .map_err(|original| retain_input_failure(failure, original.into())),
            Self::Caller(budget) => {
                crate::reader_protocol_projection::compare_node_ids(left, right, *budget)
            }
            Self::Native { .. } => {
                let locus = match self {
                    Self::Native { locus, .. } => *locus,
                    _ => unreachable!(),
                };
                filament_contract_model::with_checked_node_order(
                    &[left, right],
                    self,
                    locus,
                    |index, budget| {
                        let left = index
                            .rank_at(0, budget, locus)?
                            .expect("first original input");
                        let right = index
                            .rank_at(1, budget, locus)?
                            .expect("second original input");
                        Ok(left.cmp(&right))
                    },
                )
                .map_err(|error| match error {
                    filament_contract_model::CheckedNodeComparisonError::Budget(error) => error,
                    filament_contract_model::CheckedNodeComparisonError::Allocation {
                        requested,
                        source,
                    } => crate::wire_id::WireGraphPreparationError::NativeAllocation {
                        requested,
                        source,
                    },
                })
            }
        }
    }
    #[implements("FR-226-AC-13")]
    fn position(
        &mut self,
        ids: &[&CheckedNodeId],
        id: &CheckedNodeId,
    ) -> WalkResult<Result<usize, usize>> {
        let (mut low, mut high) = (0, ids.len());
        while low < high {
            self.work(1)?;
            let mid = low + (high - low) / 2;
            match self.compare_ids(ids[mid], id)? {
                std::cmp::Ordering::Less => low = mid + 1,
                std::cmp::Ordering::Equal => return Ok(Ok(mid)),
                std::cmp::Ordering::Greater => high = mid,
            }
        }
        Ok(Err(low))
    }
    #[implements("FR-226-AC-13")]
    fn contains_id(&mut self, ids: &NodeSet, id: &CheckedNodeId) -> WalkResult<bool> {
        match ids {
            NodeSet::Existing(ids) => Ok(ids.contains(id)),
            NodeSet::Caller(ids) => Ok(self.position(ids, id)?.is_ok()),
        }
    }
    #[implements("FR-226-AC-13")]
    fn insert_owned_id<'w>(
        &mut self,
        ids: &mut NodeSet<'w>,
        id: &'w CheckedNodeId,
    ) -> WalkResult<()> {
        match ids {
            NodeSet::Existing(ids) => {
                ids.insert(id);
            }
            NodeSet::Caller(ids) => {
                if let Err(at) = self.position(ids, id)? {
                    self.room(ids)?;
                    // Actual initialized entries moved by Vec::insert.
                    self.work(ids.len() - at)?;
                    ids.insert(at, id);
                }
            }
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn insert_id<'w>(&mut self, ids: &mut NodeSet<'w>, id: &'w CheckedNodeId) -> WalkResult<()> {
        self.work(1)?;
        if self.contains_id(ids, id)? {
            return Ok(());
        }
        let id = self.id(id)?;
        if matches!(ids, NodeSet::Existing(_)) {
            self.storage(256, 1)?;
        }
        self.insert_owned_id(ids, id)
    }
    #[implements("FR-226-AC-13")]
    fn shadows_equal(&mut self, left: &Shadow, right: &Shadow) -> WalkResult<bool> {
        self.work(1)?;
        if left.names.len() != right.names.len() {
            return Ok(false);
        }
        for (left, right) in left.names.iter().zip(&right.names) {
            self.work(left.len())?;
            self.work(right.len())?;
            if left != right {
                return Ok(false);
            }
        }
        let mut left = left.nodes.iter();
        let mut right = right.nodes.iter();
        loop {
            self.work(1)?;
            match (left.next(), right.next()) {
                (None, None) => return Ok(true),
                (Some(left), Some(right)) if self.compare_ids(left, right)?.is_eq() => {}
                _ => return Ok(false),
            }
        }
    }
    #[implements("FR-226-AC-13")]
    fn insert_seen<'w>(
        &mut self,
        seen: &mut Seen<'w>,
        id: &'w CheckedNodeId,
        shadow: Shadow<'w>,
    ) -> WalkResult<bool> {
        match seen {
            Seen::Existing(seen) => Ok(seen.insert((id, shadow))),
            Seen::Caller(seen) => {
                for (held_id, held_shadow) in seen.iter() {
                    self.work(1)?;
                    if self.compare_ids(held_id, id)?.is_eq()
                        && self.shadows_equal(held_shadow, &shadow)?
                    {
                        return Ok(false);
                    }
                }
                self.room(seen)?;
                seen.push((id, shadow));
                Ok(true)
            }
        }
    }
}
type WalkResult<T> = Result<T, crate::wire_id::WireGraphPreparationError>;

#[implements("FR-226-AC-13")]
pub(crate) fn compare_ids_native(
    left: &CheckedNodeId,
    right: &CheckedNodeId,
    budget: &mut filament_contract_model::NativeJoinBudget,
    locus: filament_contract_model::NativeJoinLocus,
) -> WalkResult<std::cmp::Ordering> {
    BinderProvision::Native { budget, locus }.compare_ids(left, right)
}

impl filament_contract_model::CheckedTraversalBudget for BinderProvision<'_> {
    type Error = crate::wire_id::WireGraphPreparationError;

    #[implements("FR-226-AC-13")]
    fn charge(
        &mut self,
        event: filament_contract_model::CheckedTraversalCharge,
    ) -> Result<(), Self::Error> {
        use filament_contract_model::{CheckedTraversalCharge, NativeJoinChargeKind};
        let Self::Native { budget, .. } = self else {
            unreachable!("native node ordering borrows the native provision")
        };
        let (kind, amount, locus) = match event {
            CheckedTraversalCharge::Work { units, locus } => {
                (NativeJoinChargeKind::Work, units, locus)
            }
            CheckedTraversalCharge::Storage { footprint, locus } => (
                NativeJoinChargeKind::Storage,
                footprint.logical_units,
                locus,
            ),
            CheckedTraversalCharge::AllocationReservation { locus, .. } => {
                (NativeJoinChargeKind::Work, 0, locus)
            }
        };
        budget
            .accounted_charge(kind, amount, locus)
            .map_err(|_| Self::Error::Denied)
    }
}

/// Run the same scope machine on the original native logical-unit ledger.
/// A denied marker retains the exact unpaid charge on this supplied owner.
#[implements("FR-226-AC-13", "FR-337-AC-12")]
pub(crate) fn reach_term_native<'w, E>(
    lookup: &mut impl FnMut(
        &CheckedNodeId,
        &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<Option<&'w CheckedSemanticNodeV2>, E>,
    start: &CheckedTerm,
    watch: Option<&str>,
    report: &mut impl FnMut(
        &'w CheckedSemanticNodeV2,
        &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<(), E>,
    budget: &mut filament_contract_model::NativeJoinBudget,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(), E>
where
    E: From<crate::wire_id::WireGraphPreparationError>,
{
    let mut provision = BinderProvision::Native { budget, locus };
    let mut lookup = |id: &CheckedNodeId, provision: &mut BinderProvision<'_>| {
        let BinderProvision::Native { budget, .. } = provision else {
            unreachable!()
        };
        lookup(id, budget)
    };
    let mut report = |node, provision: &mut BinderProvision<'_>| {
        let BinderProvision::Native { budget, .. } = provision else {
            unreachable!()
        };
        report(node, budget)
    };
    reach_term_using(&mut lookup, start, watch, &mut report, &mut provision)
}

type AdmittedLookup<'a, 'w, 'budget, E> = dyn FnMut(
        &CheckedNodeId,
        &mut BinderProvision<'budget>,
    ) -> Result<Option<&'w CheckedSemanticNodeV2>, E>
    + 'a;

#[implements("FR-752-AC-26")]
pub(crate) fn reach_term_input<'w>(
    lookup: &mut impl FnMut(
        &CheckedNodeId,
    ) -> Result<
        Option<&'w CheckedSemanticNodeV2>,
        crate::reader_protocol_projection::BuildError,
    >,
    start: &CheckedTerm,
    watch: Option<&str>,
    report: &mut impl FnMut(
        &'w CheckedSemanticNodeV2,
    ) -> Result<(), crate::reader_protocol_projection::BuildError>,
    native: &dyn crate::reader_protocol_projection::native_index::NativeLookup,
) -> Result<(), crate::reader_protocol_projection::BuildError> {
    use crate::reader_protocol_projection::BuildError;
    let failure = std::cell::RefCell::new(None);
    let result = reach_term_using(
        &mut |id, _| lookup(id).map_err(|original| retain_input_failure(&failure, original)),
        start,
        watch,
        &mut |node, _| report(node).map_err(|original| retain_input_failure(&failure, original)),
        &mut BinderProvision::Input {
            native,
            failure: &failure,
        },
    );
    if let Some(original) = failure.into_inner() {
        return Err(original);
    }
    result.map_err(|original| {
        if matches!(original, crate::wire_id::WireGraphPreparationError::Denied) {
            BuildError::Preparation
        } else {
            native.codec_failure(original).into()
        }
    })
}

#[implements("FR-752-AC-26")]
fn retain_input_failure(
    slot: &std::cell::RefCell<Option<crate::reader_protocol_projection::BuildError>>,
    original: crate::reader_protocol_projection::BuildError,
) -> crate::wire_id::WireGraphPreparationError {
    let mut failure = slot.borrow_mut();
    if failure.is_none() {
        *failure = Some(original);
    }
    crate::wire_id::WireGraphPreparationError::Denied
}
type AdmittedParameter<'a, 'w, 'budget, E> =
    dyn FnMut(&'w CheckedSemanticNodeV2, &mut BinderProvision<'budget>) -> Result<(), E> + 'a;

struct Walk<'a, 'w, 'budget, E> {
    watch: Option<&'a str>,
    lookup: &'a mut AdmittedLookup<'a, 'w, 'budget, E>,
    on_parameter: &'a mut AdmittedParameter<'a, 'w, 'budget, E>,
    provision: &'a mut BinderProvision<'budget>,
    seen: Seen<'a>,
}

/// The existing ordinary scope walk, using the same implementation as the
/// caller-funded sibling and preserving its existing unmetered contract.
#[implements("FR-226-AC-13")]
pub(crate) fn reach_term<'a, 'w>(
    lookup: &'a Lookup<'a, 'w>,
    start: &CheckedTerm,
    watch: Option<&'a str>,
    on_parameter: &'a mut OnParameter<'a, 'w>,
) {
    let mut provision = BinderProvision::Existing;
    let mut lookup = |id: &CheckedNodeId, _: &mut BinderProvision<'_>| Ok(lookup(id));
    let mut report = |node, _: &mut BinderProvision<'_>| {
        on_parameter(node);
        Ok(())
    };
    let result: WalkResult<()> =
        reach_term_using(&mut lookup, start, watch, &mut report, &mut provision);
    result.expect("the original unmetered binder walk has no admission refusal");
}

/// Borrow the actual caller at every lookup/report and before every original
/// worklist, scope or copied-id allocation. No budget is constructed here.
/// The caller's callbacks can use the same original native node-rank index.
///
/// # Errors
/// The exact callback error or caller/native storage refusal, without turning
/// a missing lookup into an unsupported/error policy.
#[implements("FR-226-AC-13")]
pub(crate) fn reach_term_with<'w, E>(
    lookup: &mut impl FnMut(
        &CheckedNodeId,
        &mut dyn filament_exact::IntegerDecimalBudget,
    ) -> Result<Option<&'w CheckedSemanticNodeV2>, E>,
    start: &CheckedTerm,
    watch: Option<&str>,
    on_parameter: &mut impl FnMut(
        &'w CheckedSemanticNodeV2,
        &mut dyn filament_exact::IntegerDecimalBudget,
    ) -> Result<(), E>,
    budget: &mut dyn filament_exact::IntegerDecimalBudget,
) -> Result<(), E>
where
    E: From<crate::wire_id::WireGraphPreparationError>,
{
    let mut provision = BinderProvision::Caller(budget);
    let mut lookup = |id: &CheckedNodeId, provision: &mut BinderProvision<'_>| {
        let BinderProvision::Caller(budget) = provision else {
            unreachable!("the funded entry always retains its actual caller");
        };
        lookup(id, *budget)
    };
    let mut report = |node, provision: &mut BinderProvision<'_>| {
        let BinderProvision::Caller(budget) = provision else {
            unreachable!("the funded entry always retains its actual caller");
        };
        on_parameter(node, *budget)
    };
    reach_term_using(&mut lookup, start, watch, &mut report, &mut provision)
}

#[implements("FR-226-AC-13")]
fn reach_term_using<'a, 'w: 'a, 'budget, E>(
    lookup: &'a mut AdmittedLookup<'a, 'w, 'budget, E>,
    start: &'a CheckedTerm,
    watch: Option<&'a str>,
    on_parameter: &'a mut AdmittedParameter<'a, 'w, 'budget, E>,
    provision: &'a mut BinderProvision<'budget>,
) -> Result<(), E>
where
    E: From<crate::wire_id::WireGraphPreparationError>,
{
    let root = provision.shadow(Shadow {
        names: BTreeSet::new(),
        nodes: provision.empty_ids(),
    })?;
    let seen = provision.empty_seen();
    let mut walk = Walk {
        watch,
        lookup,
        on_parameter,
        provision,
        seen,
    };
    let mut pending = Vec::new();
    let mut covered = walk.provision.empty_ids();
    walk.term(start, &root, &mut covered, &mut pending)?;
    while let Some((id, shadow)) = pending.pop() {
        walk.provision.work(1)?;
        walk.node(id, &shadow, &mut pending)?;
    }
    Ok(())
}

/// One original borrowed term or case arm, preserving its original order.
enum Reading<'a> {
    Term(&'a CheckedTerm),
    Arm(&'a CheckedTerm),
}

impl<'a, 'w: 'a, E> Walk<'a, 'w, '_, E>
where
    E: From<crate::wire_id::WireGraphPreparationError>,
{
    #[implements("FR-226-AC-13")]
    fn reading(
        &mut self,
        reading: &mut Vec<(Reading<'a>, Rc<Shadow<'a>>)>,
        term: Reading<'a>,
        shadow: Rc<Shadow<'a>>,
    ) -> Result<(), E> {
        self.provision.room(reading)?;
        reading.push((term, shadow));
        Ok(())
    }
    #[implements("FR-226-AC-13", "FR-940-AC-86")]
    fn read_query(
        &mut self,
        reading: &mut Vec<(Reading<'a>, Rc<Shadow<'a>>)>,
        query: Query<'a>,
        shadow: Rc<Shadow<'a>>,
    ) -> Result<(), E> {
        if let Some(seed) = query.seed {
            let link = self.provision.reference(&shadow)?;
            self.reading(reading, Reading::Term(seed), link)?;
        }
        let mut inner = self.scoped(&shadow, query.name)?;
        if let Some(element) = query.element {
            inner = self.scoped(&inner, element)?;
        }
        self.reading(reading, Reading::Term(query.body), inner)?;
        self.reading(reading, Reading::Term(query.source), shadow)
    }

    #[implements("FR-226-AC-13")]
    fn term(
        &mut self,
        start: &'a CheckedTerm,
        shadow: &Rc<Shadow<'a>>,
        covered: &mut NodeSet<'a>,
        pending: &mut Vec<(&'a CheckedNodeId, Rc<Shadow<'a>>)>,
    ) -> Result<(), E> {
        let mut reading = Vec::new();
        let root = self.provision.reference(shadow)?;
        self.reading(&mut reading, Reading::Term(start), root)?;
        while let Some((next, shadow)) = reading.pop() {
            self.provision.work(1)?;
            match next {
                Reading::Term(CheckedTerm::Reference { target }) => {
                    self.provision.insert_id(covered, target)?;
                    let id = self.provision.id(target)?;
                    self.provision.room(pending)?;
                    pending.push((id, shadow));
                }
                Reading::Term(CheckedTerm::Application {
                    operation,
                    arguments,
                    ..
                }) => match opening(operation.identity(), arguments) {
                    Opening::Let {
                        name,
                        binder,
                        value,
                        body,
                    } => {
                        if let Some(binder) = binder {
                            self.provision.insert_id(covered, binder)?;
                        }
                        let inner = self.scoped(&shadow, name)?;
                        self.reading(&mut reading, Reading::Term(body), inner)?;
                        self.reading(&mut reading, Reading::Term(value), shadow)?;
                    }
                    Opening::Query(query) => self.read_query(&mut reading, query, shadow)?,
                    Opening::Seq { bounds, name, body } => {
                        let inner = self.scoped(&shadow, name)?;
                        self.reading(&mut reading, Reading::Term(body), inner)?;
                        for bound in bounds.into_iter().rev() {
                            let link = self.provision.reference(&shadow)?;
                            self.reading(&mut reading, Reading::Term(bound), link)?;
                        }
                    }
                    Opening::Case(arms) => {
                        if let Some((scrutinee, arms)) = arms.split_first() {
                            for arm in arms.iter().rev() {
                                let link = self.provision.reference(&shadow)?;
                                self.reading(&mut reading, Reading::Arm(arm), link)?;
                            }
                            self.reading(&mut reading, Reading::Term(scrutinee), shadow)?;
                        }
                    }
                    Opening::None => {
                        for argument in arguments.iter().rev() {
                            let link = self.provision.reference(&shadow)?;
                            self.reading(&mut reading, Reading::Term(argument), link)?;
                        }
                    }
                },
                Reading::Term(CheckedTerm::Aggregate { members, .. }) => {
                    for member in members.iter().rev() {
                        let link = self.provision.reference(&shadow)?;
                        self.reading(&mut reading, Reading::Term(member), link)?;
                    }
                }
                Reading::Term(CheckedTerm::Binding { value, .. }) => {
                    self.reading(&mut reading, Reading::Term(value), shadow)?
                }
                Reading::Term(_) => {}
                Reading::Arm(arm) => {
                    let CheckedTerm::Binding { value, .. } = arm else {
                        self.reading(&mut reading, Reading::Term(arm), shadow)?;
                        continue;
                    };
                    let CheckedTerm::Aggregate { members, .. } = value.as_ref() else {
                        self.reading(&mut reading, Reading::Term(value), shadow)?;
                        continue;
                    };
                    let [CheckedTerm::Aggregate {
                        members: binders, ..
                    }, body] = members.as_slice()
                    else {
                        self.reading(&mut reading, Reading::Term(value), shadow)?;
                        continue;
                    };
                    let mut introduced = Vec::new();
                    for binder in binders {
                        self.provision.work(1)?;
                        if let CheckedTerm::Reference { target } = binder {
                            self.provision.insert_id(covered, target)?;
                            let id = self.provision.id(target)?;
                            self.provision.room(&mut introduced)?;
                            introduced.push(id);
                        }
                    }
                    let mut inner = self.provision.copy_shadow(&shadow)?;
                    for id in introduced {
                        self.provision.work(1)?;
                        self.provision.insert_owned_id(&mut inner.nodes, id)?;
                    }
                    let inner = self.provision.shadow(inner)?;
                    self.reading(&mut reading, Reading::Term(body), inner)?;
                }
            }
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn scoped(&mut self, shadow: &Rc<Shadow<'a>>, name: &str) -> Result<Rc<Shadow<'a>>, E> {
        self.provision.work(name.len())?;
        if let Some(watched) = self.watch {
            self.provision.work(watched.len())?;
        }
        if is_ieee_operand(name) && self.watch.is_some_and(is_ieee_operand) {
            return Ok(self.provision.reference(shadow)?);
        }
        match self.watch {
            Some(watched) if watched != name => Ok(self.provision.reference(shadow)?),
            _ => {
                let mut inner = self.provision.copy_shadow(shadow)?;
                let copy = self.provision.text(name)?;
                self.provision.name_comparisons(name, inner.names.len())?;
                self.provision.storage(256, 1)?;
                inner.names.insert(copy);
                Ok(self.provision.shadow(inner)?)
            }
        }
    }
    #[implements("FR-226-AC-13")]
    fn node(
        &mut self,
        id: &'a CheckedNodeId,
        shadow: &Rc<Shadow<'a>>,
        pending: &mut Vec<(&'a CheckedNodeId, Rc<Shadow<'a>>)>,
    ) -> Result<(), E> {
        self.provision.work(1)?;
        let Some(node) = (self.lookup)(id, self.provision)? else {
            return Ok(());
        };
        let tag = filament_contract_model::CheckedNodeTag::from_wire(&node.node_tag);
        let value_form = filament_contract_model::ValueForm::from_wire(&node.semantic_form);
        use filament_contract_model::{CheckedNodeTag, ValueForm};
        match (tag, value_form) {
            (Some(CheckedNodeTag::Value), Some(ValueForm::Parameter)) => {
                self.provision.work(1)?;
                let hides_node = self.provision.contains_id(&shadow.nodes, &node.node_id)?;
                let hides_name = if !hides_node {
                    if let Some(name) =
                        crate::reader_protocol_projection::parameter_name(&node.body)
                    {
                        self.provision.name_comparisons(name, shadow.names.len())?;
                        shadow.names.contains(name)
                    } else {
                        false
                    }
                } else {
                    false
                };
                if !hides_node && !hides_name {
                    (self.on_parameter)(node, self.provision)?;
                }
            }
            (Some(CheckedNodeTag::Expression | CheckedNodeTag::Value), _) => {
                let id = self.provision.id(id)?;
                let context = self.provision.copy_shadow(shadow)?;
                if !self.provision.insert_seen(&mut self.seen, id, context)? {
                    return Ok(());
                }
                let mut covered = self.provision.empty_ids();
                self.term(&node.body, shadow, &mut covered, pending)?;
                for dependency in &node.dependencies {
                    self.provision.work(1)?;
                    if !self.provision.contains_id(&covered, dependency)? {
                        let id = self.provision.id(dependency)?;
                        let link = self.provision.reference(shadow)?;
                        self.provision.room(pending)?;
                        pending.push((id, link));
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    use super::*;

    fn id(name: &str) -> Value {
        json!({"ordinal": 0, "package": "p", "path": [name]})
    }

    fn node(name: &str, tag: &str, form: &str, dependencies: &[&str], body: Value) -> Value {
        json!({
            "node_id": id(name),
            "schema_version": "filament.checked-semantic-graph/v2",
            "node_tag": tag,
            "semantic_form": form,
            "semantic_type": id("type"),
            "dependencies": dependencies.iter().map(|d| id(d)).collect::<Vec<_>>(),
            "occurrences": [],
            "body": body,
        })
    }

    fn parameter(name: &str, text: &str) -> Value {
        let literal = |kind: &str, value: Value| json!({"term": "literal", "type": id("type"), "value": value, "value_kind": kind});
        node(
            name,
            "value",
            "parameter",
            &[],
            json!({"term": "aggregate", "members": [
                {"term": "binding", "name": "name", "value": literal("text", json!(text))},
                {"term": "binding", "name": "level", "value": literal("integer", json!("0"))},
            ]}),
        )
    }

    fn reference(name: &str) -> Value {
        json!({"term": "reference", "target": id(name)})
    }

    /// The parameter nodes a walk from `root` reaches outside every scope.
    fn sources(nodes: Vec<Value>, root: &str) -> Vec<String> {
        let nodes: BTreeMap<CheckedNodeId, CheckedSemanticNodeV2> = nodes
            .into_iter()
            .map(|value| {
                let node: CheckedSemanticNodeV2 = serde_json::from_value(value).expect("a node");
                (node.node_id.clone(), node)
            })
            .collect();
        let lookup = |id: &CheckedNodeId| nodes.get(id);
        let mut found = Vec::new();
        let start: CheckedTerm = serde_json::from_value(reference(root)).expect("a term");
        reach_term(&lookup, &start, None, &mut |node| {
            found.push(
                crate::reader_protocol_projection::parameter_name(&node.body)
                    .unwrap_or_default()
                    .to_owned(),
            );
        });
        found.sort();
        found.dedup();
        found
    }

    /// FR-390 rule 3 and FSpec FR-322 `seq`: the binder of `seq` scopes its body
    /// only. The binder `i` is no source, and the bounds and the body's read
    /// of `outer` stay sources.
    #[trace("FR-390-AC-68", "TC-1071")]
    #[test]
    fn a_seq_binder_is_not_a_source() {
        let seq = node(
            "seq",
            "expression",
            "collection",
            &["lo", "hi", "body"],
            json!({
                "term": "application",
                "operator": "collection",
                "operation": {"identity": "filament.op.collection.seq", "laws": [], "leaves": [], "member": null, "mode": null},
                "arguments": [
                    reference("lo"),
                    reference("hi"),
                    {"term": "binding", "name": "i", "value": reference("body")},
                ],
                "result_type": id("type"),
            }),
        );
        let body = node(
            "body",
            "expression",
            "call",
            &["i", "outer"],
            json!({"term": "aggregate", "members": [reference("i"), reference("outer")]}),
        );
        let found = sources(
            vec![
                seq,
                body,
                parameter("lo", "lo"),
                parameter("hi", "hi"),
                parameter("i", "i"),
                parameter("outer", "outer"),
            ],
            "seq",
        );
        assert_eq!(found, vec!["hi", "lo", "outer"]);
    }

    /// FR-390 rule 3: the binders of a `case` arm are not sources. The package
    /// reader admits no arm binder in a protocol slot today, so this walks the
    /// term directly. The scrutinee `s` and the body's read of `outer` stay
    /// sources.
    #[trace("FR-390-AC-68", "TC-1071")]
    #[test]
    fn a_case_arm_binder_is_not_a_source() {
        let arm = json!({"term": "binding", "name": "Circle", "value": {
            "term": "aggregate",
            "members": [
                {"term": "aggregate", "members": [reference("r")]},
                {"term": "aggregate", "members": [reference("r"), reference("outer")]},
            ],
        }});
        let case = node(
            "case",
            "expression",
            "case",
            &["s", "r", "outer"],
            json!({
                "term": "application",
                "operator": "case",
                "operation": {"identity": "filament.op.control.case", "laws": [], "leaves": [], "member": null, "mode": null},
                "arguments": [reference("s"), arm],
                "result_type": id("type"),
            }),
        );
        let found = sources(
            vec![
                case,
                parameter("s", "s"),
                parameter("r", "r"),
                parameter("outer", "outer"),
            ],
            "case",
        );
        assert_eq!(found, vec!["outer", "s"]);
    }
    fn operand(name: &str, level: u64) -> Value {
        let mut node = parameter(name, "#ieee_operand");
        node["body"]["members"][1]["value"]["value"] = json!(level.to_string());
        node
    }

    fn let_of(name: &str, binder: &str, value: Value, body: Value) -> Value {
        json!({
            "term": "application",
            "operator": "let",
            "operation": {"identity": "filament.op.control.let", "laws": [], "leaves": [], "member": null, "mode": null},
            "arguments": [{"term": "binding", "name": name, "binder": id(binder), "value": value}, body],
            "result_type": id("type"),
        })
    }

    /// The nodes of an IEEE ordering `-x < -y` over captures `x` and `y`: two
    /// nested `#ieee_operand` lets, one explicit binder link per level, read by
    /// `lt`. Their dependency edges are metadata, not free reads in the outer
    /// scope.
    fn ordering_nodes(root_form: &str) -> Vec<Value> {
        let inner = let_of("#ieee_operand", "operand1", reference("y"), reference("lt"));
        let outer = let_of("#ieee_operand", "operand0", reference("x"), inner);
        vec![
            node(
                "ordering",
                "expression",
                root_form,
                &["x", "y", "lt", "operand0", "operand1"],
                outer,
            ),
            node(
                "lt",
                "expression",
                "call",
                &["operand0", "operand1"],
                json!({
                    "term": "aggregate",
                    "members": [reference("operand0"), reference("operand1")],
                }),
            ),
            parameter("x", "x"),
            parameter("y", "y"),
            operand("operand0", 0),
            operand("operand1", 1),
        ]
    }

    /// A walk with no watched name, which a protocol slot's sources and a
    /// temporal clause's binders make, reports the captures `x` and `y` and
    /// neither of the two bound IEEE operand binders.
    #[trace("FR-390-AC-68", "TC-1071")]
    #[test]
    fn two_bound_ieee_operands_are_no_slot_source() {
        let found = sources(ordering_nodes("let"), "ordering");
        assert_eq!(found, vec!["x", "y"]);
    }

    /// A temporal clause term's free binders, read the same way, hold the
    /// captures only when its formula holds an IEEE ordering.
    #[trace("FR-390-AC-68", "TC-1071")]
    #[test]
    fn two_bound_ieee_operands_are_no_temporal_clause_binder() {
        let mut nodes = ordering_nodes("application");
        let clause = node(
            "clause",
            "expression",
            "call",
            &["ordering"],
            json!({"term": "aggregate", "members": [reference("ordering")]}),
        );
        nodes.push(clause);
        assert_eq!(sources(nodes, "clause"), vec!["x", "y"]);
    }

    /// The reader's binder lookup watches `#ieee_operand` and reaches both
    /// operands of the nested lets by level.
    #[trace("FR-390-AC-68", "TC-1071")]
    #[test]
    fn a_watched_ieee_operand_name_reaches_every_level() {
        let nodes: BTreeMap<CheckedNodeId, CheckedSemanticNodeV2> = ordering_nodes("let")
            .into_iter()
            .map(|value| {
                let node: CheckedSemanticNodeV2 = serde_json::from_value(value).expect("a node");
                (node.node_id.clone(), node)
            })
            .collect();
        let lookup = |id: &CheckedNodeId| nodes.get(id);
        let start: CheckedTerm = serde_json::from_value(reference("ordering")).expect("a term");
        let mut found = Vec::new();
        reach_term(&lookup, &start, Some("#ieee_operand"), &mut |node| {
            if crate::reader_protocol_projection::parameter_name(&node.body)
                == Some("#ieee_operand")
            {
                found.push(node.node_id.clone());
            }
        });
        assert_eq!(
            found.len(),
            2,
            "both operand binders are reached: {found:?}"
        );
    }

    struct ScopeAdmission<'a> {
        owner: &'a fsl_foundation::budget::DiagnosticBudget,
        stopped: Option<fsl_foundation::budget::BudgetStop>,
    }
    impl ScopeAdmission<'_> {
        fn admit(
            &mut self,
            result: Result<(), fsl_foundation::budget::BudgetStop>,
        ) -> Result<(), filament_exact::ReservationDenied> {
            result.map_err(|stop| {
                if self.stopped.is_none() {
                    self.stopped = Some(stop);
                }
                filament_exact::ReservationDenied
            })
        }
    }
    impl filament_exact::Reservation for ScopeAdmission<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
            self.admit(
                self.owner
                    .retain(u64::try_from(bytes).expect("native fixture request fits")),
            )
        }
    }
    impl filament_exact::IntegerDecimalBudget for ScopeAdmission<'_> {
        fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
            self.admit(
                self.owner.charge(
                    filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                        .work(filament_exact::Integer::from(units)),
                ),
            )
        }
    }

    #[trace("FR-390-AC-68", "FR-226-AC-13")]
    #[test]
    fn funded_original_scope_walk_keeps_native_shadowing_and_exact_storage_bounds() {
        use crate::wire_id::WireGraphPreparationError as Error;
        // The real scope walk and its lookup both use the same original
        // native comparison owner; no unadmitted tree lookup is performed.
        let nodes: BTreeMap<CheckedNodeId, CheckedSemanticNodeV2> = ordering_nodes("let")
            .into_iter()
            .map(|value| {
                let node: CheckedSemanticNodeV2 =
                    serde_json::from_value(value).expect("native typed node");
                (node.node_id.clone(), node)
            })
            .collect();
        let start: CheckedTerm =
            serde_json::from_value(reference("ordering")).expect("original root");
        let run = |bytes| {
            let cancel = filament_exact::Cancel::new();
            let owner = fsl_foundation::budget::DiagnosticBudget::new(
                bytes,
                filament_exact::ScalarLimits {
                    integer_bits: 64,
                    decimal_digits: 64,
                    scale_expansion: 64,
                    text_input_bytes: 1_000_000,
                    text_scalars: 1_000_000,
                    normalized_scalars: 1_000_000,
                    unit_edges: 1_000_000,
                    value_occurrences: 1_000_000,
                    work_units: 1_000_000,
                    result_units: 1_000_000,
                    projection_bytes: 1_000_000,
                },
                &cancel,
            );
            let mut budget = ScopeAdmission {
                owner: &owner,
                stopped: None,
            };
            let mut found: Vec<&CheckedSemanticNodeV2> = Vec::new();
            let mut lookup =
                |id: &CheckedNodeId, budget: &mut dyn filament_exact::IntegerDecimalBudget| {
                    for node in nodes.values() {
                        budget.work(1).map_err(|_| Error::Denied)?;
                        if crate::reader_protocol_projection::compare_node_ids(
                            &node.node_id,
                            id,
                            budget,
                        )?
                        .is_eq()
                        {
                            return Ok::<_, Error>(Some(node));
                        }
                    }
                    Ok::<_, Error>(None)
                };
            let mut report = |node, budget: &mut dyn filament_exact::IntegerDecimalBudget| {
                budget.work(1).map_err(|_| Error::Denied)?;
                budget
                    .reserve(std::mem::size_of::<&CheckedSemanticNodeV2>())
                    .map_err(|_| Error::Denied)?;
                found.try_reserve_exact(1)?;
                found.push(node);
                Ok::<_, Error>(())
            };
            let result = reach_term_with(&mut lookup, &start, None, &mut report, &mut budget);
            let mut names = found
                .into_iter()
                .map(|node| {
                    crate::reader_protocol_projection::parameter_name(&node.body)
                        .expect("actual native parameter")
                })
                .collect::<Vec<_>>();
            names.sort();
            names.dedup();
            (
                result,
                names,
                budget.stopped,
                owner.usage(),
                cancel.tripped(),
            )
        };
        let (result, names, stopped, measured, _) = run(1_000_000);
        result.expect("same original scope walk");
        assert_eq!(
            names,
            vec!["x", "y"],
            "both outer captures survive IEEE shadowing"
        );
        assert!(stopped.is_none());
        for bound in [0, measured.retained_bytes - 1] {
            let (result, _, stopped, used, cancellation) = run(bound);
            assert!(matches!(result, Err(Error::Denied)));
            assert!(matches!(
                stopped,
                Some(fsl_foundation::budget::BudgetStop::Limit(_))
            ));
            assert!(used.retained_bytes <= bound);
            assert_eq!(cancellation, None);
        }
        for bound in [measured.retained_bytes, measured.retained_bytes + 1] {
            let (result, actual, stopped, used, cancellation) = run(bound);
            result.expect("exact original walk budget");
            assert_eq!(actual, names);
            assert!(stopped.is_none());
            assert_eq!(used, measured);
            assert_eq!(cancellation, None);
        }
    }

    #[test]
    #[trace("FR-337-AC-12", "FR-226-AC-13")]
    fn native_capture_scope_walk_retains_original_logical_storage_denial() {
        use crate::wire_id::WireGraphPreparationError as Error;
        use filament_contract_model::{
            NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
        };
        let nodes: Vec<CheckedSemanticNodeV2> = ordering_nodes("let")
            .into_iter()
            .map(|value| serde_json::from_value(value).expect("native fixture node"))
            .collect();
        let start: CheckedTerm =
            serde_json::from_value(reference("ordering")).expect("native root");
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "capture_parameters",
        };
        let run = |storage| {
            let mut budget = NativeJoinBudget::new(1_000_000, storage);
            let mut names = Vec::new();
            let result = reach_term_native(
                &mut |id, budget| {
                    for node in &nodes {
                        let mut provision = BinderProvision::Native { budget, locus };
                        if provision.compare_ids(&node.node_id, id)?.is_eq() {
                            return Ok::<_, Error>(Some(node));
                        }
                    }
                    Ok(None)
                },
                &start,
                None,
                &mut |node, budget| {
                    crate::native_row::items(budget, locus, 1).map_err(|_| Error::Denied)?;
                    names.try_reserve_exact(1)?;
                    names.push(
                        crate::reader_protocol_projection::parameter_name(&node.body)
                            .expect("native parameter name"),
                    );
                    Ok::<_, Error>(())
                },
                &mut budget,
                locus,
            );
            names.sort();
            names.dedup();
            (result, names, budget)
        };
        let (result, names, measured) = run(1_000_000);
        result.expect("native logical ledger funds the same scope machine");
        assert_eq!(names, ["x", "y"]);
        let required = measured.consumed().storage;
        assert!(required > 0);
        for bound in [0, required - 1] {
            let (result, _, denied) = run(bound);
            assert!(matches!(result, Err(Error::Denied)));
            let original = denied
                .first_unpaid()
                .expect("original first unpaid native charge");
            assert!(matches!(original.kind, NativeJoinChargeKind::Storage));
            assert_eq!(denied.storage_limit(), bound);
            assert_eq!(
                denied.first_unpaid_locus().expect("original locus").form,
                locus.form
            );
        }
        let (result, actual, exact) = run(required);
        result.expect("the exact original logical-unit grant succeeds");
        assert_eq!(actual, names);
        assert_eq!(exact.consumed().storage, required);
    }
    #[trace("FR-390-AC-68", "FR-226-AC-13")]
    #[test]
    fn nested_native_scope_id_comparison_admits_its_continuations_and_exact_bounds() {
        use crate::wire_id::WireGraphPreparationError as Error;
        use filament_contract_model::CheckedNodePathSegment as Segment;
        use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
        use fsl_foundation::Setting;
        use std::{cmp::Ordering, sync::Arc};

        // Independent native roots with a distinguishing original leaf,
        // deeper than the SDK's inline comparison continuation storage.
        let nested = |leaf: &str| {
            let mut node = CheckedNodeId {
                package: Arc::from("p"),
                path: vec![Segment::Name(Arc::from(leaf))],
                ordinal: 0,
            };
            for _ in 0..96 {
                node = CheckedNodeId {
                    package: Arc::from("p"),
                    path: vec![Segment::Node(Arc::new(node))],
                    ordinal: 0,
                };
            }
            node
        };
        let left = nested("a");
        let right = nested("b");
        let run = |retained, work| {
            let cancel = filament_exact::Cancel::new();
            let _counting = cancel.count_charges();
            let owner = DiagnosticBudget::new(
                retained,
                filament_exact::ScalarLimits {
                    integer_bits: 64,
                    decimal_digits: 64,
                    scale_expansion: 64,
                    text_input_bytes: 1_000_000,
                    text_scalars: 1_000_000,
                    normalized_scalars: 1_000_000,
                    unit_edges: 1_000_000,
                    value_occurrences: 1_000_000,
                    work_units: work,
                    result_units: 1_000_000,
                    projection_bytes: 1_000_000,
                },
                &cancel,
            );
            let mut budget = ScopeAdmission {
                owner: &owner,
                stopped: None,
            };
            let result =
                crate::reader_protocol_projection::compare_node_ids(&left, &right, &mut budget);
            assert_eq!(
                cancel.charges(),
                0,
                "native preparation uses only the diagnostic owner"
            );
            (result, owner.usage(), budget.stopped)
        };
        let (result, measured, stopped) = run(1_000_000, 1_000_000);
        assert_eq!(result.unwrap(), Ordering::Less);
        assert!(stopped.is_none());
        assert!(measured.retained_bytes > 0);
        assert!(measured.work_units > 0);
        for retained in [
            0,
            measured.retained_bytes - 1,
            measured.retained_bytes,
            measured.retained_bytes + 1,
        ] {
            let (result, used, stopped) = run(retained, 1_000_000);
            if retained < measured.retained_bytes {
                assert!(matches!(result, Err(Error::Denied)));
                let Some(BudgetStop::Limit(original)) = stopped else {
                    panic!("the original diagnostic retained-byte stop is preserved");
                };
                assert_eq!(original.setting(), Setting::AnalysisRetainedBytes);
                assert_eq!(original.configured_bound(), retained);
                assert!(used.retained_bytes <= retained);
            } else {
                assert_eq!(result.unwrap(), Ordering::Less);
                assert_eq!(used, measured);
                assert!(stopped.is_none());
            }
        }
        for work in [
            0,
            measured.work_units - 1,
            measured.work_units,
            measured.work_units + 1,
        ] {
            let (result, used, stopped) = run(1_000_000, work);
            if work < measured.work_units {
                assert!(matches!(result, Err(Error::Denied)));
                let Some(BudgetStop::Accounting(original)) = stopped else {
                    panic!("the original diagnostic native work stop is preserved");
                };
                assert_eq!(original.limit_kind, filament_exact::LimitKind::WorkUnits);
                assert_eq!(original.limit, work);
                assert!(used.work_units <= work);
            } else {
                assert_eq!(result.unwrap(), Ordering::Less);
                assert_eq!(used, measured);
                assert!(stopped.is_none());
            }
        }
    }
}
