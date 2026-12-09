// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-104 "Observations of reads": the one observation each model read of a
//! checked state clause body takes.
//!
//! A model read is an attribute read (`self.f`, `deref(r).f`), `reaches`,
//! `allInstances` or `lookup`. Every read observes the clause's own
//! observation (`current` in an invariant, `pre` in a precondition, `post`
//! in a postcondition), except inside `pre(e)`, where reads of `self`, of
//! an operation parameter, and through references obtained inside `e`
//! observe `pre`. A reference value keeps the observation it was read in,
//! and a read through it uses that observation (FSpec `state-contract.md`:
//! "Dereference follows the reference's own universe/type/observation"); a
//! `let` or query binder keeps its initializer's or source's observation.
//! `self`, `result` and the operation's parameters take the clause's own
//! observation, the qualification the binding supplies (FSpec
//! `state-contract.md`: "The model/binding must supply any reference
//! qualification before evaluation").

use filament_checked::node::NodeKind;
use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::convert::Infallible;
use std::marker::PhantomData;
use std::ops::ControlFlow;

use super::footprint::ReadNode;
use crate::model::clause_observation::Observation;
use filament_checked::node::Slot;
use filament_checked::CheckedNode;
use filament_semantic_value::location::ExpressionLocation as Location;

/// The observation of every model read of one state clause body, by the
/// read's own location.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Observations {
    reads: BTreeMap<Location, Observation>,
}

impl Observations {
    /// The observations of `body`'s reads, in a clause whose own
    /// observation is `clause` and whose slots below `roots` are its
    /// `self`, `result` and operation parameter bindings.
    ///
    /// The walk keeps its pending nodes on a heap stack, so no depth of
    /// checked expression is a limit (ADR-030 D-1).
    pub(crate) fn of(body: CheckedNode<'_>, clause: Observation, roots: usize) -> Self {
        let reads = observed_reads(body, clause, roots)
            .into_iter()
            .map(|(node, observation)| (node.location().clone(), observation))
            .collect();
        Self { reads }
    }

    /// The observation of the read at `location`, if a model read is there.
    pub(crate) fn of_read(&self, location: &Location) -> Option<Observation> {
        self.reads.get(location).copied()
    }

    /// Borrow the original checked read table without copying source keys.
    pub(crate) fn as_map(&self) -> &BTreeMap<Location, Observation> {
        &self.reads
    }

    /// The same native location lookup under the caller's work admission.
    /// Linear borrowed equality avoids ExpressionLocation::Ord's private
    /// collision-path allocations; no location or observation is copied.
    #[implements("FR-155-AC-5", "FR-226-AC-13")]
    pub(crate) fn of_read_with_work<E>(
        &self,
        location: &Location,
        work: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Option<Observation>, E> {
        for (candidate, observation) in self.iter() {
            work(1)?;
            if location_equal_with_work(candidate, location, work)? {
                return Ok(Some(observation));
            }
        }
        Ok(None)
    }

    /// Every model read's location and observation, in location order.
    pub(crate) fn iter(&self) -> impl Iterator<Item = (&Location, Observation)> {
        self.reads
            .iter()
            .map(|(location, observation)| (location, *observation))
    }
}

/// Admit the native Eq bound without constructing a path or invoking Ord.
/// Each location's original owner text and at most its existing chain depth
/// are inspected. Native Eq remains the sole equality implementation.
#[implements("FR-155-AC-5", "FR-226-AC-13")]
pub(crate) fn location_equal_with_work<E>(
    left: &Location,
    right: &Location,
    work: &mut impl FnMut(u64) -> Result<(), E>,
) -> Result<bool, E> {
    use filament_semantic_value::location::ExpressionOwner;
    for location in [left, right] {
        work(1)?;
        let text = match &location.origin {
            ExpressionOwner::Body { function, .. } | ExpressionOwner::Measure { function, .. } => {
                Some(function.as_str())
            }
            ExpressionOwner::TypeDeclaration { name } => Some(name.as_str()),
            ExpressionOwner::StateClause { clause, .. } => Some(clause.as_str()),
            ExpressionOwner::ModelOperationClause { operation, .. } => Some(operation.as_str()),
            ExpressionOwner::Expression | ExpressionOwner::ProtocolAttempt { .. } => None,
        };
        if let Some(text) = text {
            // Admit before each byte of a native equality scan. Iterating
            // bytes avoids a narrowing cast or invented overflow denial.
            for _ in 0..text.len() {
                work(1)?;
            }
        }
        for _ in 0..location.depth() {
            work(1)?;
        }
    }
    Ok(left == right)
}

/// Every model read of the body at `root`, with the observation it reads at
/// (FR-104), for a body of any [`ReadNode`] source, in a clause whose own
/// observation is `clause` and whose slots below `roots` are its `self`,
/// `result` and operation parameter bindings.
pub(crate) fn observed_reads<'n, N: ReadNode<'n>>(
    root: N,
    clause: Observation,
    roots: usize,
) -> Vec<(N, Observation)> {
    let mut walk = Walk {
        roots,
        provision: &LegacyObservation,
        binders: BTreeMap::new(),
        reads: Vec::new(),
        results: Vec::new(),
        nodes: PhantomData,
    };
    match walk.run(root, clause) {
        Ok(()) => {}
        Err(never) => match never {},
    }
    walk.reads
}

/// Original FR-104 observation propagation under the actual diagnostic
/// owner. Returned nodes still borrow their original admitted source.
pub(crate) fn observed_reads_with_budget<'node, N: ReadNode<'node>>(
    root: N,
    clause: Observation,
    roots: usize,
    budget: &mut dyn super::footprint::FootprintBudget,
) -> Result<Vec<(N, Observation)>, super::footprint::FootprintDerivationError> {
    let admission = super::footprint::FootprintAdmission::new(budget);
    let provision = PaidObservation(&admission);
    let mut walk = Walk {
        roots,
        provision: &provision,
        binders: BTreeMap::new(),
        reads: Vec::new(),
        results: Vec::new(),
        nodes: PhantomData,
    };
    walk.run(root, clause)?;
    Ok(walk.reads)
}

/// Storage/work policy for the same original FR-104 walker. The ordinary
/// policy owns no grant; the paid policy borrows the actual caller adapter.
trait ObservationProvision {
    type Error;
    fn work(&self, units: usize) -> Result<(), Self::Error>;
    fn push<T>(&self, list: &mut Vec<T>, value: T) -> Result<(), Self::Error>;
    fn frame(&self) -> Result<(), Self::Error>;
    fn child<N>(
        &self,
        children: &mut filament_walk::Children<'_, Step<N>>,
        child: Step<N>,
    ) -> Result<(), Self::Error>;
    fn bind(
        &self,
        binders: &mut BTreeMap<Slot, Option<Observation>>,
        slot: Slot,
        value: Option<Observation>,
    ) -> Result<(), Self::Error>;
    fn bound(
        &self,
        binders: &BTreeMap<Slot, Option<Observation>>,
        slot: Slot,
    ) -> Result<Option<Observation>, Self::Error>;
    fn run<W: filament_walk::Walk<Stop = Self::Error>>(
        &self,
        walker: &mut W,
        root: W::Node,
    ) -> Result<ControlFlow<Self::Error>, Self::Error>;
}

struct LegacyObservation;
impl ObservationProvision for LegacyObservation {
    type Error = Infallible;
    fn work(&self, _units: usize) -> Result<(), Infallible> {
        Ok(())
    }
    fn push<T>(&self, list: &mut Vec<T>, value: T) -> Result<(), Infallible> {
        list.push(value);
        Ok(())
    }
    fn frame(&self) -> Result<(), Infallible> {
        Ok(())
    }
    fn child<N>(
        &self,
        children: &mut filament_walk::Children<'_, Step<N>>,
        child: Step<N>,
    ) -> Result<(), Infallible> {
        children.push(child);
        Ok(())
    }
    fn bind(
        &self,
        binders: &mut BTreeMap<Slot, Option<Observation>>,
        slot: Slot,
        value: Option<Observation>,
    ) -> Result<(), Infallible> {
        binders.insert(slot, value);
        Ok(())
    }
    fn bound(
        &self,
        binders: &BTreeMap<Slot, Option<Observation>>,
        slot: Slot,
    ) -> Result<Option<Observation>, Infallible> {
        Ok(binders.get(&slot).copied().flatten())
    }
    fn run<W: filament_walk::Walk<Stop = Infallible>>(
        &self,
        walker: &mut W,
        root: W::Node,
    ) -> Result<ControlFlow<Infallible>, Infallible> {
        Ok(filament_walk::walk(walker, root))
    }
}

struct PaidObservation<'admission, 'budget>(
    &'admission super::footprint::FootprintAdmission<'budget>,
);
impl ObservationProvision for PaidObservation<'_, '_> {
    type Error = super::footprint::FootprintDerivationError;
    fn work(&self, units: usize) -> Result<(), Self::Error> {
        self.0.work(units)
    }
    fn push<T>(&self, list: &mut Vec<T>, value: T) -> Result<(), Self::Error> {
        self.0.push(list, value)
    }
    fn frame(&self) -> Result<(), Self::Error> {
        // FR255 logical fixed metadata entry per newly scheduled exit.
        // This is independent of allocator capacity or the private Task enum.
        self.0.reserve(256)
    }
    fn child<N>(
        &self,
        children: &mut filament_walk::Children<'_, Step<N>>,
        child: Step<N>,
    ) -> Result<(), Self::Error> {
        self.0.work(1)?;
        // Pending Step initialized slot plus the scheduled enter's fixed
        // logical metadata entry, before either list can actually grow.
        let bytes = std::mem::size_of::<Step<N>>()
            .checked_add(256)
            .ok_or(Self::Error::SizeOverflow)?;
        self.0.reserve(bytes)?;
        children.try_push(child).map_err(walk_refusal)
    }
    fn bind(
        &self,
        binders: &mut BTreeMap<Slot, Option<Observation>>,
        slot: Slot,
        value: Option<Observation>,
    ) -> Result<(), Self::Error> {
        let mut existing = false;
        for candidate in binders.keys() {
            self.0.work(1)?;
            if *candidate == slot {
                existing = true;
                break;
            }
        }
        // The following actual scalar ordering lookup is distinct work.
        self.0.work(binders.len())?;
        if !existing {
            self.0.reserve(256)?;
        }
        binders.insert(slot, value);
        Ok(())
    }
    fn bound(
        &self,
        binders: &BTreeMap<Slot, Option<Observation>>,
        slot: Slot,
    ) -> Result<Option<Observation>, Self::Error> {
        for (candidate, value) in binders {
            self.0.work(1)?;
            if *candidate == slot {
                return Ok(*value);
            }
        }
        Ok(None)
    }
    fn run<W: filament_walk::Walk<Stop = Self::Error>>(
        &self,
        walker: &mut W,
        root: W::Node,
    ) -> Result<ControlFlow<Self::Error>, Self::Error> {
        self.0.reserve(256)?;
        let mut reservation = ObservationReservation { admission: self.0 };
        filament_walk::walk_reserved(walker, root, &mut reservation).map_err(walk_refusal)
    }
}

/// The toolkit reports full new allocator capacities here. Those are not
/// FR255 initialized lengths and are not billed as diagnostic retained data.
/// Logical pending/enter/exit entries were already admitted before naming;
/// the real owner may still stop this allocator step through its work hook.
/// Native allocator failure remains the toolkit's original typed refusal.
struct ObservationReservation<'admission, 'budget> {
    admission: &'admission super::footprint::FootprintAdmission<'budget>,
}
impl filament_walk::Reservation for ObservationReservation<'_, '_> {
    fn reserve(&mut self, _bytes: usize) -> Result<(), filament_walk::Denied> {
        self.admission.work(1).map_err(|_| filament_walk::Denied)
    }
}
fn walk_refusal(original: filament_walk::Refusal) -> super::footprint::FootprintDerivationError {
    match original {
        filament_walk::Refusal::Denied { .. } => super::footprint::FootprintDerivationError::Denied,
        filament_walk::Refusal::Allocation { requested } => {
            super::footprint::FootprintDerivationError::Allocation { requested }
        }
    }
}

/// One pass over a clause body, on the walker toolkit: each node's exit
/// leaves exactly one result on `results`, the observation the reference
/// value its node yields was read at, when it yields one. The toolkit
/// enters a node's later operands only after its earlier ones are exited, so
/// a binding step sits between operands as a node of its own.
struct Walk<'n, 'provision, N: ReadNode<'n>, P: ObservationProvision> {
    provision: &'provision P,
    roots: usize,
    /// The observation each `let` or binder slot's reference was read at,
    /// when it holds a reference read at one.
    binders: BTreeMap<Slot, Option<Observation>>,
    reads: Vec<(N, Observation)>,
    results: Vec<Option<Observation>>,
    nodes: PhantomData<&'n ()>,
}

/// One node of the walk.
enum Step<N> {
    /// Record the reads of a node under an ambient observation.
    Visit(N, Observation),
    /// Bind a `let` slot to the visited value's observation, then visit the
    /// body, whose result is the `let`'s.
    Let(Slot, N, Observation),
    /// Bind a query binder to the visited source's observation, then visit
    /// the body.
    Query(Slot, N, Observation),
    /// Bind a fold's binder to the visited source's observation, then visit
    /// the identity and the step.
    Fold {
        binder: Slot,
        accumulator: Slot,
        identity: Option<N>,
        step: N,
        ambient: Observation,
    },
}

/// What the walk keeps for an entered node until its operands are exited.
enum Exit<N> {
    /// The operand's result is the node's.
    Pass,
    /// An attribute read's reference is visited: record the read, at the
    /// reference's own observation or else the ambient one.
    Attribute(N, Observation),
    /// A conditional's operands are visited: it keeps an observation only
    /// when both branches read it at the same one.
    If,
    /// Drop `count` results, record a read at `read` when given, and leave
    /// `value`.
    Collapse {
        count: usize,
        read: Option<(N, Observation)>,
        value: Option<Observation>,
    },
}

impl<'n, N: ReadNode<'n>, P: ObservationProvision> Walk<'n, '_, N, P> {
    /// Record the reads of `root` under the ambient observation `ambient`.
    fn run(&mut self, root: N, ambient: Observation) -> Result<(), P::Error> {
        let provision = self.provision;
        match provision.run(self, Step::Visit(root, ambient))? {
            ControlFlow::Continue(()) => Ok(()),
            ControlFlow::Break(original) => Err(original),
        }
    }

    /// Enter `node` under `ambient`: a node with no operand to visit leaves
    /// its result now; any other names its operands in evaluation order.
    fn visit(
        &mut self,
        node: N,
        ambient: Observation,
        children: &mut filament_walk::Children<'_, Step<N>>,
    ) -> Result<Exit<N>, P::Error> {
        let visit = |id| Step::Visit(node.at(id), ambient);
        Ok(match node.kind() {
            NodeKind::Local(slot) if *slot < self.roots => {
                self.provision.push(&mut self.results, Some(ambient))?;
                Exit::Pass
            }
            NodeKind::Local(slot) => {
                let bound = self.provision.bound(&self.binders, *slot)?;
                self.provision.push(&mut self.results, bound)?;
                Exit::Pass
            }
            NodeKind::Attribute { reference, .. }
            | NodeKind::History { reference, .. }
            | NodeKind::Navigate { reference, .. } => {
                self.provision.child(children, visit(*reference))?;
                Exit::Attribute(node, ambient)
            }
            NodeKind::Reaches { source, target, .. }
            | NodeKind::ReachesEnd { source, target, .. } => {
                for child in [visit(*source), visit(*target)] {
                    self.provision.child(children, child)?;
                }
                Exit::Collapse {
                    count: 2,
                    read: Some((node, ambient)),
                    value: None,
                }
            }
            NodeKind::AllInstances { population } => {
                self.provision.child(children, visit(*population))?;
                Exit::Collapse {
                    count: 1,
                    read: Some((node, ambient)),
                    value: Some(ambient),
                }
            }
            NodeKind::Lookup {
                population,
                reference,
                ..
            } => {
                for child in [visit(*population), visit(*reference)] {
                    self.provision.child(children, child)?;
                }
                Exit::Collapse {
                    count: 2,
                    read: Some((node, ambient)),
                    value: Some(ambient),
                }
            }
            NodeKind::Pre(operand) => {
                self.provision
                    .child(children, Step::Visit(node.at(*operand), Observation::Pre))?;
                Exit::Pass
            }
            NodeKind::Value(operand) | NodeKind::Coerce(operand, _) => {
                self.provision.child(children, visit(*operand))?;
                Exit::Pass
            }
            NodeKind::Let {
                slot, value, body, ..
            } => {
                for child in [visit(*value), Step::Let(*slot, node.at(*body), ambient)] {
                    self.provision.child(children, child)?;
                }
                Exit::Pass
            }
            NodeKind::Query {
                slot, source, body, ..
            } => {
                for child in [visit(*source), Step::Query(*slot, node.at(*body), ambient)] {
                    self.provision.child(children, child)?;
                }
                Exit::Pass
            }
            NodeKind::Fold {
                accumulator,
                binder,
                source,
                step,
                identity,
                ..
            } => {
                for child in [
                    visit(*source),
                    Step::Fold {
                        binder: *binder,
                        accumulator: *accumulator,
                        identity: identity.map(|identity| node.at(identity)),
                        step: node.at(*step),
                        ambient,
                    },
                ] {
                    self.provision.child(children, child)?;
                }
                Exit::Pass
            }
            NodeKind::If {
                condition,
                then,
                otherwise,
            } => {
                for child in [visit(*condition), visit(*then), visit(*otherwise)] {
                    self.provision.child(children, child)?;
                }
                Exit::If
            }
            _ => {
                let mut count = 0;
                node.try_for_each_child(&mut |child| {
                    self.provision.work(1)?;
                    self.provision
                        .child(children, Step::Visit(child, ambient))?;
                    count += 1;
                    Ok(())
                })?;
                Exit::Collapse {
                    count,
                    read: None,
                    value: None,
                }
            }
        })
    }
}

impl<'n, N: ReadNode<'n>, P: ObservationProvision> filament_walk::Walk for Walk<'n, '_, N, P> {
    type Node = Step<N>;
    type Frame = Exit<N>;
    type Stop = P::Error;

    fn enter(
        &mut self,
        step: Step<N>,
        children: &mut filament_walk::Children<'_, Step<N>>,
    ) -> ControlFlow<P::Error, Exit<N>> {
        let outcome = (|| {
            self.provision.work(1)?;
            self.provision.frame()?;
            Ok(match step {
                Step::Visit(node, ambient) => self.visit(node, ambient, children)?,
                Step::Let(slot, body, ambient) => {
                    let bound = self.results.pop().flatten();
                    self.provision.bind(&mut self.binders, slot, bound)?;
                    self.provision.child(children, Step::Visit(body, ambient))?;
                    Exit::Pass
                }
                Step::Query(slot, body, ambient) => {
                    let bound = self.results.pop().flatten();
                    self.provision.bind(&mut self.binders, slot, bound)?;
                    self.provision.child(children, Step::Visit(body, ambient))?;
                    Exit::Collapse {
                        count: 1,
                        read: None,
                        value: None,
                    }
                }
                Step::Fold {
                    binder,
                    accumulator,
                    identity,
                    step,
                    ambient,
                } => {
                    let bound = self.results.pop().flatten();
                    self.provision.bind(&mut self.binders, binder, bound)?;
                    self.provision.bind(&mut self.binders, accumulator, None)?;
                    if let Some(identity) = identity {
                        self.provision
                            .child(children, Step::Visit(identity, ambient))?;
                    }
                    self.provision.child(children, Step::Visit(step, ambient))?;
                    Exit::Collapse {
                        count: 1 + usize::from(identity.is_some()),
                        read: None,
                        value: None,
                    }
                }
            })
        })();
        match outcome {
            Ok(frame) => ControlFlow::Continue(frame),
            Err(original) => ControlFlow::Break(original),
        }
    }

    fn exit(&mut self, exit: Exit<N>) -> ControlFlow<P::Error> {
        let result = (|| {
            self.provision.work(1)?;
            match exit {
                Exit::Pass => {}
                Exit::Attribute(location, ambient) => {
                    let read = self.results.pop().flatten().unwrap_or(ambient);
                    self.provision.push(&mut self.reads, (location, read))?;
                    self.provision.push(&mut self.results, Some(read))?;
                }
                Exit::If => {
                    let otherwise = self.results.pop().flatten();
                    let then = self.results.pop().flatten();
                    self.results.pop();
                    self.provision
                        .push(&mut self.results, then.filter(|_| then == otherwise))?;
                }
                Exit::Collapse { count, read, value } => {
                    self.provision.work(count)?;
                    self.results
                        .truncate(self.results.len().saturating_sub(count));
                    if let Some((location, observation)) = read {
                        self.provision
                            .push(&mut self.reads, (location, observation))?;
                    }
                    self.provision.push(&mut self.results, value)?;
                }
            }
            Ok(())
        })();
        match result {
            Ok(()) => ControlFlow::Continue(()),
            Err(original) => ControlFlow::Break(original),
        }
    }
}

/// Admit one original native equality lookup against an as-yet unknown location.
///
/// `ExpressionLocation::eq` compares owner tags and scalar fields in constant
/// work. Its text comparison inspects at most the known row's text length, and
/// its parent-chain comparison returns at unequal depths before proceeding.
/// Consequently two visits to this row's original owner text and chain bound
/// the same native Eq against any candidate. This lends admission only: callers
/// still use the original equality implementation, without a copied comparator.
#[implements("FR-226-AC-13")]
pub fn admit_location_match_with_work<E>(
    location: &Location,
    work: &mut impl FnMut(u64) -> Result<(), E>,
) -> Result<(), E> {
    location_equal_with_work(location, location, work).map(|_| ())
}
