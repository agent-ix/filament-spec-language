// SPDX-License-Identifier: AGPL-3.0-or-later
//! An iterative bottom-up fold over a tree of any depth (ADR-030 D-1.1,
//! FR-356).
//!
//! A recursive function over an input-sized structure uses one native stack
//! frame per level, so a deep enough input overflows the stack. [`fold`]
//! runs the same computation on an explicit heap stack: the caller
//! implements [`Fold`] on a struct that holds the walk's state, and the
//! adapter calls [`Fold::enter`] before a node's children, [`Fold::after_child`]
//! after each child and [`Fold::exit`] after the last. Depth is not a limit
//! anywhere. The heap holds one frame per open node and one queued entry per
//! child a node named (a child skipped by [`Flow::Skip`] stays queued until it
//! is popped), so a node costs its width on top of its depth.
//!
//! One result stack serves the whole walk, so a node costs no allocation of
//! its own. A parent can stop its remaining children from being entered
//! ([`Flow::Skip`]), which is how a short-circuit `&&` or `||` keeps its
//! right operand unread.
//!
//! ```
//! use fsl_foundation::walk::{fold, Entered, Fold, Kids};
//!
//! /// Nesting depth of `((()))`-like trees, given as child lists by index.
//! struct Depth<'t>(&'t [Vec<usize>]);
//!
//! impl Fold for Depth<'_> {
//!     type Node = usize;
//!     type Frame = ();
//!     type Out = usize;
//!     type Err = core::convert::Infallible;
//!
//!     fn enter(&mut self, node: usize, kids: &mut Kids<'_, '_, usize>) -> Result<Entered<(), usize>, Self::Err> {
//!         kids.extend(self.0[node].iter().copied());
//!         Ok(if self.0[node].is_empty() { Entered::Done(1) } else { Entered::Open(()) })
//!     }
//!
//!     fn exit(&mut self, (): (), kids: &mut [usize]) -> Result<usize, Self::Err> {
//!         Ok(1 + kids.iter().copied().max().unwrap_or(0))
//!     }
//! }
//!
//! let tree = [vec![1, 2], vec![3], vec![], vec![]];
//! assert_eq!(fold(&mut Depth(&tree), 0), Ok(3));
//! ```

use alloc::vec::Vec;
use core::cell::RefCell;
use core::ops::ControlFlow;
use filament_exact::{ReservationDenied, ValueFundingError, ValueFundingRequest};
use filament_walk::{walk, Children, Walk};
use filament_walk::{walk_reserved, Denied, Refusal, Reservation};
use ix_trace_rs::implements;

/// What [`Fold::enter`] decided about a node.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Entered<Frame, Out> {
    /// The node has children (possibly none). Its frame is kept until
    /// [`Fold::exit`].
    Open(Frame),
    /// The node is a leaf with this value. Nothing was pushed with
    /// [`Kids::push`], and neither [`Fold::after_child`] of this node nor
    /// [`Fold::exit`] runs for it.
    Done(Out),
}

/// What [`Fold::after_child`] decided about the rest of a node's children.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Flow {
    /// Enter the next child.
    Continue,
    /// Do not enter any further child of this node. Children already named
    /// by [`Fold::enter`] become no-ops: they are never entered, produce no
    /// result and trigger no callback.
    Skip,
}

/// A node the adapter has queued: the caller's handle and the open node
/// (by position on the open-frame stack) that owns it.
pub struct Slot<N> {
    node: N,
    parent: Option<usize>,
}

/// The children [`Fold::enter`] names for the node it is entering, in the
/// order they are to be entered.
pub struct Kids<'a, 'b, N> {
    children: &'a mut Children<'b, Slot<N>>,
    parent: usize,
    pushed: usize,
    before: Option<&'a dyn Fn(ValueFundingRequest) -> Result<(), ReservationDenied>>,
    overflow: Option<&'a dyn Fn() -> ReservationDenied>,
}

impl<N> Kids<'_, '_, N> {
    /// Name `node` as the next child to enter.
    pub fn push(&mut self, node: N) {
        let _ = self.try_push(node);
    }

    /// Name one actual ready child after the original caller's grants.
    /// The first denied grant/native growth names no later child.
    ///
    /// # Errors
    /// The marker for the original error retained by the funded runner.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn try_push(&mut self, node: N) -> Result<(), Refusal> {
        if self.children.refused() {
            return Err(Refusal::Denied { requested: 0 });
        }
        let Some(next) = self.pushed.checked_add(1) else {
            return Err(match self.overflow {
                Some(overflow) => {
                    let _ = overflow();
                    Refusal::Allocation { requested: usize::MAX }
                }
                None => Refusal::Allocation { requested: usize::MAX },
            });
        };
        if let Some(before) = self.before {
            before(ValueFundingRequest::Work { units: 1 })
                .map_err(|_| Refusal::Denied { requested: 0 })?;
            before(ValueFundingRequest::InitializePayload {
                initialized_bytes: core::mem::size_of::<Slot<N>>(),
            })
            .map_err(|_| Refusal::Denied {
                requested: core::mem::size_of::<Slot<N>>(),
            })?;
        }
        self.children
            .try_push(Slot {
                node,
                parent: Some(self.parent),
            })
            .map_err(|_| Refusal::Denied { requested: 0 })?;
        self.pushed = next;
        Ok(())
    }
}

impl<N> Extend<N> for Kids<'_, '_, N> {
    fn extend<I: IntoIterator<Item = N>>(&mut self, nodes: I) {
        for node in nodes {
            if self.try_push(node).is_err() {
                break;
            }
        }
    }
}

/// One bottom-up computation over a tree, run by [`fold`].
///
/// The implementing struct holds whatever state the computation shares
/// (an allocator, a meter, a log). Every callback takes `&mut self`, so the
/// state is usable in all three, in the same order the recursive body
/// touched it.
pub trait Fold {
    /// The handle of one node: a reference, an index, or a node together
    /// with an attribute inherited from its parent.
    type Node;
    /// What an open node keeps between [`Fold::enter`] and [`Fold::exit`].
    type Frame;
    /// The value of a finished node.
    type Out;
    /// The error that ends the walk, as the `?` of the recursive body did.
    type Err;

    /// Pre-order work for `node`. Name its children with `kids`, in the
    /// order they are to be entered, and return its frame, or
    /// [`Entered::Done`] for a leaf (then nothing may be named).
    ///
    /// # Errors
    ///
    /// An error ends the walk at once; no later callback runs.
    fn enter(
        &mut self,
        node: Self::Node,
        kids: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<Self::Frame, Self::Out>, Self::Err>;

    /// Called after each child of the node that owns `frame` finished,
    /// before the next child is entered, with that child's value.
    /// Returning [`Flow::Skip`] enters no further child of this node.
    ///
    /// # Errors
    ///
    /// An error ends the walk at once; no later callback runs.
    fn after_child(
        &mut self,
        frame: &mut Self::Frame,
        child: &Self::Out,
    ) -> Result<Flow, Self::Err> {
        let _ = (frame, child);
        Ok(Flow::Continue)
    }

    /// Post-order work. `kids` holds the values of this node's finished
    /// children in order; a child skipped by [`Flow::Skip`] has none. The
    /// adapter truncates `kids` right after this call, so `exit` may move the
    /// values out (for example with `core::mem::take`) instead of cloning.
    ///
    /// # Errors
    ///
    /// An error ends the walk at once; no later callback runs.
    fn exit(&mut self, frame: Self::Frame, kids: &mut [Self::Out]) -> Result<Self::Out, Self::Err>;
}

/// Run `site` over the tree below `root` and return the root's value, or the
/// first error a callback returned.
///
/// Native stack use is constant. The heap holds one open-frame entry per
/// entered node not yet exited, one result per finished child not yet
/// consumed, and one queued entry per child a node named and the walk has
/// not yet popped (a skipped child stays queued until popped), so a wide
/// node costs its width.
///
/// # Errors
///
/// The first error returned by a [`Fold`] callback.
pub fn fold<F: Fold>(site: &mut F, root: F::Node) -> Result<F::Out, F::Err> {
    fold_using(site, root, None, None, &|| false)
        .unwrap_or_else(|_| unreachable!("the ordinary fold has no controlled funding policy"))
}

/// Run the SAME original fold with the actual caller's native event owner.
/// Owned child/frame/result initialization is separate from physical capacity.
/// The native walk's private task scheduling is not an initialized-LEN view.
///
/// # Errors
/// Original caller/native storage failure, or the original Fold callback error
/// in the inner result. No cause is cloned or relabelled.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub fn fold_with_funding<F: Fold, E>(
    site: &mut F,
    root: F::Node,
    before: &dyn Fn(ValueFundingRequest) -> Result<(), E>,
    overflow: &dyn Fn() -> E,
) -> Result<Result<F::Out, F::Err>, ValueFundingError<E>> {
    let original = RefCell::new(None);
    let erased = |request| {
        if original.borrow().is_some() {
            return Err(ReservationDenied);
        }
        before(request).map_err(|error| {
            *original.borrow_mut() = Some(error);
            ReservationDenied
        })
    };
    let size_overflow = || {
        if original.borrow().is_none() {
            *original.borrow_mut() = Some(overflow());
        }
        ReservationDenied
    };
    let result = fold_using(site, root, Some(&erased), Some(&size_overflow), &|| {
        original.borrow().is_some()
    });
    if let Some(error) = original.into_inner() {
        return Err(ValueFundingError::Policy(error));
    }
    match result {
        Ok(result) => Ok(result),
        Err(ValueFundingError::Allocation { requested }) => {
            Err(ValueFundingError::Allocation { requested })
        }
        Err(ValueFundingError::Capacity { requested }) => {
            Err(ValueFundingError::Capacity { requested })
        }
        Err(ValueFundingError::Policy(_)) => {
            unreachable!("the erased caller error is retained before its marker")
        }
    }
}

/// Run the same fold with admission before every walk, frame, result and
/// queued-child growth. The reservation's original refusal is returned
/// unchanged; callback errors remain the inner result.
pub fn fold_reserved<F: Fold>(
    site: &mut F,
    root: F::Node,
    reservation: &mut dyn Reservation,
) -> Result<Result<F::Out, F::Err>, Refusal> {
    let shared = RefCell::new(reservation);
    let mut adapter = Adapter {
        site,
        frames: Vec::new(),
        results: Vec::new(),
        before: None,
        overflow: None,
        stopped: &|| false,
        reservation: Some(&shared),
    };
    let start = Slot {
        node: root,
        parent: None,
    };
    let walked = walk_reserved(&mut adapter, start, &mut SharedReservation(&shared))?;
    match walked {
        ControlFlow::Break(Stop::Callback(error)) => Ok(Err(error)),
        ControlFlow::Break(Stop::Reservation(error)) => Err(error),
        ControlFlow::Break(Stop::Funding(_)) => {
            unreachable!("reserved folds do not use the value-funding callback")
        }
        ControlFlow::Continue(()) => Ok(Ok(adapter
            .results
            .pop()
            .expect("a finished walk leaves the root's value on the result stack"))),
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn fold_using<F: Fold>(
    site: &mut F,
    root: F::Node,
    before: Option<&dyn Fn(ValueFundingRequest) -> Result<(), ReservationDenied>>,
    overflow: Option<&dyn Fn() -> ReservationDenied>,
    stopped: &dyn Fn() -> bool,
) -> Result<Result<F::Out, F::Err>, ValueFundingError<ReservationDenied>> {
    let mut adapter = Adapter {
        site,
        frames: Vec::new(),
        results: Vec::new(),
        before,
        overflow,
        stopped,
        reservation: None,
    };
    let start = Slot {
        node: root,
        parent: None,
    };
    if let Some(before) = before {
        before(ValueFundingRequest::Work { units: 1 }).map_err(ValueFundingError::Policy)?;
    }
    let walked = match before {
        None => Ok(walk(&mut adapter, start)),
        Some(before) => {
            let mut reservation = FundingReservation(before);
            walk_reserved(&mut adapter, start, &mut reservation).map_err(
                |original| match original {
                    Refusal::Allocation { requested } => {
                        ValueFundingError::Allocation { requested }
                    }
                    Refusal::Denied { .. } => ValueFundingError::Policy(ReservationDenied),
                },
            )
        }
    }?;
    match walked {
        ControlFlow::Break(Stop::Callback(error)) => Ok(Err(error)),
        ControlFlow::Break(Stop::Funding(error)) => Err(error),
        ControlFlow::Break(Stop::Reservation(_)) => {
            unreachable!("funded folds do not use the reservation adapter")
        }
        ControlFlow::Continue(()) => Ok(Ok(adapter
            .results
            .pop()
            .expect("a finished fold has its root result"))),
    }
}

struct FundingReservation<'a>(&'a dyn Fn(ValueFundingRequest) -> Result<(), ReservationDenied>);
impl Reservation for FundingReservation<'_> {
    #[implements("FR-226-AC-13")]
    fn reserve(&mut self, bytes: usize) -> Result<(), Denied> {
        (self.0)(ValueFundingRequest::Reserve { bytes }).map_err(|_| Denied)
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn push_ready<T>(
    values: &mut Vec<T>,
    ready: T,
    before: Option<&dyn Fn(ValueFundingRequest) -> Result<(), ReservationDenied>>,
    overflow: Option<&dyn Fn() -> ReservationDenied>,
) -> Result<(), ValueFundingError<ReservationDenied>> {
    if let Some(before) = before {
        before(ValueFundingRequest::Work { units: 1 }).map_err(ValueFundingError::Policy)?;
        let required = values.len().checked_add(1).ok_or_else(|| {
            ValueFundingError::Policy(overflow.expect("funded fold supplies size failure")())
        })?;
        if core::mem::size_of::<T>() != 0 {
            before(ValueFundingRequest::InitializePayload {
                initialized_bytes: core::mem::size_of::<T>(),
            })
            .map_err(ValueFundingError::Policy)?;
        }
        if required > values.capacity() {
            let requested =
                required
                    .checked_mul(core::mem::size_of::<T>())
                    .ok_or_else(|| {
                        ValueFundingError::Policy(overflow
                            .expect("funded fold supplies size failure")(
                        ))
                    })?;
            before(ValueFundingRequest::Reserve { bytes: requested })
                .map_err(ValueFundingError::Policy)?;
            values
                .try_reserve_exact(1)
                .map_err(|_| ValueFundingError::Allocation { requested })?;
        }
    }
    values.push(ready);
    Ok(())
}

/// An open node: the caller's frame, where its children's values start on
/// the shared result stack, and whether its remaining children are skipped.
struct Open<Frame> {
    frame: Frame,
    base: usize,
    skip: bool,
}

/// What the toolkit's frame records about an entered node.
#[derive(Clone, Copy)]
enum Kind {
    /// Has an entry on the open-frame stack.
    Open,
    /// A leaf; its value is already on the result stack.
    Leaf,
    /// Its parent skipped it; it does nothing.
    Skipped,
}

struct Marker {
    kind: Kind,
    parent: Option<usize>,
}

enum Stop<E> {
    Callback(E),
    Reservation(Refusal),
    Funding(ValueFundingError<ReservationDenied>),
}

struct SharedReservation<'a, 'r>(&'a RefCell<&'r mut dyn Reservation>);
impl Reservation for SharedReservation<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), Denied> {
        self.0.borrow_mut().reserve(bytes)
    }
}

fn grow<T>(
    reservation: &RefCell<&mut dyn Reservation>,
    list: &mut Vec<T>,
    additional: usize,
) -> Result<(), Refusal> {
    let needed = list
        .len()
        .checked_add(additional)
        .ok_or(Refusal::Allocation {
            requested: usize::MAX,
        })?;
    if needed <= list.capacity() {
        return Ok(());
    }
    let capacity = list
        .capacity()
        .checked_mul(2)
        .map(|capacity| capacity.max(needed).max(4))
        .ok_or(Refusal::Allocation {
            requested: usize::MAX,
        })?;
    let bytes = capacity
        .checked_mul(core::mem::size_of::<T>())
        .ok_or(Refusal::Allocation {
            requested: usize::MAX,
        })?;
    reservation
        .borrow_mut()
        .reserve(bytes)
        .map_err(|_| Refusal::Denied { requested: bytes })?;
    list.try_reserve_exact(capacity - list.len())
        .map_err(|_| Refusal::Allocation { requested: bytes })
}

struct Adapter<'s, 'r, F: Fold> {
    site: &'s mut F,
    frames: Vec<Open<F::Frame>>,
    results: Vec<F::Out>,
    before: Option<&'s dyn Fn(ValueFundingRequest) -> Result<(), ReservationDenied>>,
    overflow: Option<&'s dyn Fn() -> ReservationDenied>,
    stopped: &'s dyn Fn() -> bool,
    reservation: Option<&'s RefCell<&'r mut dyn Reservation>,
}

impl<F: Fold> Adapter<'_, '_, F> {
    /// A node finished with its value on top of the result stack: tell its
    /// parent.
    fn finished(
        &mut self,
        parent: Option<usize>,
    ) -> ControlFlow<Stop<F::Err>> {
        let Some(parent) = parent else {
            return ControlFlow::Continue(());
        };
        let (Some(open), Some(child)) = (self.frames.get_mut(parent), self.results.last()) else {
            unreachable!("a finished child has an open parent and a value");
        };
        match self.site.after_child(&mut open.frame, child) {
            Ok(Flow::Continue) => ControlFlow::Continue(()),
            Ok(Flow::Skip) => {
                open.skip = true;
                ControlFlow::Continue(())
            }
            Err(err) => ControlFlow::Break(Stop::Callback(err)),
        }
    }
}

impl<F: Fold> Walk for Adapter<'_, '_, F> {
    type Node = Slot<F::Node>;
    type Frame = Marker;
    type Stop = Stop<F::Err>;

    fn enter(
        &mut self,
        slot: Slot<F::Node>,
        children: &mut Children<'_, Slot<F::Node>>,
    ) -> ControlFlow<Self::Stop, Marker> {
        let parent = slot.parent;
        if parent.is_some_and(|at| self.frames.get(at).is_some_and(|open| open.skip)) {
            return ControlFlow::Continue(Marker {
                kind: Kind::Skipped,
                parent,
            });
        }
        let mut kids = Kids {
            children,
            parent: self.frames.len(),
            pushed: 0,
            before: self.before,
            overflow: self.overflow,
        };
        let entered = self.site.enter(slot.node, &mut kids);
        if (self.stopped)() {
            return ControlFlow::Break(Stop::Funding(ValueFundingError::Policy(
                ReservationDenied,
            )));
        }
        match entered {
            Err(err) => ControlFlow::Break(Stop::Callback(err)),
            Ok(Entered::Open(frame)) => {
                let open = Open {
                    frame,
                    base: self.results.len(),
                    skip: false,
                };
                if let Some(reservation) = self.reservation {
                    if let Err(error) = grow(reservation, &mut self.frames, 1) {
                        return ControlFlow::Break(Stop::Reservation(error));
                    }
                    self.frames.push(open);
                } else if let Err(error) = push_ready(
                    &mut self.frames,
                    open,
                    self.before,
                    self.overflow,
                ) {
                    return ControlFlow::Break(Stop::Funding(error));
                }
                ControlFlow::Continue(Marker {
                    kind: Kind::Open,
                    parent,
                })
            }
            Ok(Entered::Done(out)) => {
                assert_eq!(
                    kids.pushed, 0,
                    "Fold::enter returned Entered::Done after naming children; a leaf names none"
                );
                if let Some(reservation) = self.reservation {
                    if let Err(error) = grow(reservation, &mut self.results, 1) {
                        return ControlFlow::Break(Stop::Reservation(error));
                    }
                    self.results.push(out);
                } else if let Err(error) = push_ready(&mut self.results, out, self.before, self.overflow) {
                    return ControlFlow::Break(Stop::Funding(error));
                }
                ControlFlow::Continue(Marker {
                    kind: Kind::Leaf,
                    parent,
                })
            }
        }
    }

    fn exit(&mut self, marker: Marker) -> ControlFlow<Self::Stop> {
        match marker.kind {
            Kind::Skipped => ControlFlow::Continue(()),
            Kind::Leaf => self.finished(marker.parent),
            Kind::Open => {
                let open = self
                    .frames
                    .pop()
                    .expect("an exited node is the top open frame");
                let out = match self.site.exit(open.frame, &mut self.results[open.base..]) {
                    Ok(out) => out,
                    Err(err) => return ControlFlow::Break(Stop::Callback(err)),
                };
                self.results.truncate(open.base);
                if let Some(reservation) = self.reservation {
                    if let Err(error) = grow(reservation, &mut self.results, 1) {
                        return ControlFlow::Break(Stop::Reservation(error));
                    }
                    self.results.push(out);
                } else if let Err(error) = push_ready(&mut self.results, out, self.before, self.overflow) {
                    return ControlFlow::Break(Stop::Funding(error));
                }
                self.finished(marker.parent)
            }
        }
    }
}

#[cfg(test)]
mod funding_tests;

#[cfg(test)]
mod tests {
    // The crate is `no_std` without its `std` feature; the tests need threads.
    extern crate std;

    use super::{fold, Entered, Flow, Fold, Kids};
    use alloc::vec;
    use alloc::vec::Vec;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-356-AC-11")]
    fn reserved_fold_admits_hidden_growth_and_stops_before_denied_expansion() {
        use super::{fold_reserved, Denied, Refusal, Reservation};

        struct Census {
            entered: Vec<usize>,
            exited: Vec<usize>,
            queued: usize,
        }
        impl Fold for Census {
            type Node = usize;
            type Frame = [u8; 73];
            type Out = u16;
            type Err = Refusal;

            fn enter(
                &mut self,
                node: usize,
                kids: &mut Kids<'_, '_, usize>,
            ) -> Result<Entered<Self::Frame, Self::Out>, Self::Err> {
                self.entered.push(node);
                if node == 0 {
                    for child in [1, 2] {
                        kids.try_push(child)?;
                        self.queued += 1;
                    }
                    Ok(Entered::Open([0; 73]))
                } else {
                    Ok(Entered::Done(node as u16))
                }
            }

            fn exit(&mut self, _: Self::Frame, children: &mut [u16]) -> Result<u16, Refusal> {
                self.exited.push(0);
                Ok(children.iter().sum())
            }
        }

        struct Charges {
            asks: Vec<usize>,
            deny: Option<usize>,
        }
        impl Reservation for Charges {
            fn reserve(&mut self, bytes: usize) -> Result<(), Denied> {
                let index = self.asks.len();
                self.asks.push(bytes);
                if self.deny == Some(index) {
                    Err(Denied)
                } else {
                    Ok(())
                }
            }
        }

        let fresh = || Census {
            entered: Vec::new(),
            exited: Vec::new(),
            queued: 0,
        };
        let mut plain = fresh();
        assert_eq!(fold(&mut plain, 0), Ok(3));
        let mut admitted = fresh();
        let mut charges = Charges {
            asks: Vec::new(),
            deny: None,
        };
        assert_eq!(fold_reserved(&mut admitted, 0, &mut charges), Ok(Ok(3)));
        assert_eq!(admitted.entered, plain.entered);
        assert_eq!(admitted.exited, plain.exited);
        assert_eq!(admitted.queued, 2);
        let frame_bytes = 4 * core::mem::size_of::<super::Open<[u8; 73]>>();
        let output_bytes = 4 * core::mem::size_of::<u16>();
        assert!(charges.asks.contains(&frame_bytes));
        assert!(charges.asks.contains(&output_bytes));

        for denied_at in 0..charges.asks.len() {
            let mut refused = fresh();
            let mut denial = Charges {
                asks: Vec::new(),
                deny: Some(denied_at),
            };
            let result = fold_reserved(&mut refused, 0, &mut denial);
            assert_eq!(
                result,
                Err(Refusal::Denied {
                    requested: charges.asks[denied_at],
                })
            );
            assert_eq!(denial.asks, charges.asks[..=denied_at]);
            assert!(plain.entered.starts_with(&refused.entered));
            assert!(refused.exited.is_empty());
            if charges.asks[denied_at] == frame_bytes {
                assert_eq!(refused.entered, [0]);
            }
            if charges.asks[denied_at] == output_bytes {
                assert_eq!(refused.entered, [0, 1]);
            }
            if denied_at == 1 {
                assert_eq!(refused.queued, 0);
            }
        }
    }

    const DEPTH: usize = 100_000;
    const SMALL_STACK: usize = 512 * 1024;

    /// A formula in an arena; children have smaller indexes, and the tree is
    /// a flat `Vec`, so building and dropping it never recurses.
    #[derive(Clone, Copy)]
    enum Op {
        /// `None` models an operand that is out of range: reading it fails.
        Leaf(Option<bool>),
        Not(usize),
        And(usize, usize),
        Or(usize, usize),
    }

    fn on_small_stack(run: impl FnOnce() + Send + 'static) {
        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn(run)
            .expect("the thread starts")
            .join()
            .expect("the fold does not overflow the stack");
    }

    /// The recursive body the fold replaces: `&&` and `||` short-circuit and
    /// an out-of-range leaf is an `Err` naming it, raised only when read.
    fn eval(tree: &[Op], at: usize, log: &mut Vec<usize>) -> Result<bool, usize> {
        log.push(at);
        match tree[at] {
            Op::Leaf(Some(value)) => Ok(value),
            Op::Leaf(None) => Err(at),
            Op::Not(child) => Ok(!eval(tree, child, log)?),
            Op::And(left, right) => Ok(eval(tree, left, log)? && eval(tree, right, log)?),
            Op::Or(left, right) => Ok(eval(tree, left, log)? || eval(tree, right, log)?),
        }
    }

    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Kind {
        Not,
        And,
        Or,
    }

    /// The same computation as [`eval`] on the adapter.
    struct Logic<'t> {
        tree: &'t [Op],
        entered: Vec<usize>,
        /// `(frame kind, number of child values seen by exit)` per exit.
        exits: Vec<(Kind, usize)>,
    }

    impl<'t> Logic<'t> {
        fn new(tree: &'t [Op]) -> Self {
            Self {
                tree,
                entered: Vec::new(),
                exits: Vec::new(),
            }
        }
    }

    impl Fold for Logic<'_> {
        type Node = usize;
        type Frame = Kind;
        type Out = bool;
        type Err = usize;

        fn enter(
            &mut self,
            at: usize,
            kids: &mut Kids<'_, '_, usize>,
        ) -> Result<Entered<Kind, bool>, usize> {
            self.entered.push(at);
            match self.tree[at] {
                Op::Leaf(Some(value)) => Ok(Entered::Done(value)),
                Op::Leaf(None) => Err(at),
                Op::Not(child) => {
                    kids.push(child);
                    Ok(Entered::Open(Kind::Not))
                }
                Op::And(left, right) => {
                    kids.extend([left, right]);
                    Ok(Entered::Open(Kind::And))
                }
                Op::Or(left, right) => {
                    kids.extend([left, right]);
                    Ok(Entered::Open(Kind::Or))
                }
            }
        }

        fn after_child(&mut self, kind: &mut Kind, child: &bool) -> Result<Flow, usize> {
            let decided = match kind {
                Kind::Not => false,
                Kind::And => !*child,
                Kind::Or => *child,
            };
            Ok(if decided { Flow::Skip } else { Flow::Continue })
        }

        fn exit(&mut self, kind: Kind, kids: &mut [bool]) -> Result<bool, usize> {
            self.exits.push((kind, kids.len()));
            Ok(match kind {
                Kind::Not => !kids[0],
                Kind::And => kids.iter().all(|kid| *kid),
                Kind::Or => kids.iter().any(|kid| *kid),
            })
        }
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % u64::try_from(bound).expect("bound fits")).expect("fits")
        }
    }

    /// Build a random formula of at most `depth` levels; the root is last.
    fn random(rng: &mut Rng, tree: &mut Vec<Op>, depth: usize) -> usize {
        let choice = if depth == 0 { 0 } else { rng.below(4) };
        let op = match choice {
            0 => Op::Leaf(match rng.below(5) {
                0 => None,
                1 | 2 => Some(false),
                _ => Some(true),
            }),
            1 => Op::Not(random(rng, tree, depth - 1)),
            2 => {
                let left = random(rng, tree, depth - 1);
                Op::And(left, random(rng, tree, depth - 1))
            }
            _ => {
                let left = random(rng, tree, depth - 1);
                Op::Or(left, random(rng, tree, depth - 1))
            }
        };
        tree.push(op);
        tree.len() - 1
    }

    /// Short-circuit `&&`/`||` with an erroring operand: the result, the
    /// error value and the set and order of nodes entered equal the
    /// recursive body's, on every random shape.
    #[test]
    fn short_circuit_and_errors_match_the_recursive_body() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let mut errors = 0;
        let mut skips = 0;
        for _ in 0..3000 {
            let mut tree = Vec::new();
            let depth = 1 + rng.below(6);
            let root = random(&mut rng, &mut tree, depth);
            let mut expected_log = Vec::new();
            let expected = eval(&tree, root, &mut expected_log);
            let mut site = Logic::new(&tree);
            assert_eq!(fold(&mut site, root), expected);
            assert_eq!(site.entered, expected_log);
            errors += usize::from(expected.is_err());
            skips += site.exits.iter().filter(|(_, kids)| *kids == 1).count();
        }
        assert!(errors > 100, "the generator exercises errors: {errors}");
        assert!(skips > 100, "the generator exercises skips: {skips}");
    }

    /// A skipped right operand is never entered, so an out-of-range leaf
    /// there does not fail, and its parent's `exit` sees one child value.
    #[test]
    fn skipped_children_are_not_entered_and_leave_no_value() {
        let tree = [
            Op::Leaf(Some(false)),
            Op::Leaf(None),
            Op::And(0, 1),
            Op::Leaf(Some(true)),
            Op::Or(2, 3),
        ];
        let mut site = Logic::new(&tree);
        assert_eq!(fold(&mut site, 4), Ok(true));
        assert_eq!(site.entered, [4, 2, 0, 3]);
        assert_eq!(site.exits, [(Kind::And, 1), (Kind::Or, 2)]);
    }

    /// The skip flag belongs to the one open node: a sibling subtree of the
    /// node that skipped is entered normally, and the next operand of an
    /// outer node is entered.
    #[test]
    fn skip_does_not_leak_to_siblings_or_ancestors() {
        // And(Or(true, <unread>), And(false, <unread>)) then Or(that, true).
        let tree = [
            Op::Leaf(Some(true)),
            Op::Leaf(None),
            Op::Or(0, 1),
            Op::Leaf(Some(false)),
            Op::Leaf(None),
            Op::And(3, 4),
            Op::And(2, 5),
            Op::Leaf(Some(true)),
            Op::Or(6, 7),
        ];
        let mut site = Logic::new(&tree);
        assert_eq!(fold(&mut site, 8), Ok(true));
        assert_eq!(site.entered, [8, 6, 2, 0, 5, 3, 7]);
        assert_eq!(
            site.exits,
            [(Kind::Or, 1), (Kind::And, 1), (Kind::And, 2), (Kind::Or, 2)]
        );
    }

    /// A leaf root is the result; nothing is exited.
    #[test]
    fn a_leaf_root_is_its_own_value() {
        let tree = [Op::Leaf(Some(true))];
        let mut site = Logic::new(&tree);
        assert_eq!(fold(&mut site, 0), Ok(true));
        assert!(site.exits.is_empty());
    }

    /// A 100,000-deep chain folds on a 512 KiB stack.
    #[test]
    fn deep_chain_folds_on_a_small_stack() {
        on_small_stack(|| {
            let mut tree = vec![Op::Leaf(Some(true))];
            for at in 0..DEPTH {
                tree.push(Op::Not(at));
            }
            let mut site = Logic::new(&tree);
            assert_eq!(fold(&mut site, DEPTH), Ok(true));
            assert_eq!(site.entered.len(), DEPTH + 1);
            assert_eq!(site.exits.len(), DEPTH);
        });
    }

    /// A 100,000-deep tree with a leaf sibling at every level folds on a
    /// 512 KiB stack, with every sibling read.
    #[test]
    fn deep_wide_tree_folds_on_a_small_stack() {
        on_small_stack(|| {
            let mut tree = vec![Op::Leaf(Some(true))];
            for _ in 0..DEPTH {
                let spine = tree.len() - 1;
                tree.push(Op::Leaf(Some(true)));
                tree.push(Op::And(tree.len() - 1, spine));
            }
            let root = tree.len() - 1;
            let mut site = Logic::new(&tree);
            assert_eq!(fold(&mut site, root), Ok(true));
            assert_eq!(site.entered.len(), 2 * DEPTH + 1);
            assert!(site.exits.iter().all(|(_, kids)| *kids == 2));
        });
    }

    /// Every level of a 100,000-deep chain skips its unread right operand
    /// (an out-of-range leaf that would fail if entered), on a small stack.
    #[test]
    fn deep_skips_never_enter_the_skipped_operand() {
        on_small_stack(|| {
            let mut tree = vec![Op::Leaf(Some(false)), Op::Leaf(None)];
            let mut spine = 0;
            for _ in 0..DEPTH {
                tree.push(Op::And(spine, 1));
                spine = tree.len() - 1;
            }
            let root = spine;
            let mut site = Logic::new(&tree);
            assert_eq!(fold(&mut site, root), Ok(false));
            assert_eq!(site.entered.len(), DEPTH + 1);
            assert!(site.exits.iter().all(|(_, kids)| *kids == 1));
        });
    }

    /// An error in a deep tree propagates, and no node after it is entered.
    #[test]
    fn deep_error_propagates_on_a_small_stack() {
        on_small_stack(|| {
            let mut tree = vec![Op::Leaf(None)];
            for at in 0..DEPTH {
                tree.push(Op::Not(at));
            }
            let mut site = Logic::new(&tree);
            assert_eq!(fold(&mut site, DEPTH), Err(0));
            assert_eq!(site.entered.len(), DEPTH + 1);
            assert!(site.exits.is_empty());
        });
    }

    /// A value that cannot be cloned: moving it out of `kids` is the only way
    /// to pass it up.
    struct Owned(Vec<usize>);

    /// Builds one `Owned` per leaf and passes the same allocation up the whole
    /// chain by taking it out of `kids`.
    struct Moving {
        leaf_ptr: Option<*const usize>,
    }

    impl Fold for Moving {
        type Node = usize;
        type Frame = ();
        type Out = Owned;
        type Err = core::convert::Infallible;

        fn enter(
            &mut self,
            at: usize,
            kids: &mut Kids<'_, '_, usize>,
        ) -> Result<Entered<(), Owned>, Self::Err> {
            if at == 0 {
                let mut owned = Vec::with_capacity(DEPTH + 1);
                owned.push(0);
                self.leaf_ptr = Some(owned.as_ptr());
                return Ok(Entered::Done(Owned(owned)));
            }
            kids.push(at - 1);
            Ok(Entered::Open(()))
        }

        fn exit(&mut self, (): (), kids: &mut [Owned]) -> Result<Owned, Self::Err> {
            let mut owned = core::mem::take(&mut kids[0].0);
            owned.push(owned.len());
            Ok(Owned(owned))
        }
    }

    /// `exit` may move child values out of `kids`: a 100,000-deep chain of a
    /// non-`Clone` value passes one allocation up every level (no per-level
    /// copy), on a 512 KiB stack.
    #[test]
    fn exit_can_move_values_out_of_kids_on_a_deep_chain() {
        on_small_stack(|| {
            let mut site = Moving { leaf_ptr: None };
            let Ok(Owned(out)) = fold(&mut site, DEPTH);
            assert_eq!(out.len(), DEPTH + 1);
            assert_eq!(out.last(), Some(&DEPTH));
            assert_eq!(Some(out.as_ptr()), site.leaf_ptr);
        });
    }

    /// A leaf that names children breaks the contract; the adapter refuses in
    /// every build profile.
    #[test]
    #[should_panic(expected = "a leaf names none")]
    fn a_leaf_that_names_children_panics() {
        struct Bad;

        impl Fold for Bad {
            type Node = u8;
            type Frame = ();
            type Out = ();
            type Err = core::convert::Infallible;

            fn enter(
                &mut self,
                _: u8,
                kids: &mut Kids<'_, '_, u8>,
            ) -> Result<Entered<(), ()>, Self::Err> {
                kids.push(1);
                Ok(Entered::Done(()))
            }

            fn exit(&mut self, (): (), _: &mut [()]) -> Result<(), Self::Err> {
                Ok(())
            }
        }

        let _ = fold(&mut Bad, 0);
    }

    /// Which callback fails, for [`Failing`].
    #[derive(Clone, Copy, PartialEq)]
    enum Fail {
        Enter,
        AfterChild,
        Exit,
    }

    /// A tree given as child lists, whose callbacks record themselves and
    /// fail at the first call of one chosen kind.
    struct Failing<'t> {
        children: &'t [Vec<usize>],
        fail: Fail,
        events: Vec<&'static str>,
    }

    impl Fold for Failing<'_> {
        type Node = usize;
        type Frame = ();
        type Out = ();
        type Err = &'static str;

        fn enter(
            &mut self,
            at: usize,
            kids: &mut Kids<'_, '_, usize>,
        ) -> Result<Entered<(), ()>, &'static str> {
            self.events.push("enter");
            if self.fail == Fail::Enter && at == 1 {
                return Err("enter");
            }
            kids.extend(self.children[at].iter().copied());
            Ok(if self.children[at].is_empty() {
                Entered::Done(())
            } else {
                Entered::Open(())
            })
        }

        fn after_child(&mut self, (): &mut (), (): &()) -> Result<Flow, &'static str> {
            self.events.push("after_child");
            if self.fail == Fail::AfterChild {
                return Err("after_child");
            }
            Ok(Flow::Continue)
        }

        fn exit(&mut self, (): (), _kids: &mut [()]) -> Result<(), &'static str> {
            self.events.push("exit");
            if self.fail == Fail::Exit {
                return Err("exit");
            }
            Ok(())
        }
    }

    /// An error from any callback is the walk's result and ends it: the
    /// failing call is the last one made, whatever siblings were queued.
    #[test]
    fn an_error_from_any_callback_ends_the_walk() {
        // 0 has children 1, 2, 3; 1 has a child 4.
        let children = [vec![1, 2, 3], vec![4], vec![], vec![], vec![]];
        let cases: [(Fail, &[&str]); 3] = [
            (Fail::Enter, &["enter", "enter"]),
            (
                Fail::AfterChild,
                &["enter", "enter", "enter", "after_child"],
            ),
            (
                Fail::Exit,
                &["enter", "enter", "enter", "after_child", "exit"],
            ),
        ];
        for (fail, events) in cases {
            let mut site = Failing {
                children: &children,
                fail,
                events: Vec::new(),
            };
            let expected = events[events.len() - 1];
            assert_eq!(fold(&mut site, 0), Err(expected));
            assert_eq!(site.events, events);
        }
    }

    /// A stateful site (an id allocator whose order is observable): `enter`
    /// takes a pre-order ticket, `exit` allocates the node's id after its
    /// children's, and an attribute flows down in the node handle. The
    /// allocation table equals the recursive body's.
    #[test]
    fn stateful_allocation_order_matches_the_recursive_body() {
        struct Lowering<'t> {
            tree: &'t [Op],
            tickets: Vec<(usize, bool)>,
            table: Vec<(usize, bool, Vec<usize>)>,
        }

        impl Lowering<'_> {
            fn add(&mut self, at: usize, positive: bool, kids: &[usize]) -> usize {
                self.table.push((at, positive, kids.to_vec()));
                self.table.len() - 1
            }

            fn lower(&mut self, at: usize, positive: bool) -> usize {
                self.tickets.push((at, positive));
                match self.tree[at] {
                    Op::Leaf(_) => self.add(at, positive, &[]),
                    Op::Not(child) => {
                        let id = self.lower(child, !positive);
                        self.add(at, positive, &[id])
                    }
                    Op::And(left, right) | Op::Or(left, right) => {
                        let left = self.lower(left, positive);
                        let right = self.lower(right, positive);
                        self.add(at, positive, &[left, right])
                    }
                }
            }
        }

        impl Fold for Lowering<'_> {
            type Node = (usize, bool);
            type Frame = (usize, bool);
            type Out = usize;
            type Err = core::convert::Infallible;

            fn enter(
                &mut self,
                (at, positive): (usize, bool),
                kids: &mut Kids<'_, '_, (usize, bool)>,
            ) -> Result<Entered<(usize, bool), usize>, Self::Err> {
                self.tickets.push((at, positive));
                match self.tree[at] {
                    Op::Leaf(_) => Ok(Entered::Done(self.add(at, positive, &[]))),
                    Op::Not(child) => {
                        kids.push((child, !positive));
                        Ok(Entered::Open((at, positive)))
                    }
                    Op::And(left, right) | Op::Or(left, right) => {
                        kids.extend([(left, positive), (right, positive)]);
                        Ok(Entered::Open((at, positive)))
                    }
                }
            }

            fn exit(
                &mut self,
                (at, positive): (usize, bool),
                kids: &mut [usize],
            ) -> Result<usize, Self::Err> {
                Ok(self.add(at, positive, kids))
            }
        }

        let mut rng = Rng(0xD1B5_4A32_D192_ED03);
        for _ in 0..1000 {
            let mut tree = Vec::new();
            let depth = 1 + rng.below(7);
            let root = random(&mut rng, &mut tree, depth);
            let mut oracle = Lowering {
                tree: &tree,
                tickets: Vec::new(),
                table: Vec::new(),
            };
            let expected = oracle.lower(root, true);
            let mut site = Lowering {
                tree: &tree,
                tickets: Vec::new(),
                table: Vec::new(),
            };
            let Ok(id) = fold(&mut site, (root, true));
            assert_eq!(id, expected);
            assert_eq!(site.table, oracle.table);
            assert_eq!(site.tickets, oracle.tickets);
        }
    }
}
