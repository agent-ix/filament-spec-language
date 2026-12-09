// SPDX-License-Identifier: AGPL-3.0-or-later
//! Iterative drop for deep owned trees (ADR-030 D-1 item 2, FR-356).
//!
//! A recursive owned type's derived `Drop` recurses once per level, so a
//! value nested deeper than the native stack allows overflows it. A type
//! whose `Drop` calls [`drop_children`] instead moves its nested values onto
//! a heap stack and drops them there, each already stripped of its own
//! children, so the native stack stays one level deep at any nesting.

use alloc::vec::Vec;
use ix_trace_rs::implements;

mod debug;
mod fold;
pub use debug::{debug_tree, DebugField, DebugNode};
pub use filament_walk::{Denied as ReservationDenied, Refusal as ReservationRefusal, Reservation};
pub use fold::{fold, fold_reserved, fold_with_funding, Entered, Flow, Fold, Kids};

/// Drop every value nested under `root` from an explicit heap stack.
///
/// Call it from `Drop::drop` of a recursive type. `take_children` moves the
/// nested values of the value it is given onto the list and leaves none
/// behind. Each value is dropped after its children were taken, so its own
/// `Drop` (which calls this function again) finds nothing to walk.
#[implements("FR-356-AC-8")]
pub fn drop_children<T>(root: &mut T, mut take_children: impl FnMut(&mut T, &mut Vec<T>)) {
    let mut pending = Vec::new();
    take_children(root, &mut pending);
    while let Some(mut value) = pending.pop() {
        take_children(&mut value, &mut pending);
    }
}

/// Drop shared or owned nested values from an explicit heap stack, for a
/// recursive type whose children are held through `Arc` or another owner a
/// walk cannot borrow mutably.
///
/// `pending` holds the first nested values. `release` takes one off the
/// stack and, when it is the last owner, moves that value's own nested
/// values onto it; a value that is still shared is dropped by `release`
/// without descending, since the other owner drops it later.
#[implements("FR-356-AC-8")]
pub fn drop_owned<T>(mut pending: Vec<T>, mut release: impl FnMut(T, &mut Vec<T>)) {
    while let Some(value) = pending.pop() {
        release(value, &mut pending);
    }
}

#[cfg(test)]
mod tests {
    // The crate is `no_std` without its `std` feature; the tests need threads.
    extern crate std;

    use super::drop_children;
    use alloc::boxed::Box;
    use alloc::vec::Vec;
    use core::sync::atomic::{AtomicUsize, Ordering};
    use ix_trace_rs::trace;

    const DEPTH: usize = 1_000_000;
    const SMALL_STACK: usize = 512 * 1024;

    /// A tree whose only nesting is an owned child list.
    struct Tree {
        children: Vec<Tree>,
        drops: &'static AtomicUsize,
    }

    impl Drop for Tree {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::Relaxed);
            drop_children(self, |tree, out| out.append(&mut tree.children));
        }
    }

    fn chain(depth: usize, drops: &'static AtomicUsize) -> Tree {
        let mut tree = Tree {
            children: Vec::new(),
            drops,
        };
        for _ in 1..depth {
            tree = Tree {
                children: alloc::vec![tree],
                drops,
            };
        }
        tree
    }

    /// FR-356-AC-8: a 1,000,000-deep chain drops on a 512 KiB stack (a
    /// recursive drop needs far more) and every value drops exactly once.
    #[trace("FR-356-AC-8")]
    #[test]
    fn deep_chain_drops_once_each_on_a_small_stack() {
        static DROPS: AtomicUsize = AtomicUsize::new(0);
        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn(|| drop(chain(DEPTH, &DROPS)))
            .expect("the thread starts")
            .join()
            .expect("the drop does not overflow the stack");
        assert_eq!(DROPS.load(Ordering::Relaxed), DEPTH);
    }

    /// A chain whose links are shared owners, as the checked package's are.
    struct Link {
        next: Option<alloc::sync::Arc<Link>>,
        drops: &'static AtomicUsize,
    }

    impl Drop for Link {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::Relaxed);
            let pending: Vec<_> = self.next.take().into_iter().collect();
            super::drop_owned(pending, |link, pending| {
                if let Ok(mut owned) = alloc::sync::Arc::try_unwrap(link) {
                    pending.extend(owned.next.take());
                }
            });
        }
    }

    /// FR-356-AC-8: a 1,000,000-long chain of `Arc` links drops once each on
    /// a 512 KiB stack, and a link another owner still holds is kept.
    #[trace("FR-356-AC-8")]
    #[test]
    fn deep_arc_chain_drops_once_each_on_a_small_stack() {
        static DROPS: AtomicUsize = AtomicUsize::new(0);
        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn(|| {
                let tail = alloc::sync::Arc::new(Link {
                    next: None,
                    drops: &DROPS,
                });
                let mut head = alloc::sync::Arc::clone(&tail);
                for _ in 1..DEPTH {
                    head = alloc::sync::Arc::new(Link {
                        next: Some(head),
                        drops: &DROPS,
                    });
                }
                drop(head);
                // The tail is still held here, so it has not dropped.
                assert_eq!(DROPS.load(Ordering::Relaxed), DEPTH - 1);
                drop(tail);
            })
            .expect("the thread starts")
            .join()
            .expect("the drop does not overflow the stack");
        assert_eq!(DROPS.load(Ordering::Relaxed), DEPTH);
    }

    /// FR-356-AC-8: a wide and deep tree (a spine with leaves at every level)
    /// drops every value once.
    #[trace("FR-356-AC-8")]
    #[test]
    fn deep_tree_with_siblings_drops_once_each_on_a_small_stack() {
        static DROPS: AtomicUsize = AtomicUsize::new(0);
        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn(|| {
                let mut tree = chain(1, &DROPS);
                for _ in 0..DEPTH / 2 {
                    tree = Tree {
                        children: alloc::vec![
                            Tree {
                                children: Vec::new(),
                                drops: &DROPS,
                            },
                            tree
                        ],
                        drops: &DROPS,
                    };
                }
                drop(Box::new(tree));
            })
            .expect("the thread starts")
            .join()
            .expect("the drop does not overflow the stack");
        assert_eq!(DROPS.load(Ordering::Relaxed), 1 + 2 * (DEPTH / 2));
    }
}
