// SPDX-License-Identifier: AGPL-3.0-or-later
//! Facade access to the base crate's checked-body scans.

pub(crate) use fsl_package_base::internal::term_scan::first_literal_type;
#[cfg(not(feature = "test-support"))]
pub(crate) use fsl_package_base::internal::term_scan::step_identity_field;
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub use fsl_package_base::internal::term_scan::step_identity_field;

/// Deep checked terms for tests. `CheckedTerm`'s own `Drop` and `Clone` are
/// the derived recursive ones, so a test that builds a deep term takes it
/// apart with [`dismantle`] rather than letting it drop.
#[cfg(any(test, feature = "test-support"))]
#[doc(hidden)]
pub mod deep {
    use filament_contract_model::{CheckedNodeId, CheckedTerm};

    /// A deep nesting that overflows a 512 KiB stack when walked recursively.
    pub const DEPTH: usize = 100_000;
    /// The stack size the stack-safety tests run on.
    pub const SMALL_STACK: usize = 512 * 1024;

    /// A node id distinguished by `ordinal`.
    pub fn id(ordinal: u64) -> CheckedNodeId {
        let key = fsl_semantics::check::structural_node_key(
            "pkg",
            vec![filament_exact::PathSegment::Text("k".to_owned())],
            ordinal,
        )
        .expect("a valid node key");
        crate::wire_id::structural_id(&key)
    }

    /// `depth` bindings, each named `name`, around `leaf`.
    pub fn binding_chain(depth: usize, name: &str, leaf: CheckedTerm) -> CheckedTerm {
        (0..depth).fold(leaf, |inner, _| CheckedTerm::binding(name, inner))
    }

    /// `depth` single-member aggregates around `leaf`.
    pub fn aggregate_chain(depth: usize, leaf: CheckedTerm) -> CheckedTerm {
        (0..depth).fold(leaf, |inner, _| CheckedTerm::aggregate(vec![inner]))
    }

    /// Run `body` on a 512 KiB thread and propagate its panic.
    pub fn on_small_stack<T: Send + 'static>(
        body: impl FnOnce() -> T + Send + 'static,
    ) -> T {
        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn(body)
            .expect("the thread starts")
            .join()
            .expect("the body does not overflow the stack")
    }

    /// Drop `term` without recursing: every nested term moves to a heap
    /// stack and drops with its children already taken.
    pub fn dismantle(term: CheckedTerm) {
        let mut pending = vec![term];
        while let Some(mut term) = pending.pop() {
            match &mut term {
                CheckedTerm::Aggregate { members, .. } => pending.append(members),
                CheckedTerm::Binding { value, .. } => {
                    pending.push(core::mem::replace(
                        &mut **value,
                        CheckedTerm::aggregate(Vec::new()),
                    ));
                }
                CheckedTerm::Application { arguments, .. } => pending.append(arguments),
                CheckedTerm::ExtensionForm { clauses, .. } => pending.append(clauses),
                _ => {}
            }
        }
    }
}
