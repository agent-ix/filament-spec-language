// SPDX-License-Identifier: AGPL-3.0-or-later
//! Facade access to the base crate's checked-body scans.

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
    use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};

    /// A deep nesting that overflows a 512 KiB stack when walked recursively.
    pub const DEPTH: usize = 100_000;
    /// The stack size the stack-safety tests run on.
    pub const SMALL_STACK: usize = 512 * 1024;

    /// Bounds and a storage owner generous enough for the deep inputs.
    pub fn limits() -> (Bounds, StorageBudget) {
        let values = ValueLimits {
            integer_bits: 1 << 16,
            decimal_digits: 1 << 16,
            scale_expansion: 1 << 16,
            text_input_bytes: 1 << 16,
            text_scalars: 1 << 16,
            normalized_scalars: 1 << 16,
            unit_edges: 1 << 16,
            value_occurrences: 1 << 16,
        };
        (
            Bounds::new(values, Cancel::new()),
            StorageBudget::new(StorageClass::Workspace, 1 << 30),
        )
    }

    /// A node id distinguished by `ordinal`.
    pub fn id(ordinal: u64) -> CheckedNodeId {
        let (bounds, storage) = limits();
        let key = fsl_semantics::check::structural_node_key(
            "pkg",
            vec![filament_exact::PathSegment::Text("k".to_owned())],
            ordinal,
            &bounds,
            &storage,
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
