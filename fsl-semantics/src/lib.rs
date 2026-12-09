// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! ADR-011 §6.1 layer 3: FSL's semantic core (ADR-011 §7.3 X-6).
//!
//! In §6.1's order, `semantic_value < model < library < check core`:
//!
//! - [`value`]: the §6.2 `semantic_value` modules (definitions, enumerations,
//!   units, quantities, declarations, containment, semantic nodes), plus
//!   `value::model_query` (§6.2 `model`);
//! - [`model`]: domain packages, keys, normalization, dispatch, population
//!   and conformance, with `model::intake`, the only module that names the
//!   FCD crates;
//! - [`library`]: library resolution, package identity and the complete-V1
//!   definition bundle (`library::bundle`);
//! - [`check`] and [`family`]: the S3 check core, its family checkers and the
//!   check-core family contract.
//!
//! This crate depends on layer 2 (`fsl-forms`), F (`fsl-foundation`) and K
//! (`filament-exact`) only. It never parses: callers pass the values they pulled
//! out of their own parse. Later layers (the checked package, the S6a
//! evaluator, SEAM and native tooling) live in `filament-spec-language` and
//! depend on this crate, never the other way.

pub mod check;
mod fault;
pub use check::evaluator;
pub use check::{clock_reference_target, PackageDeclarations};
pub use check::{CheckedExpression, CheckedNode, FormedUnits, FslCheckedGraph as CheckedGraph};
pub use check::{RewardEvaluationFailure, RewardEvaluator};
pub use source::CheckedBody;
pub mod family;
pub mod library;
pub mod model;
pub mod source;
pub mod value;
pub use check::StatePredicate;

#[cfg(test)]
pub(crate) fn test_package_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> Result<model::intake::ModelPackageInput, String> {
    let mut input = model::intake::ModelPackageInput::new();
    for bytes in documents {
        let mut deserializer = serde_json::Deserializer::from_slice(bytes);
        deserializer.disable_recursion_limit();
        let value: serde_json::Value = serde::Deserialize::deserialize(&mut deserializer)
            .map_err(|error| error.to_string())?;
        let identity = value
            .get("package")
            .and_then(|package| package.get("identity"))
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| "fixture has no package.identity".to_owned())?
            .to_owned();
        input
            .insert(
                identity,
                model::intake::ModelPackageDocument::from_value(value),
                bytes.len() as u64,
            )
            .map_err(|duplicate| duplicate.to_string())?;
    }
    Ok(input)
}

#[cfg(all(test, not(feature = "allocation-counter-tests")))]
extern crate self as fsl_semantics;

#[cfg(all(test, not(feature = "allocation-counter-tests")))]
#[path = "../../tests/support/native_clock.rs"]
pub(crate) mod test_native_clock;

/// FR-286: the typed refusal pairs produced by semantic checking.
pub const CATALOG_PAIRS: &[fsl_foundation::diagnostic::CatalogCode] = &[
    fsl_foundation::diagnostic::CatalogCode::new("invalid_capability", "ambiguous-backend"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_capability", "unknown-backend"),
    fsl_foundation::diagnostic::CatalogCode::new("ill_typed", "type-mismatch"),
    fsl_foundation::diagnostic::CatalogCode::new("ill_typed", "unit-mismatch"),
    fsl_foundation::diagnostic::CatalogCode::new("ill_typed", "operator-ineligible"),
    fsl_foundation::diagnostic::CatalogCode::new("ill_typed", "non-boolean-root"),
    fsl_foundation::diagnostic::CatalogCode::new("missing_declaration", "missing-name"),
    fsl_foundation::diagnostic::CatalogCode::new("missing_declaration", "missing-selection"),
    fsl_foundation::diagnostic::CatalogCode::new("ambiguous_declaration", "ambiguous-name"),
    fsl_foundation::diagnostic::CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
    fsl_foundation::diagnostic::CatalogCode::new(
        "runtime_invariant",
        "established-invariant-broken",
    ),
    fsl_foundation::diagnostic::CatalogCode::new("stage_limit_exceeded", "node-count-exceeded"),
    fsl_foundation::diagnostic::CatalogCode::new("unsupported_construct", "declaration-form"),
    fsl_foundation::diagnostic::CatalogCode::new(
        "unsupported_projection",
        "unsupported-requested-capability",
    ),
];

// Private declared-type tests must reach Typer; the owner's allocator keeps
// denial thread-local so other library tests continue using System normally.
#[cfg(all(test, not(feature = "allocation-counter-tests")))]
#[global_allocator]
static TEST_ALLOCATOR: fsv_failing_allocator::FailingAllocator =
    fsv_failing_allocator::FailingAllocator;

/// The longest each explicit heap stack grew in this thread, by name, so a
/// test can show each stack grows by a constant per node already charged.
#[cfg(test)]
pub(crate) mod stack_peak {
    use std::cell::RefCell;
    use std::collections::BTreeMap;

    thread_local! {
        static PEAKS: RefCell<BTreeMap<&'static str, usize>> =
            const { RefCell::new(BTreeMap::new()) };
    }

    /// Record that `stack` holds `len` entries.
    pub(crate) fn note(stack: &'static str, len: usize) {
        PEAKS.with(|peaks| {
            let mut peaks = peaks.borrow_mut();
            let peak = peaks.entry(stack).or_insert(0);
            *peak = (*peak).max(len);
        });
    }

    /// Counts a `filament_walk` walk's task stack from the walker's side:
    /// entering a node trades its enter task for its frame and adds one
    /// task per child, and exiting drops the frame.
    pub(crate) struct Gauge {
        stack: &'static str,
        live: usize,
    }

    impl Gauge {
        /// A gauge for a walk that starts with its root's enter task.
        pub(crate) fn new(stack: &'static str) -> Self {
            Self { stack, live: 1 }
        }

        /// A node was entered and named `children` children.
        pub(crate) fn enter(&mut self, children: usize) {
            self.live += children;
            note(self.stack, self.live);
        }

        /// A node was exited.
        pub(crate) fn exit(&mut self) {
            self.live -= 1;
        }
    }

    /// The longest `stack` grew since the last call, which resets it.
    pub(crate) fn take(stack: &'static str) -> usize {
        PEAKS.with(|peaks| peaks.borrow_mut().remove(stack).unwrap_or(0))
    }
}

/// The small stack every `stack_safe_*` test of QSL-3864 runs on (FR-356-AC-9,
/// FR-356-AC-11, TC-902), in one place so no slice copies it.
#[cfg(test)]
pub(crate) mod small_stack {
    /// The stack of the thread a deep-input test runs on: 512 KiB.
    pub(crate) const STACK: usize = 512 * 1024;

    /// Run `body` on a thread with a [`STACK`]-byte stack and return its
    /// result. The body builds its input, runs the walk and drops the input
    /// on that thread, so a native recursion per level overflows the stack
    /// rather than the test harness thread. A panic in `body` is re-raised
    /// here with its own payload.
    pub(crate) fn on_small_stack<T: Send + 'static>(
        body: impl FnOnce() -> T + Send + 'static,
    ) -> T {
        let thread = std::thread::Builder::new()
            .stack_size(STACK)
            .spawn(body)
            .expect("the deep-input thread spawns");
        match thread.join() {
            Ok(result) => result,
            Err(payload) => std::panic::resume_unwind(payload),
        }
    }

    #[ix_trace_rs::trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_on_small_stack_runs_the_body_on_the_small_stack() {
        // The helper's own check: the body's result comes back, and a
        // frame-per-level recursion that fits 512 KiB at a shallow depth
        // runs on the spawned thread.
        fn depth(levels: usize) -> usize {
            if levels == 0 {
                0
            } else {
                1 + depth(levels - 1)
            }
        }
        assert_eq!(on_small_stack(|| depth(100)), 100);
    }

    #[ix_trace_rs::trace("FR-356-AC-11", "TC-902")]
    #[test]
    #[should_panic(expected = "the body panicked")]
    fn stack_safe_on_small_stack_reraises_a_panic() {
        on_small_stack(|| -> () { panic!("the body panicked") });
    }
}
