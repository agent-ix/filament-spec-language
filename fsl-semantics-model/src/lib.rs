// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
// Every kernel operation takes the caller's bounds and storage owner as its
// last two parameters, so admission and observation entry points exceed the
// default argument count.
#![allow(clippy::too_many_arguments)]
//! ADR-041 rank-1 domain model semantics.

use fsl_semantics_value::value;

pub mod model;

// The model unit tests arm native allocation failures; the owner's allocator
// keeps denial thread-local so other tests in this binary use System normally.
#[cfg(all(test, not(feature = "allocation-counter-tests")))]
#[global_allocator]
static TEST_ALLOCATOR: fsv_failing_allocator::FailingAllocator =
    fsv_failing_allocator::FailingAllocator;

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

#[cfg(test)]
pub(crate) mod small_stack {
    pub(crate) const STACK: usize = 512 * 1024;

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
}
