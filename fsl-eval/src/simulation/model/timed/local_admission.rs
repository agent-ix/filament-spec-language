// SPDX-License-Identifier: AGPL-3.0-or-later
//! Local timed-loop buffers under the existing model key policy.

use std::fmt::{self, Write};
use std::mem::size_of;

use ix_trace_rs::implements;

use super::super::key_budget::{KeyPolicy, ModelKeyError};
use crate::simulation::ExpansionFailure;

#[implements("FR-204-AC-45")]
pub(super) fn visit(policy: Option<&dyn KeyPolicy>) -> Result<(), ExpansionFailure> {
    if let Some(policy) = policy {
        policy.poll()?;
    }
    Ok(())
}

#[implements("FR-204-AC-45")]
pub(super) fn admit(policy: Option<&dyn KeyPolicy>, bytes: usize) -> Result<(), ExpansionFailure> {
    if let Some(policy) = policy {
        if bytes == usize::MAX {
            return Err(policy.fail(ModelKeyError::SizeOverflow));
        }
        policy.admit(bytes)?;
    }
    Ok(())
}

/// The present record field or authored tuple position `name` of `value`,
/// its declaration read under the policy's route bounds and storage.
#[implements("FR-204-AC-45")]
pub(super) fn component<'v>(
    typing: &super::super::encode::Typing<'_>,
    value: &'v filament_exact::Value,
    name: &str,
    policy: &dyn KeyPolicy,
) -> Result<Option<&'v filament_exact::Value>, ExpansionFailure> {
    policy.poll()?;
    typing
        .component(value, name, policy.bounds(), policy.storage())
        .map_err(|stop| policy.fail(ModelKeyError::Stopped(stop)))
}

#[implements("FR-204-AC-45")]
pub(super) fn text_copy(
    value: &str,
    policy: Option<&dyn KeyPolicy>,
) -> Result<String, ExpansionFailure> {
    let bytes = super::super::key_budget::copy_bytes(policy, value.as_bytes())?;
    // The source was UTF-8; copying it cannot introduce an invalid byte.
    String::from_utf8(bytes).map_err(|_| super::super::walk::stop(super::super::BROKEN))
}

#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn map_entry<K, V>(
    policy: Option<&dyn KeyPolicy>,
    _previous: usize,
) -> Result<(), ExpansionFailure> {
    // One complete tree node per entry, from the existing map owner. Admission
    // precedes insertion; prior entries' storage remains paid by the caller.
    let bytes = super::super::retained::map::<K, V>(1)
        .checked_sub(size_of::<std::collections::BTreeMap<K, V>>())
        .unwrap_or(usize::MAX);
    visit(policy)?;
    admit(policy, bytes)
}

#[implements("FR-204-AC-45")]
pub(super) fn formatted(
    args: fmt::Arguments<'_>,
    policy: Option<&dyn KeyPolicy>,
) -> Result<String, ExpansionFailure> {
    struct Output<'p> {
        text: String,
        policy: Option<&'p dyn KeyPolicy>,
        refused: Option<ExpansionFailure>,
    }
    impl Write for Output<'_> {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            let result = (|| {
                visit(self.policy)?;
                if let Some(policy) = self.policy {
                    let needed = self
                        .text
                        .len()
                        .checked_add(text.len())
                        .ok_or_else(|| policy.fail(ModelKeyError::SizeOverflow))?;
                    if needed > self.text.capacity() {
                        policy.admit(needed)?;
                        self.text
                            .try_reserve_exact(needed - self.text.len())
                            .map_err(|_| {
                                policy.fail(
                                    fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                                        requested: needed,
                                    }
                                    .into(),
                                )
                            })?;
                    }
                }
                self.text.push_str(text);
                Ok(())
            })();
            match result {
                Ok(()) => Ok(()),
                Err(error) => {
                    self.refused = Some(error);
                    Err(fmt::Error)
                }
            }
        }
    }
    let mut output = Output {
        text: String::new(),
        policy,
        refused: None,
    };
    if output.write_fmt(args).is_err() {
        return Err(output
            .refused
            .unwrap_or_else(|| super::super::walk::stop(super::super::BROKEN)));
    }
    Ok(output.text)
}
