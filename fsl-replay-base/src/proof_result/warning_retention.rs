// SPDX-License-Identifier: AGPL-3.0-or-later
//! One retained native warning list and borrowed views of its original pairs.

use filament_exact::{Bounds, Stop, StorageBudget};
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;

use super::{RecordedWarning, RetainedOutput, SharedOutput, TerminalValue};

#[cfg(any(test, feature = "test-support"))]
pub mod tests;

/// A warning on an EN-1 terminal record's `warnings` (FSpec FR-331).
pub type RecordWarning = fsl_foundation::diagnostic::LoadBufferingWarning<ModelTransition>;

/// Native warnings before retention, or the same immutable admitted source.
#[derive(Debug)]
pub struct RecordWarnings(Storage);

#[derive(Debug)]
enum Storage {
    Owned(Vec<RecordWarning>),
    Shared(RetainedWarningSource),
}

/// A handle to the original warning vector; cloning copies only the handle.
#[derive(Clone, Debug)]
pub struct RetainedWarningSource(SharedOutput<Vec<RecordWarning>>);

/// A checked borrowed wire view of one original load-buffering pair.
#[derive(Clone, Debug)]
pub struct RetainedLoadBufferingWarning {
    source: RetainedWarningSource,
    index: usize,
}

type SplitWarningsResult = Result<
    (
        RecordWarnings,
        TerminalValue,
        TerminalValue,
        Option<RetainedWarningSource>,
    ),
    (RecordWarnings, TerminalValue, Stop),
>;

impl From<Vec<RecordWarning>> for RecordWarnings {
    #[implements("FR-226-AC-6")]
    fn from(warnings: Vec<RecordWarning>) -> Self {
        Self(Storage::Owned(warnings))
    }
}

impl Default for RecordWarnings {
    fn default() -> Self {
        Vec::new().into()
    }
}

impl std::ops::Deref for RecordWarnings {
    type Target = [RecordWarning];

    #[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
    fn deref(&self) -> &Self::Target {
        match &self.0 {
            Storage::Owned(warnings) => warnings,
            Storage::Shared(source) => source.0.as_slice(),
        }
    }
}

impl RecordWarnings {
    /// Retain both native sources atomically under the original request owner.
    /// Denial returns both inputs before allocation or storage normalization.
    /// Empty warning lists need no shared source allocation.
    #[allow(
        clippy::result_large_err,
        reason = "Return both original native sources on denial"
    )]
    #[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
    pub fn try_split_with_value(
        self,
        value: TerminalValue,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> SplitWarningsResult {
        let warning_storage = match &self.0 {
            Storage::Owned(warnings) if !warnings.is_empty() => {
                match RetainedOutput::<Vec<RecordWarning>>::reserve(bounds, storage) {
                    Ok(lease) => Some(lease),
                    Err(stop) => return Err((self, value, stop)),
                }
            }
            Storage::Owned(_) | Storage::Shared(_) => None,
        };
        let (native, terminal) = match value.try_split_for_retention(bounds, storage) {
            Ok(values) => values,
            Err((original, stop)) => return Err((self, original, stop)),
        };
        let source = match self.0 {
            Storage::Owned(warnings) if warnings.is_empty() => {
                return Ok((Self(Storage::Owned(warnings)), native, terminal, None))
            }
            Storage::Owned(warnings) => RetainedWarningSource(RetainedOutput::from_reserved(
                warnings,
                warning_storage.expect("a nonempty owned warning list was reserved above"),
            )),
            Storage::Shared(source) => source,
        };
        Ok((
            Self(Storage::Shared(source.clone())),
            native,
            terminal,
            Some(source),
        ))
    }

    /// Move an owned legacy warning list, or forward its already admitted source.
    /// No retained native transition is copied by the shared route.
    #[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
    pub(super) fn into_terminal_warnings(self) -> TerminalWarnings {
        match self.0 {
            Storage::Owned(warnings) => TerminalWarnings::Owned(
                warnings
                    .into_iter()
                    .map(|warning| {
                        let RecordWarning::LoadBufferingShape { load, store } = warning;
                        RecordedWarning::LoadBufferingShape {
                            load: crate::shared_wire::TransitionIdentity::owned(load),
                            store: crate::shared_wire::TransitionIdentity::owned(store),
                        }
                    })
                    .collect(),
            ),
            Storage::Shared(source) => TerminalWarnings::Retained(source),
        }
    }
}

impl RetainedWarningSource {
    test_support_public!(pub(crate),
    /// Iterate warnings while sharing this original retained source.
    #[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
    fn iter(&self) -> impl Iterator<Item = RecordedWarning> + '_ {
        (0..self.0.len()).map(|index| {
            RecordedWarning::RetainedLoadBuffering(RetainedLoadBufferingWarning {
                source: self.clone(),
                index,
            })
        })
    }
    );
}

impl RetainedLoadBufferingWarning {
    /// Borrow the exact original pair; the private index is checked at creation.
    #[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
    pub(crate) fn pair(&self) -> (&ModelTransition, &ModelTransition) {
        let RecordWarning::LoadBufferingShape { load, store } = self
            .source
            .0
            .get(self.index)
            .expect("retained warning index belongs to its immutable source");
        (load, store)
    }

    #[cfg(feature = "test-support")]
    /// Borrow the fixture's original load and store transitions.
    pub fn fixture_pair(&self) -> (&ModelTransition, &ModelTransition) {
        self.pair()
    }
}

/// Terminal storage either moves old owned warnings or shares an admitted list.
#[derive(Debug)]
pub(super) enum TerminalWarnings {
    Owned(Vec<RecordedWarning>),
    Retained(RetainedWarningSource),
}

impl From<Vec<RecordedWarning>> for TerminalWarnings {
    fn from(warnings: Vec<RecordedWarning>) -> Self {
        Self::Owned(warnings)
    }
}

impl TerminalWarnings {
    pub(super) fn len(&self) -> usize {
        match self {
            Self::Owned(warnings) => warnings.len(),
            Self::Retained(source) => source.0.len(),
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[implements("FSpec-FR-331-AC-87")]
    pub(super) fn retained_len(&self) -> usize {
        match self {
            Self::Owned(_) => 0,
            Self::Retained(source) => source.0.len(),
        }
    }

    #[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
    pub(super) fn copy_bytes(&self) -> u128 {
        match self {
            Self::Owned(warnings) => warnings.iter().fold(0_u128, |bytes, warning| {
                bytes.saturating_add(warning.measured_bytes())
            }),
            Self::Retained(source) => u128::try_from(source.0.len())
                .unwrap_or(u128::MAX)
                .saturating_mul(
                    u128::try_from(std::mem::size_of::<RecordedWarning>()).unwrap_or(u128::MAX),
                ),
        }
    }

    #[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
    pub(super) fn iter(&self) -> impl Iterator<Item = RecordedWarning> + '_ {
        let (owned, retained) = match self {
            Self::Owned(warnings) => (warnings.as_slice(), None),
            Self::Retained(source) => (&[][..], Some(source)),
        };
        owned
            .iter()
            .cloned()
            .chain(retained.into_iter().flat_map(RetainedWarningSource::iter))
    }
}

/// Compare the original canonical fields, never serialized projections or
/// Arc identities, polling before each variable-width comparison.
#[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
pub(super) fn transitions_equal(
    left: &ModelTransition,
    right: &ModelTransition,
    bounds: &Bounds,
) -> Result<bool, Stop> {
    if !text_equal(left.operation(), right.operation(), bounds)? {
        return Ok(false);
    }
    match (left.receiver(), right.receiver()) {
        (Some(left), Some(right)) if !text_equal(left, right, bounds)? => return Ok(false),
        (Some(_), None) | (None, Some(_)) => return Ok(false),
        _ => {}
    }
    if left.arguments().len() != right.arguments().len() {
        return Ok(false);
    }
    for (left, right) in left.arguments().iter().zip(right.arguments()) {
        if !text_equal(left, right, bounds)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn text_equal(left: &str, right: &str, bounds: &Bounds) -> Result<bool, Stop> {
    for (left, right) in left.bytes().zip(right.bytes()) {
        bounds.poll()?;
        if left != right {
            return Ok(false);
        }
    }
    bounds.poll()?;
    Ok(left.len() == right.len())
}
