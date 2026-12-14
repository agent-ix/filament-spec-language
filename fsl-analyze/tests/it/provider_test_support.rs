// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared test doubles for provider admission and handoff tests.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

use filament_exact::Cancel;
use fsl_analyze::provider::{ExternalProvider, ProviderAnswer, ProviderRequest, ProviderVerdict};

pub(crate) fn answers(
    request: &ProviderRequest<'_>,
    verdicts: impl IntoIterator<Item = ProviderVerdict>,
) -> Vec<ProviderAnswer> {
    verdicts
        .into_iter()
        .enumerate()
        .map(|(position, verdict)| {
            ProviderAnswer::new(
                request.items()[position].index(),
                request.items()[position].kind(),
                verdict,
            )
                .expect("a test request index is an FR-331-safe count")
        })
        .collect()
}

/// Counts invocations of an external provider that answers `Unknown`.
#[derive(Debug, Clone, Default)]
pub(crate) struct CountingUnknownProvider {
    calls: Arc<AtomicUsize>,
}

impl CountingUnknownProvider {
    /// A provider and its shared invocation counter.
    pub(crate) fn new() -> Self {
        Self::default()
    }

    /// The number of requests the provider has received.
    pub(crate) fn calls(&self) -> usize {
        self.calls.load(Ordering::Relaxed)
    }
}

impl ExternalProvider for CountingUnknownProvider {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _cancel: &Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, fsl_foundation::budget::OutputAdmissionFailure> {
        Ok({
            self.calls.fetch_add(1, Ordering::Relaxed);
            answers(
                request,
                vec![ProviderVerdict::Unknown; request.items().len()],
            )
        })
    }
}
