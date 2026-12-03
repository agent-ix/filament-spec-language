// SPDX-License-Identifier: AGPL-3.0-or-later
//! The scoped, one-shot admitted analyze execution boundary (FR-620).

use ix_trace_rs::implements;
use std::collections::BTreeMap;

use fsl_foundation::{BackendId, RequestIndex};
use fsl_route::{BackendDescriptor, Registry};
use serde_json::Value;

use super::SettledRun;

/// The original admitted registry and the request items selected for execution.
pub struct AnalyzeSelection<'a> {
    registry: &'a Registry,
    emission: Option<&'a fsl_package::Emission>,
    selected: Vec<(RequestIndex, BackendId)>,
    requests: Vec<Value>,
    claim_names: Vec<String>,
    routes: BTreeMap<RequestIndex, super::super::ItemRoute>,
}

impl<'a> AnalyzeSelection<'a> {
    /// The same registry that resolved the operation's items.
    #[implements("FR-620-AC-19")]
    pub fn registry(&self) -> &'a Registry {
        self.registry
    }

    /// The original source emission admitted by native preparation, when available.
    #[implements("FR-620-AC-19")]
    pub fn source_emission(&self) -> Option<&fsl_package::Emission> {
        self.emission
    }

    /// The selected descriptors, in negotiated item order, preserving origins.
    #[implements("FR-620-AC-19")]
    pub fn providers(&self) -> impl Iterator<Item = &BackendDescriptor> {
        self.selected.iter().filter_map(|(_, id)| {
            self.registry
                .descriptors()
                .find(|descriptor| descriptor.id() == id)
        })
    }

    /// Selected providers paired with their original request indices, in item order.
    #[implements("FR-620-AC-19")]
    pub fn indexed_providers(&self) -> impl Iterator<Item = (RequestIndex, &BackendDescriptor)> {
        self.selected.iter().filter_map(|(index, id)| {
            self.registry
                .descriptors()
                .find(|descriptor| descriptor.id() == id)
                .map(|descriptor| (*index, descriptor))
        })
    }

    /// The owner's effective FR-331 request items in request-index order.
    #[implements("FR-620-AC-19")]
    pub fn requests(&self) -> &[Value] {
        &self.requests
    }

    /// The actual negotiated route of one requested item.
    #[implements("FR-620-AC-19")]
    pub fn route(&self, index: RequestIndex) -> Option<super::super::ItemRoute> {
        self.routes.get(&index).copied()
    }

    /// The resolved names paired with the effective request items.
    #[implements("FR-620-AC-19")]
    pub fn claim_names(&self) -> &[String] {
        &self.claim_names
    }
}

/// An admitted operation with its original one-shot execution continuation.
///
/// The continuation retains the original native owners and spent allowances.
/// A caller's callback can return any type, including its own operational error.
pub struct AdmittedAnalyze<'a, E> {
    selection: AnalyzeSelection<'a>,
    execute: Box<dyn FnOnce() -> Result<SettledRun, E> + 'a>,
}

impl<'a, E> AdmittedAnalyze<'a, E> {
    #[implements("FR-620-AC-18")]
    pub(super) fn new(
        registry: &'a Registry,
        emission: Option<&'a fsl_package::Emission>,
        selected: Vec<(RequestIndex, BackendId)>,
        requests: Vec<Value>,
        claim_names: Vec<String>,
        routes: BTreeMap<RequestIndex, super::super::ItemRoute>,
        execute: Box<dyn FnOnce() -> Result<SettledRun, E> + 'a>,
    ) -> Self {
        Self {
            selection: AnalyzeSelection {
                registry,
                emission,
                selected,
                requests,
                claim_names,
                routes,
            },
            execute,
        }
    }

    /// Borrow admission facts before deciding whether to execute.
    #[implements("FR-620-AC-19")]
    pub fn selection(&self) -> &AnalyzeSelection<'a> {
        &self.selection
    }

    /// Execute exactly once and retain admission facts for subsequent recording.
    ///
    /// # Errors
    /// Returns the existing settlement error unchanged.
    #[implements("FR-620-AC-18")]
    pub fn execute(self) -> Result<(AnalyzeSelection<'a>, SettledRun), E> {
        let result = (self.execute)()?;
        Ok((self.selection, result))
    }

    /// Retain a settlement that an existing non-analyze command already completed.
    /// No engine is invoked by the returned continuation.
    #[implements("FSpec-FR-833-AC-2")]
    pub fn completed(registry: &'a Registry, result: SettledRun) -> Self {
        Self::new(
            registry,
            None,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            BTreeMap::new(),
            Box::new(move || Ok(result)),
        )
    }

    /// Separate the retained admission facts from the original one-shot work.
    #[implements("FR-620-AC-18")]
    pub fn into_parts(
        self,
    ) -> (
        AnalyzeSelection<'a>,
        Box<dyn FnOnce() -> Result<SettledRun, E> + 'a>,
    ) {
        (self.selection, self.execute)
    }

    /// Adapt the settlement at a downstream ownership boundary.
    ///
    /// This leaves admission and one-shot execution unchanged; the adapter may
    /// preserve its native error and finish the original owner's result.
    #[implements("FR-620-AC-18")]
    pub fn map_settlement<F>(
        self,
        finish: impl FnOnce(Result<SettledRun, E>) -> Result<SettledRun, F> + 'a,
    ) -> AdmittedAnalyze<'a, F>
    where
        E: 'a,
        F: 'a,
    {
        AdmittedAnalyze {
            selection: self.selection,
            execute: Box::new(move || finish((self.execute)())),
        }
    }
}
