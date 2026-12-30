// SPDX-License-Identifier: AGPL-3.0-or-later

use fsl_bench::field_fixture::commit_possible;
use fsl_bench::world::Model;
use serde_json::{json, Value};

use super::counterpart::Counterpart;

#[derive(Clone, Copy)]
pub(super) enum Workload {
    Commit(usize),
    Counterpart(Counterpart),
}

impl Workload {
    pub(super) fn claim(self) -> &'static str {
        match self {
            Self::Commit(_) => "CommitReachable",
            Self::Counterpart(model) => model.claim(),
        }
    }

    pub(super) fn model(self) -> Model {
        match self {
            Self::Commit(size) => commit_possible(size),
            Self::Counterpart(model) => model.model(),
        }
    }

    pub(super) fn input_identity(self) -> String {
        match self {
            Self::Commit(size) => format!("qsl-5084-commit-{size}"),
            Self::Counterpart(model) => format!("qsl-5123-{}", model.label()),
        }
    }

    pub(super) fn parameters(self) -> Value {
        match self {
            Self::Commit(size) => json!({"participants": size}),
            Self::Counterpart(model) => model.parameters(),
        }
    }

    pub(super) fn label(self) -> &'static str {
        match self {
            Self::Commit(_) => "commit",
            Self::Counterpart(model) => model.label(),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Case<'a> {
    pub(super) workload: Workload,
    pub(super) horizon: usize,
    pub(super) first_hit: usize,
    pub(super) canonical_actions: Option<&'a [String]>,
}

impl Case<'_> {
    pub(super) fn commit(size: usize, horizon: usize) -> Self {
        Self {
            workload: Workload::Commit(size),
            horizon,
            first_hit: size + 2,
            canonical_actions: None,
        }
    }

    pub(super) fn is_pre_hit(self) -> bool {
        self.horizon < self.first_hit
    }
}
