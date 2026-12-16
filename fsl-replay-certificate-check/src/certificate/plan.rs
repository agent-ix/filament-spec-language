// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-650's independent plan-certificate checker and checked-package reader.

mod algorithm;
mod checker;
mod distribution;
mod event_window;
mod time_expression;
pub(super) mod timed_regions;
mod weighted_timed;
pub(crate) mod reader;
mod types;
pub(super) use event_window::undefined_outcome;
pub(crate) use types::RuleStop;

pub use checker::{
    check_plan_certificate, PlanCertificateCheckFailure, PlanCertificateCheckRequest,
    PlanCertificateCheckStop, PlanCertificateOutcome, PlanCertificateRule,
    PlanCertificateSelection, SourcePlanSelection,
};
