// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-650's independent plan-certificate checker and checked-package reader.

mod algorithm;
mod checker;
mod distribution;
pub(crate) mod reader;
mod types;

pub use checker::{
    check_plan_certificate, PlanCertificateBinding, PlanCertificateCheckFailure,
    PlanCertificateCheckStop, PlanCertificateOutcome, PlanCertificateRule,
};
pub(crate) use reader::{CheckedPlanReader, PlanReaderError};
