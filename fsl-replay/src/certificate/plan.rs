// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-650's independent plan-certificate checker and checked-package reader.

mod types;
pub(crate) mod reader;

pub(crate) use reader::{CheckedPlanReader, PlanReaderError};
