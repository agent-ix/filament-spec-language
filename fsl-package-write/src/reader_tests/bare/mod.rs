// SPDX-License-Identifier: AGPL-3.0-or-later

pub(super) use fsl_package_read::bare_world::BareWorld;
pub(super) use fsl_package_read::{BarePackage, BareSupply};

#[path = "world_agreement_tests.rs"]
mod world_agreement_tests;

mod observation;
