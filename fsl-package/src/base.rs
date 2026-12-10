// SPDX-License-Identifier: AGPL-3.0-or-later
//! Records both the readers and the writer exchange (ADR-043
//! `fsl-package-base`). Nothing here names a reader or writer module.

pub(crate) mod emission_identity;
pub(crate) mod read_limits;
pub(crate) mod source_object;

pub(crate) use emission_identity::{EmissionIdentity, EmissionIdentityKind};
pub(crate) use read_limits::{NativeJoinLimits, V2ReadLimits};
pub(crate) use source_object::{SourceObjectMemberFacts, SourceObjectOperationFacts};
