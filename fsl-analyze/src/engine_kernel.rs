// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-040 D-1: producer code that two or more engine families call and no
//! checker calls. With the kernel paths of
//! `spec/architecture/engine-homes.toml` it becomes `fsl-engine-kernel`; it
//! names no engine family and no adapter.

pub(crate) mod claim_identity;
pub(crate) mod document_selection;
pub(crate) mod formula_monitor;
pub(crate) mod instance_tuples;
pub(crate) mod manifest_ids;
pub(crate) mod on_each_instancing;
pub(crate) mod reference_system;
pub(crate) mod refusal_document;
pub(crate) mod subject;
