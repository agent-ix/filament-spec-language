// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-040 D-1: producer code that two or more engine families call and no
//! checker calls. With the kernel paths of
//! `spec/architecture/engine-homes.toml` it becomes `fsl-engine-kernel`; it
//! names no engine family and no adapter.

pub mod admission_refusal;
pub mod claim_identity;
pub mod document_selection;
pub mod formula_monitor;
pub mod instance_tuples;
pub mod manifest_ids;
pub mod on_each_instancing;
pub mod reference_system;
pub mod subject;
