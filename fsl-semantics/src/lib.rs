// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! ADR-011 §6.1 layer 3: FSL's semantic core (ADR-011 §7.3 X-6), the facade
//! over its four member crates (ADR-041).
//!
//! In §6.1's order, `semantic_value < model < library < check core`:
//!
//! - [`value`] (`fsl-semantics-value`): the §6.2 `semantic_value` modules
//!   (definitions, enumerations, units, quantities, declarations, containment,
//!   semantic nodes);
//! - [`model`] (`fsl-semantics-model`): domain packages, keys, normalization,
//!   dispatch, population and conformance, with `model::intake`, the only
//!   module that names the FCD crates;
//! - [`library`] (`fsl-semantics-library`): library resolution, package
//!   identity and the complete-V1 definition bundle (`library::bundle`);
//! - [`check`], [`family`] and [`source`] (`fsl-semantics-check`): the S3
//!   check core, its family checkers, the check-core family contract and the
//!   checked source metadata.
//!
//! This crate holds named re-exports only. It never parses: callers pass the
//! values they pulled out of their own parse. Later layers (the checked
//! package, the S6a evaluator, SEAM and native tooling) live in
//! `filament-spec-language` and depend on this crate, never the other way.

pub mod check;
pub use check::PackageDeclarations;
pub use model::clock_reference::clock_reference_target;
pub mod family;
pub mod library;
pub mod model;
pub mod source;
pub mod value;

pub use fsl_semantics_check::CATALOG_PAIRS;
