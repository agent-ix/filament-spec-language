// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-150-153: the `filament.model.complete/v1` model graph — original/effective
//! declaration provenance, inheritance and conformance, systems-model binding
//! and closed model environments.
//!
//! [`domain_package::DomainPackage`] is the
//! `model-effective-declaration.schema.json`/`model-complete.md` domain
//! package shape FR-154 defines; every other rung in this module is a pure
//! function of that value. [`intake`] admits Semantic IR 2.0.0 document
//! bytes against a caller's selection (FR-154's four-check table), lifts
//! them from a spec bundle in the first place, and reads an admitted
//! document's IR nodes into [`domain_package::DomainPackageRecord`]s.

pub mod accounting;
pub mod admitted;
pub mod carried;
pub mod clock_reference;
pub mod conformance;
pub mod dispatch;
pub mod domain_package;
#[cfg(any(test, feature = "test-support"))]
pub mod domain_package_fixture;
pub mod effective_state_machine;
mod event;
mod fault;
pub mod footprint;
pub mod index;
pub mod intake;
pub mod key;
pub mod links;
mod meaning_dispatch;
pub mod model_query;
mod namespace;
pub mod normalize;
pub mod object_environment;
pub mod observation;
pub mod operation;
pub mod origin;
mod persistence_interface;
pub mod population;
mod process;
pub mod qualified;
mod record_value;
pub mod refusal;
pub mod reward;
pub mod spelling;
pub mod state;
mod state_machine;
pub mod systems;
mod tuple_value_type;
pub mod type_invariant;
pub mod variant_declaration;
mod variant_type;
pub mod view_declarations;
mod view_rows;
pub use fsl_foundation::stop_record::StopRecord;
