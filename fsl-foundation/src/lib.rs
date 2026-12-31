// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! `fsl-foundation`: the ADR-011 §6.1 layer **F** foundation crate
//! (ADR-011 §7.3 X-2).
//!
//! Module order, per ADR-011 §6.1's F row: [`backend`] < [`json_number`] < [`serde_object`] <
//! [`setting`] < [`budget`] < [`wire_format`] < [`source`] (with
//! [`source_map`]) < [`selection`] < [`bound`] < [`diagnostic`]. Modules depend on
//! `filament-exact` (K) and external crates; [`task_transition`] also uses
//! `filament-semantic-value` for shared transition data. No module imports the FSL root crate
//! or a SEAM module (ADR-011 §6.1's leaf-of-FSL-workspace rule for layer F).

#![forbid(unsafe_code)]
#![cfg_attr(not(feature = "std"), no_std)]

extern crate alloc;

#[cfg(test)]
extern crate std;
#[cfg(all(test, feature = "std"))]
extern crate self as fsl_foundation;
#[cfg(feature = "native-call")]
#[path = "native_pl3_qualification.rs"]
pub mod native_pl3;

/// Version of the FSL application declared in the workspace root manifest.
pub const APPLICATION_VERSION: &str = env!("FSL_VERSION");

/// Name FSL gives its own build: the one name the build inventory and the
/// export `generator` carry (FR-661, FR-1015).
pub const APPLICATION_NAME: &str = "filament-spec-language";

pub mod backend;
pub mod bound;
pub mod budget;
pub mod cache;
#[cfg(feature = "campaign-workers")]
pub mod campaign_workers;
pub mod canonical_json;
pub mod consequent;
pub mod diagnostic;
pub mod eval_storage;
pub mod evidence;
pub mod exec;
pub mod ident;
pub mod identifier_mangling;
pub mod identity_limits;
pub mod intake_limits;
pub mod json_number;
pub mod message_text;
pub mod native_allocation;
pub mod native_execution_limits;
pub mod node_identity;
pub mod node_wire;
pub mod nonempty;
mod obligation_form;
pub mod progress;
pub mod qualified_name;
pub mod reduction;
pub mod request_index;
pub mod runtime_subject;
pub mod runtime_value_path;
pub mod scalar_wire;
pub mod selection;
pub mod semantic_incomplete;
pub mod serde_object;
pub mod setting;
pub mod significant_content;
pub mod source;
pub mod source_map;
pub mod stop_record;
/// Gated on 64-bit atomics: the total is a `u64` that a shared reference adds
/// to, which targets without them (such as `thumbv7em-none-eabi`) cannot hold.
#[cfg(target_has_atomic = "64")]
pub mod tally;
pub mod task_transition;
#[cfg(test)]
pub(crate) mod test_context;
pub mod timeout;
pub mod walk;
pub mod wire_format;

/// Unique-key JSON reader for strict request and document intake.
#[cfg(feature = "std")]
pub mod unique_json;
pub mod witness;

pub use backend::{BackendId, EmptyBackendIdentity};
pub use diagnostic::{Code, Diagnostic, Phase, SyntaxLimit};
pub use ident::{PopulationName, PopulationRef};
pub use nonempty::{EmptyCollection, NonEmptyVec, PairedItem};
pub use qualified_name::{InvalidQualifiedName, QualifiedName, QualifiedNameError};
pub use significant_content::SignificantContent;
/// FR-286: catalog pairs produced by this crate's typed diagnostic causes.
pub const CATALOG_PAIRS: &[diagnostic::CatalogCode] = &[
    diagnostic::CatalogCode::new("invalid_model_transition", "noncanonical-text"),
    diagnostic::CatalogCode::new("invalid_model_transition", "null-receiver"),
    diagnostic::CatalogCode::new("invalid_model_transition", "noncanonical-identity"),
    diagnostic::CatalogCode::new("resource_exhausted", "allocation-failed"),
    diagnostic::CatalogCode::new("resource_exhausted", "reservation-size-overflow"),
    diagnostic::CatalogCode::new("runtime_invariant", "established-invariant-broken"),
    diagnostic::CatalogCode::new("stage_limit_exceeded", "input-bytes-exceeded"),
    diagnostic::CatalogCode::new("stage_limit_exceeded", "token-count-exceeded"),
    diagnostic::CatalogCode::new("stage_limit_exceeded", "node-count-exceeded"),
    diagnostic::CatalogCode::new("stage_limit_exceeded", "edge-count-exceeded"),
    diagnostic::CatalogCode::new("stage_limit_exceeded", "occurrence-count-exceeded"),
    diagnostic::CatalogCode::new("stage_limit_exceeded", "diagnostic-count-exceeded"),
    diagnostic::CatalogCode::new("stage_limit_exceeded", "work-budget-exceeded"),
    diagnostic::CatalogCode::new("stage_limit_exceeded", "logical-storage-exceeded"),
    diagnostic::CatalogCode::new("stage_limit_exceeded", "rational-bits-exceeded"),
    diagnostic::CatalogCode::new("wrong_snapshot", "wrong-anchor"),
];
pub use intake_limits::{IntakeLimits, DEFAULT_INTAKE_INPUT_BYTES, DEFAULT_SEQUENCE_MAXIMUM};
pub use obligation_form::ObligationForm;
pub use reduction::ReductionKind;
pub use request_index::RequestIndex;
pub use runtime_subject::{WorkflowInstanceKey, WorkflowKeyCode, WorkflowKeyReadError};
pub use setting::{
    default_value_limits, value_limit_field, value_limits, CountKind, Setting, SettingLimits,
    UsageCause, UsageRefusal, DEFAULT_I2_INPUT_BYTES, DEFAULT_I2_READ_STORAGE_BYTES,
    DEFAULT_TASK_PRODUCT_MAX_WORK, VALUE_SETTINGS,
};
pub use source::{
    LocatedSpan, Position, Source, SourceCoordinates, SourceIdentity, SourceLabel, SourcePoint,
    Span, Spanned,
};

/// Shared structural identity spellings.
pub mod identity_text;
/// Shared runtime-value path wire shape.
pub mod runtime_value_path_wire;
/// Shared typed value codec and declaration context.
pub mod value_wire;

/// Shared semantic expression location wire shape.
pub mod expression_location_wire;
