// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]

//! The replay facade: the one FSL crate Contract codegen (CG) names.
//!
//! It re-exports the compile entry [`compile_package`], the replay executor
//! [`replay`](fn@replay), and the proof-result, witness, replay-request and
//! replay-result envelopes. The implementation is in the replay member crates:
//! `fsl-replay-base`, `fsl-replay-spine`, `fsl-replay-certificate-check`,
//! `fsl-replay-engine`, `fsl-replay-clause`, `fsl-replay-settle`,
//! `fsl-replay-outcome` and `fsl-replay-planner`. This crate holds re-exports
//! at their established paths and the facade's contract tests.
//!
//! This is the ADR-011 §6.1 layer **6** facade (ADR-013 O-24 to O-27, C-13).
//! It depends on layers 1 to 5, F and K, as §6.1 allows.
//!
//! The replay executor entry (ADR-013 TK-01,
//! C-13; FR-098) recompiles a request's source-selected inputs
//! through the spine ([`spine::parse`], [`spine::select`], [`spine::check`]
//! and [`spine::package`], S1 to E4) and calls the selected
//! function through S6a (`CheckedPackageEvaluation::call`). The four
//! typed envelopes it reads and settles -- the proof-result envelope
//! (`proof_result`), the counterexample/witness envelope (`witness`), the
//! replay request (`request`) and the replay result (`result`) -- come
//! with their round trips and their redacted rendering (FR-069 through FR-073).
//! It builds no backend invocation and no Kani harness. CG reaches this
//! crate's public API and nothing else in FSL (ADR-011 FB-05); `fsl-command`
//! composes these operations for the CLI's `compile`.
//!
//! # Identity and provenance types
//!
//! O-07's occurrence key and O-12's source region are
//! `fsl_foundation::source::provenance`'s (#213 S-4), and this
//! crate re-exports them for CG. O-09's obligation identity, the canonical
//! type ADR-013 OQ-H assigns, is defined in `fsl-package-base` and reached
//! through the `fsl-package` facade; IR names no FSL type. O-11's
//! `QualifiedName` is shared from `fsl_foundation` by evaluation and replay.
//!
//! # Former paths (FR-401-AC-3)
//!
//! The ADR-013 O-16 `Category` a `ReplayResultVerdict` carries is
//! `filament_semantic_value::catalog::Category`. This crate no longer re-exports
//! it:
//!
//! ```
//! use filament_semantic_value::catalog::Category;
//! # let _ = Category::Success;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_replay::Category;
//! ```
//!
//! # Facade contracts
//!
//! ## Terminal record verdicts
//!
//! A consumed record cannot be reassembled with a different verdict.
//!
//! ```compile_fail
//! # use ix_trace_rs::trace;
//! use fsl_foundation::{BackendId, RequestIndex};
//! use fsl_replay::{TerminalRecord, TerminalValue};
//! #[trace("FR-289-AC-3")]
//! fn replace_verdict() {
//!     let _: TerminalRecord = TerminalRecord::failed(RequestIndex::new(0), BackendId::new("engine"))
//!         .into_parts().0.with_value(TerminalValue::Refuted);
//! }
//! ```
//!
//! ## Declared domains
//!
//! Clients can build a declared domain using only the types exported by `fsl_replay`.
//!
//! ```
//! use fsl_replay::{
//!     DeclaredDomain, DomainKey, DomainKind, FiniteBound, Integer, ProofBound, NodeKey,
//! };
//! # let bounds = fsl_replay_spine::route::route_bounds(
//! #     filament_exact::ValueLimits {
//! #         integer_bits: 64,
//! #         decimal_digits: 64,
//! #         scale_expansion: 64,
//! #         text_input_bytes: 1 << 10,
//! #         text_scalars: 1 << 10,
//! #         normalized_scalars: 1 << 10,
//! #         unit_edges: 16,
//! #         value_occurrences: 1 << 10,
//! #     },
//! #     &filament_exact::Cancel::new(),
//! # );
//! # let storage = filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 20);
//!
//! let parameter = NodeKey::construct(
//!     "package".to_owned(),
//!     vec![filament_exact::PathSegment::Text("x".to_owned())],
//!     0,
//!     &bounds,
//!     &storage,
//! )
//! .expect("the key is within the bounds");
//! let bound = FiniteBound::integer_range(
//!     Integer::from(0_i64),
//!     Integer::from(9_i64),
//!     &bounds,
//! )
//! .expect("the range is within the bounds");
//! let domain = DomainKey::Node { node: parameter.clone(), path: Vec::new() };
//! let declared = DeclaredDomain::new(ProofBound::new(domain, Some(DomainKind::Integer), bound)?);
//! assert_eq!(declared.domain(), &DomainKey::Node { node: parameter, path: Vec::new() });
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! ## Hyper product identity
//!
//! ```compile_fail,E0451
//! use fsl_replay::HyperProductIdentity;
//!
//! fn minted() -> HyperProductIdentity {
//!     HyperProductIdentity {
//!         clause: todo!(),
//!         subjects: Vec::new(),
//!         instance: Vec::new(),
//!     }
//! }
//! ```
//!
//! ```compile_fail,E0277
//! use fsl_replay::HyperProductIdentity;
//!
//! fn serializes<T: serde::Serialize>() {}
//! serializes::<HyperProductIdentity>();
//! ```
//!
//! ```compile_fail,E0277
//! use fsl_replay::HyperProductIdentity;
//!
//! fn deserializes<T: serde::de::DeserializeOwned>() {}
//! deserializes::<HyperProductIdentity>();
//! ```
//!
//! ## Terminal record evidence
//!
//! ```compile_fail
//! use fsl_replay::{RequestIndex, TerminalRecord, TerminalValue};
//!
//! // A terminal value alone is not enough evidence to construct a record.
//! let _ = TerminalRecord::new(RequestIndex::new(0), TerminalValue::Refuted);
//! ```
//!
//! A caller-produced replay result cannot construct a native terminal record.
//!
//! ```compile_fail,E0599
//! use fsl_foundation::BackendId;
//! use fsl_replay::{ReplayResult, RequestIndex, TerminalRecord};
//! use ix_trace_rs::trace;
//!
//! #[trace("FR-289-AC-3")]
//! fn supplied(replay: ReplayResult) {
//!     let _ = TerminalRecord::new(
//!         RequestIndex::new(0), BackendId::new("backend"), replay,
//!     );
//! }
//! ```
//!
//! The request-data entry performs the original replay before settlement.
//!
//! ```
//! use fsl_foundation::BackendId;
//! use fsl_replay::{ReplayJob, ReplayRefusal, RequestIndex, TerminalRecord};
//! use fsl_replay::settle::plugin_counterexample_record;
//! use ix_trace_rs::trace;
//! #[trace("FR-289-AC-3", "FR-289-AC-4")]
//! fn replay_original(job: ReplayJob<'_, '_>) -> Result<TerminalRecord, ReplayRefusal> {
//!     plugin_counterexample_record(RequestIndex::new(0), BackendId::new("backend"), job)
//! }
//! ```
//!
//! A successful proof likewise requires a producing backend.  There is no
//! constructor that accepts a bare `Proved` value.
//!
//! ```compile_fail
//! use fsl_replay::{RequestIndex, TerminalRecord};
//!
//! let _ = TerminalRecord::proved(RequestIndex::new(0), 1);
//! ```
//!
//! The following call supplies the required backend.
//!
//! ```
//! use fsl_foundation::BackendId;
//! use fsl_replay::{RequestIndex, TerminalRecord};
//!
//! let _ = TerminalRecord::proved(RequestIndex::new(0), BackendId::new("backend"), 1);
//! ```
//!
//! ## Settlement visibility
//!
//! Clients can record a failed result with its backend. Only the settlement
//! implementation may attach evidence to a record.
//!
//! ```
//! # use ix_trace_rs::trace;
//! # #[trace("FR-289-AC-3")]
//! # fn control() {
//! use fsl_foundation::BackendId;
//! use fsl_replay::{RequestIndex, TerminalRecord};
//!
//! let _ = TerminalRecord::failed(RequestIndex::new(0), BackendId::new("backend"));
//! # }
//! # control();
//! ```
//!
//! The general record constructor is crate-private.
//!
//! ```compile_fail,E0624
//! # use ix_trace_rs::trace;
//! # #[trace("FR-289-AC-3")]
//! # fn constructor_is_private() {
//! use fsl_foundation::BackendId;
//! use fsl_replay::{RequestIndex, TerminalRecord, TerminalValue};
//!
//! let _ = TerminalRecord::with_backend(
//!     RequestIndex::new(0),
//!     BackendId::new("backend"),
//!     TerminalValue::Refuted,
//! );
//! # }
//! # constructor_is_private();
//! ```
//!
//! The facade's `settle` module omits the internal record builders.
//!
//! ```compile_fail,E0425
//! # use ix_trace_rs::trace;
//! # #[trace("FR-289-AC-3")]
//! # fn kit_is_not_at_settle() {
//! use fsl_foundation::BackendId;
//! use fsl_replay::RequestIndex;
//!
//! let _ = fsl_replay::settle::refuted_record(RequestIndex::new(0), BackendId::new("backend"), None);
//! # }
//! # kit_is_not_at_settle();
//! ```
//!
//! The module that defines those builders is private.
//!
//! ```compile_fail,E0603
//! # use ix_trace_rs::trace;
//! # #[trace("FR-289-AC-3")]
//! # fn kit_module_is_private() {
//! use fsl_foundation::BackendId;
//! use fsl_replay::RequestIndex;
//!
//! let _ = fsl_replay::proof_result::settling::refuted_record(
//!     RequestIndex::new(0),
//!     BackendId::new("backend"),
//!     None,
//! );
//! # }
//! # kit_module_is_private();
//! ```
//!
//! ## Nominal declarations
//!
//! Only the owner can construct a nominal declaration.
//!
//! ```compile_fail
//! fn forge(package: fsl_semantics::library::LibraryName, node: filament_exact::NodeKey) {
//!     let _ = fsl_replay::NominalDeclaration {
//!         package,
//!         node: node.clone(),
//!         key: node,
//!         qualified_name: vec![],
//!         form: fsl_replay::NominalDeclarationForm::Record,
//!         members: vec![],
//!     };
//! }
//! ```
//!
//! ## Checked closures
//!
//! The facade keeps the checked package private.
//!
//! ```compile_fail
//! fn inspect(handle: &fsl_replay::CheckedClosureHandle) {
//!     let _ = &handle.package;
//! }
//! ```
//!
//! ## Callable selections
//!
//! ```compile_fail
//! fn forge(selection: &fsl_replay::CallableSelection) {
//!     let _ = selection.acquisition;
//! }
//! ```
//!
//! ## Nested call sites
//!
//! ```compile_fail
//! fn forge(site: fsl_replay::NestedCallSite) {
//!     let _ = site.location;
//! }
//! ```
//!
//! The exported struct has private fields, so clients cannot construct a literal.
//!
//! ```compile_fail
//! fn forge(owner: fsl_semantics::library::LibraryName, location: filament_semantic_value::location::ExpressionLocation) {
//!     let _ = fsl_replay::NestedCallSite { owner, location };
//! }
//! ```
//!
//! ## Object environment serialization
//!
//! ```
//! use fsl_replay::{
//!     write_object_environment, DeclarationKey, EnvironmentLabels, EnvironmentModel, EnvironmentObject,
//!     EnvironmentPopulation, SnapshotValue,
//! };
//!
//! let node = EnvironmentObject {
//!     key: "a".to_owned(),
//!     type_identity: DeclarationKey {
//!         package: "test/graph".to_owned(),
//!         node: "ix://test/graph/Node".to_owned(),
//!     },
//!     fields: vec![
//!         (
//!             "items".to_owned(),
//!             SnapshotValue::sequence(vec![SnapshotValue::integer("3")]),
//!         ),
//!         ("next".to_owned(), SnapshotValue::absent()),
//!     ],
//! };
//! let document = write_object_environment(
//!     EnvironmentLabels {
//!         authority: "agent-ix".to_owned(),
//!         identity: "ix://test/graph/environment".to_owned(),
//!     },
//!     &EnvironmentModel {
//!         identity: "test/graph".to_owned(),
//!     },
//!     &[EnvironmentPopulation {
//!         population: fsl_semantics::model::key::PopulationKey::decode(
//!             "ix://test/graph/G".to_owned(),
//!         ),
//!         complete: true,
//!         objects: vec![node],
//!     }],
//! )
//! .unwrap();
//! assert_eq!(document.member().identity().identity, "ix://test/graph/environment");
//! ```
//!
//! ## Object references
//!
//! ```
//! use fsl_replay::{object_reference_witness, DeclarationKey, ObjectReferenceError, ModelNormalizationLimits};
//!
//! # use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};
//! # let bounds = Bounds::new(
//! #     ValueLimits {
//! #         integer_bits: 1 << 16,
//! #         decimal_digits: 1 << 16,
//! #         scale_expansion: 1 << 16,
//! #         text_input_bytes: 1 << 20,
//! #         text_scalars: 1 << 20,
//! #         normalized_scalars: 1 << 20,
//! #         unit_edges: 1 << 10,
//! #         value_occurrences: 1 << 20,
//! #     },
//! #     Cancel::new(),
//! # );
//! # let storage = StorageBudget::new(StorageClass::Builder, 1 << 24);
//! let limits = ModelNormalizationLimits::default();
//! let node = DeclarationKey { package: "test/graph".to_owned(), node: "ix://test/graph/Node".to_owned() };
//! // No model is selected, so no model declares `Node`.
//! let refusal = object_reference_witness(
//!     &[],
//!     &fsl_semantics::model::intake::ModelPackageInput::new(),
//!     limits,
//!     &node,
//!     "a",
//!     &bounds,
//!     &storage,
//! );
//! assert!(matches!(refusal, Err(ObjectReferenceError::UndeclaredType(_))));
//! ```
//!
//! ## Function selection (TC-166)
//!
//! Selection requires a typed [`QualifiedName`]. An unknown function produces
//! [`CallSiteRefusal::UnknownFunction`]. Passing a bare `&str` fails at compile time.
//!
//! ```compile_fail,E0277
//! # use fsl_replay::{call_site, CallSiteInputs, CallSiteUnit, DependencyInput, Identifier, QualifiedName, SourceIdentity};
//! # let unit = "language \"ix:native\" edition \"1-draft\";\n\
//! #     profile v = \"filament.value.complete/v1\";\n\
//! #     function f using v(x: Int[0, 9]): Integer pure { x + 5 }\n";
//! # let bounds = fsl_replay_spine::route::route_bounds(
//! #     filament_exact::ValueLimits {
//! #         integer_bits: 1 << 16,
//! #         decimal_digits: 1 << 16,
//! #         scale_expansion: 1 << 16,
//! #         text_input_bytes: 1 << 20,
//! #         text_scalars: 1 << 20,
//! #         normalized_scalars: 1 << 20,
//! #         unit_edges: 1 << 10,
//! #         value_occurrences: 1 << 20,
//! #     },
//! #     &filament_exact::Cancel::new(),
//! # );
//! # let exec = fsl_replay_spine::route::route_exec(&bounds);
//! # let storage = filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 20);
//! let name = Identifier::construct("f".to_owned(), &bounds, &storage).unwrap();
//! let f = QualifiedName::new(vec![name]).unwrap();
//! let parser = fsl_cst::ParserContext::new();
//! let site = call_site(
//!     &parser,
//!     SourceIdentity::new("a", "u"),
//!     CallSiteUnit::new("fixture", "u", unit.as_bytes()),
//!     CallSiteInputs {
//!         packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
//!         dependencies: &DependencyInput::default(),
//!         clocks: &fsl_replay::RequestClocks::default(),
//!     },
//!     "f",
//!     &exec,
//! )
//! .unwrap();
//! assert_eq!(site.site.parameters[0].0.as_str(), "x");
//! ```
//!
//! Selecting `f` by its `QualifiedName` locates its parameter.
//!
//! ```
//! # use fsl_replay::{call_site, CallSiteInputs, CallSiteUnit, DependencyInput, Identifier, QualifiedName, SourceIdentity};
//! # let unit = "language \"ix:native\" edition \"1-draft\";\n\
//! #     profile v = \"filament.value.complete/v1\";\n\
//! #     function f using v(x: Int[0, 9]): Integer pure { x + 5 }\n";
//! # let bounds = fsl_replay_spine::route::route_bounds(
//! #     filament_exact::ValueLimits {
//! #         integer_bits: 1 << 16,
//! #         decimal_digits: 1 << 16,
//! #         scale_expansion: 1 << 16,
//! #         text_input_bytes: 1 << 20,
//! #         text_scalars: 1 << 20,
//! #         normalized_scalars: 1 << 20,
//! #         unit_edges: 1 << 10,
//! #         value_occurrences: 1 << 20,
//! #     },
//! #     &filament_exact::Cancel::new(),
//! # );
//! # let exec = fsl_replay_spine::route::route_exec(&bounds);
//! # let storage = filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 20);
//! let name = Identifier::construct("f".to_owned(), &bounds, &storage).unwrap();
//! let f = QualifiedName::new(vec![name]).unwrap();
//! let parser = fsl_cst::ParserContext::new();
//! let site = call_site(
//!     &parser,
//!     SourceIdentity::new("a", "u"),
//!     CallSiteUnit::new("fixture", "u", unit.as_bytes()),
//!     CallSiteInputs {
//!         packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
//!         dependencies: &DependencyInput::default(),
//!         clocks: &fsl_replay::RequestClocks::default(),
//!     },
//!     &f,
//!     &exec,
//! )
//! .unwrap();
//! assert_eq!(site.site.parameters[0].0.as_str(), "x");
//! ```
//!
//! ## Wrong-stage input does not compile
//!
//! Checking requires a [`spine::ParsedUnitSource`]. The first example fails
//! because it supplies raw bytes. The second uses the parsed unit.
//!
//! ```compile_fail,E0308
//! # use fsl_replay::spine::{
//! #     check, AdmittedModels, DependencyInput, SpineLimits, UnitCheckOptions,
//! # };
//! # use filament_exact::{Bounds, StorageBudget};
//! fn wrong_stage(bounds: &Bounds, storage: &StorageBudget) {
//!     let _ = check(
//!         b"language \"ix:native\" edition \"1-draft\";",
//!         UnitCheckOptions::new(
//!             "fixture".to_owned(),
//!             &AdmittedModels::default(),
//!             &DependencyInput::default(),
//!             SpineLimits::default(),
//!             bounds,
//!             storage,
//!         ),
//!     );
//! }
//! ```
//!
//! ```
//! # use fsl_replay::spine::{
//! #     check, AdmittedModels, DependencyInput, ParsedUnitSource, SpineLimits, UnitCheckOptions,
//! # };
//! # use filament_exact::{Bounds, StorageBudget};
//! fn control(parsed: &ParsedUnitSource, bounds: &Bounds, storage: &StorageBudget) {
//!     let _ = check(
//!         parsed,
//!         UnitCheckOptions::new(
//!             "fixture".to_owned(),
//!             &AdmittedModels::default(),
//!             &DependencyInput::default(),
//!             SpineLimits::default(),
//!             bounds,
//!             storage,
//!         ),
//!     );
//! }
//! ```
//!
//! Emission requires a [`spine::CheckedUnit`]. Parsing alone is insufficient.
//!
//! ```compile_fail
//! # use fsl_replay::spine::{package, PackageEmissionLimits, ParsedUnitSource};
//! # use filament_exact::Cancel;
//! fn emit(parsed: &ParsedUnitSource) {
//!     let _ = package(parsed, PackageEmissionLimits::default(), &Cancel::new());
//! }
//! ```
//!
//! ```
//! # use fsl_replay::spine::{package, CheckedUnit, PackageEmissionLimits};
//! # use filament_exact::Cancel;
//! fn control(checked: &CheckedUnit) {
//!     let _ = package(checked, PackageEmissionLimits::default(), &Cancel::new());
//! }
//! ```
//!
//! ## Static subject identity
//!
//! A static subject exposes neither package identity nor emitted bytes.
//!
//! ```compile_fail
//! fn checked_identity(subject: &fsl_replay::spine::StaticSubject) -> &str {
//!     subject.checked_package_identity()
//! }
//! ```
//!
//! ```compile_fail
//! fn emitted_bytes(subject: &fsl_replay::spine::StaticSubject) -> &[u8] {
//!     subject.emitted_bytes()
//! }
//! ```
//!
//! ```compile_fail
//! fn convert_to_bytes(subject: fsl_replay::spine::StaticSubject) -> Vec<u8> {
//!     subject.into()
//! }
//! ```
//!
//! ## Reference output retention
//!
//! The public operation charges the complete carrier to the caller.
//!
//! ```
//! # use ix_trace_rs::trace;
//! #[trace("FR-277-AC-14")]
//! fn retain(scope: &mut fsl_replay::ReferenceScope<'_, '_, '_, '_>, value: serde_json::Value) {
//!     let _ = scope.retain_completed_output(&value);
//! }
//! ```
//!
//! A facade caller cannot bypass that charge by supplying an owned value.
//!
//! ```compile_fail,E0624
//! # use ix_trace_rs::trace;
//! #[trace("FR-059-AC-25")]
//! fn bypass(scope: &mut fsl_replay::ReferenceScope<'_, '_, '_, '_>, value: serde_json::Value) {
//!     let _ = scope.retain_value(value);
//! }
//! ```
//!
//! ## Checker evidence and settlement access
//!
//! Both refinement witness paths name the same types. A facade reader can
//! inspect accepted probabilities, reproduced evidence and refusal codes.
//!
//! ```
//! # use ix_trace_rs::trace;
//! use fsl_replay::{ExactProbabilityAcceptance, ReproducedProbabilityWitness, ReplayRefusal};
//! use fsl_replay::refinement::{RefinementWitness, RefinementWitnessError};
//! #[trace("FR-059-AC-25")]
//! fn inspect(a: &ExactProbabilityAcceptance, w: &ReproducedProbabilityWitness,
//!            r: &ReplayRefusal, witness: RefinementWitness, error: RefinementWitnessError) {
//!     let _: fsl_replay::RefinementWitness = witness;
//!     let _: fsl_replay::RefinementWitnessError = error;
//!     let _ = (a.value(), w.evidence(), w.mass(), r.code());
//! }
//! ```
//!
//! The checker alone owns the fields and the acceptance cannot be edited.
//!
//! ```compile_fail,E0616
//! # use ix_trace_rs::trace;
//! #[trace("FR-059-AC-25")]
//! fn private_value(a: &fsl_replay::ExactProbabilityAcceptance) {
//!     let _ = &a.value;
//! }
//! ```
//!
//! ```compile_fail,E0594
//! # use ix_trace_rs::trace;
//! #[trace("FR-059-AC-25")]
//! fn alter(a: &mut fsl_replay::ExactProbabilityAcceptance) {
//!     *a.value() = a.value().clone();
//! }
//! ```
//!
//! ```compile_fail,E0616
//! # use ix_trace_rs::trace;
//! #[trace("FR-059-AC-25")]
//! fn private_evidence(w: &fsl_replay::ReproducedProbabilityWitness) {
//!     let _ = &w.evidence;
//! }
//! ```
//!
//! Settlement retains the physical request without adding a facade method.
//!
//! ```compile_fail,E0599
//! # use ix_trace_rs::trace;
//! #[trace("FR-059-AC-25")]
//! fn settlement_only(r: &fsl_replay::ReplayRefusal) {
//!     let _ = r.native_allocation_requested();
//! }
//! ```

#![forbid(unsafe_code)]

mod checker_exports;
pub use checker_exports::*;

#[cfg(test)]
pub(crate) use fsl_replay_base::test_support;

#[cfg(all(not(test), feature = "test-support"))]
#[doc(hidden)]
pub use fsl_replay_base::test_support;

#[cfg(test)]
extern crate self as fsl_replay;

// ADR-020 §8 CasRefinesCounter fixture, compiled once for every unit test
// module that reads it.
#[cfg(test)]
#[path = "../../tests/support/refinement_cas.rs"]
mod refinement_cas;

use fsl_replay_base::reference_budget;
use fsl_replay_base::reference_codec;
use fsl_replay_spine::admitted;
#[cfg(test)]
#[path = "../../examples/config-version/spine_unit_data.rs"]
mod reference_fixture;
pub use outcome::statistical_verdict_wire;
pub use outcome::ConformanceAttemptOutcomeOutput;
pub use outcome::{
    read_protocol_step, read_protocol_step_owned, read_protocol_step_owned_with_budget,
    ProtocolStepReadContext, ProtocolWireStep,
};
pub use reference_codec::admit_native_value_bytes;
pub use reference_codec::clone_recording_json_with_budget;
pub use reference_codec::written_native_json_with_budget;
pub use reference_codec::{
    with_model_output_context, ReferenceCodec, ReferenceCodecError, ReferenceFailure,
    ReferenceHelper, ReferenceOutput, ReferenceOutputError, ReferenceOutputKind, ReferenceScope,
};
#[cfg(test)]
mod application;
use fsl_replay_base::bounds;
use fsl_replay_base::exact_probabilistic;
use fsl_replay_certificate_check::certificate;
#[cfg(test)]
use fsl_replay_spine::route;

/// Construct the independently bounded storage owner used by certificate checks.
pub use fsl_replay_certificate_check::certificate::resources::checker_storage;
pub use fsl_replay_certificate_check::contract_check;
use fsl_replay_certificate_check::hybrid;
/// Canonical checked-expression atom labels shared by lowering and reporting.
pub use fsl_replay_clause::canonical_atom;
use fsl_replay_clause::clause_evaluation;
use fsl_replay_engine::compile_entry;
use fsl_replay_engine::composite;
use fsl_replay_engine::execute;
use fsl_replay_settle::call_replay_context;
pub use fsl_replay_spine::backends;
use fsl_replay_spine::build_inventory;
/// Project kernel-only test evaluations through the same conversion as a checked call.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub use fsl_replay_spine::spine::call::convert_outcome as convert_outcome_for_test;
#[cfg(test)]
mod hybrid_outcome_tests;
#[cfg(test)]
mod replay_complete_package_tests;
#[cfg(test)]
mod replay_composite_wire_tests;
#[cfg(test)]
mod replay_funding_outcome_tests;
use fsl_replay_base::identity;
use fsl_replay_base::limits;
use fsl_replay_certificate_check::hybrid_replay;
use fsl_replay_engine::instance_records;
pub mod model_check;
#[cfg(test)]
use fsl_foundation::task_transition::TaskTransitionAction;
use fsl_replay_base::solver_status;
use fsl_replay_base::task_transition;
use fsl_replay_certificate_check::not_digitisable;
use fsl_replay_engine::monitor_plan;
use fsl_replay_engine::scalar_smt;
use fsl_replay_spine::object_environment;
use fsl_replay_spine::object_reference_witness;
use fsl_replay_spine::replay_model_input;
pub use model_check::digital_state_graph::{
    explore_digital_state_graph, explore_digital_state_graph_with, DigitalGraphEdge,
    DigitalGraphLimit, DigitalStateGraph,
};
pub use replay_model_input::{PackageEvaluator, PackageModelCheckInput, PackageWindowEvaluation};
pub use solver_status::SolverStatus;
pub use task_transition::TaskTransitionTemplate;
pub mod outcome;

pub use certificate::plan::{
    check_plan_certificate, PlanCertificateCheckFailure, PlanCertificateCheckRequest,
    PlanCertificateCheckStop, PlanCertificateOutcome, PlanCertificateRule,
    PlanCertificateSelection, SourcePlanSelection,
};
pub use fsl_replay_base::plan_certificate_transport;
use fsl_replay_base::product_action;
/// FR-286: the typed refusal pairs produced by replay and its spine.
pub use fsl_replay_base::CATALOG_PAIRS;
use fsl_replay_certificate_check::probability_certificate;
use fsl_replay_certificate_check::probability_certificate_wire;
pub use fsl_replay_planner::plan_certificate;
pub use fsl_replay_planner::planner;
mod proof_result;
/// Protocol-analysis producer types available through the replay facade.
pub mod protocol_analysis {
    pub use fsl_replay_base::protocol_analysis::refusal::{
        RealizabilityOutcome, RealizabilityRefusal,
    };
    pub use fsl_replay_base::protocol_analysis::request::RealizabilityRequest;
    pub use fsl_replay_engine::protocol_analysis::*;
}
/// Public refinement paths for checker operations and producer witnesses.
pub mod refinement {
    mod checker;
    pub use crate::protocol_witness::{RefinementWitness, RefinementWitnessError};
    pub use checker::*;
}

#[cfg(not(test))]
use fsl_replay_certificate_check::request;
use fsl_replay_engine::protocol_witness;
use fsl_replay_engine::refinement_query;
pub use protocol_witness::{RefinementWitness, RefinementWitnessError};
pub use refinement::data as refinement_data;
pub use refinement::ClaimRef;
#[cfg(test)]
mod request {
    pub use fsl_replay_certificate_check::request::*;
    #[path = "../../../fsl-replay-certificate-check/src/request/fixture.rs"]
    pub(crate) mod fixture;
    pub mod decoder {
        pub(crate) use super::fixture as tests;
        pub use fsl_replay_certificate_check::request::decoder::*;
    }
    mod facade_tests;
}
#[cfg(test)]
#[path = "../../fsl-replay-certificate-check/src/request/package_mutation_fixture.rs"]
mod package_mutation_fixture;
mod result;
use fsl_replay_engine::scalar;
/// Wire values shared by the replay readers and writers.
pub mod shared_wire {
    pub use fsl_replay_base::model_check::bound::{BoundForm, ProbabilisticBound};
    pub use fsl_replay_base::model_check::graph_evidence;
    pub use fsl_replay_base::result::identity_admission::IdentityAdmission;
    pub(crate) use fsl_replay_base::shared_wire::diagnostic;
    pub use fsl_replay_base::shared_wire::{
        join_pointer_with, node_id_text, protocol_send_record_wire,
        protocol_send_record_wire_with_budget, protocol_transition_wire,
        protocol_transition_wire_with_budget, protocol_wire_from_native, state_key_from_text,
        state_key_text, typed_value_wire, DbmBound, DiagnosticItemContext,
        DiagnosticProjectionError, DiagnosticReadContext, DiagnosticReadError,
        DiagnosticStreamReservation, DiagnosticWhere, LocatedReason, RationalObject,
        RecordedDiagnosticCause, RecordedDiagnosticStream, StateLocus, TransitionIdentity,
        WireDefect, WireDefectKind,
    };
}
pub use shared_wire::diagnostic::output_admission_catalog;
pub use shared_wire::{
    DiagnosticItemContext, DiagnosticProjectionError, DiagnosticReadContext, DiagnosticReadError,
    DiagnosticStreamReservation, DiagnosticWhere, RecordedDiagnosticCause,
    RecordedDiagnosticStream,
};
pub mod settle;
pub use fsl_replay_spine::source_inventory;
/// Source operations and higher replay operations at the public facade.
pub mod spine {
    pub use clause::{
        assertion_json, assertion_of, authenticate_emission, clause_batch_compatible,
        disposition_report, name_clause_atom, package_function_claim_report,
        package_function_claim_snapshot_refusal, pending_report, prepare_clause_batch, profile_reads,
        render_clause_atom, run_bare_value_invariants, run_clause, run_clause_batch,
        run_clause_batch_borrowed, run_clause_batch_with_selection, run_clause_with_cancel,
        run_clause_with_cancel_and_selection,
        run_model_clause_observing_activation, run_package_behaviours,
        run_package_frame, run_package_snapshots, run_package_state_clause,
        run_package_trace_subject, run_program_batch_with_cancel, run_temporal_behaviours,
        run_temporal_behaviours_with_cancel, run_temporal_behaviours_with_cancel_and_selection,
        run_temporal_valuation, run_temporal_valuation_with_cancel,
        run_temporal_valuation_with_cancel_and_selection, run_trace_subject_clause,
        settle_correction, settle_run_correction, temporal_batch_exit_code, temporal_batch_outcome,
        AdmittedLate, AdmittedPosition, AdmittedValue, Advance, AuthenticatedTemporalSelection,
        AuthenticationFailure, CarriedClauseLimits, ClauseBatchPreparation, ClauseDisposition,
        ClauseMark, ClauseRefusal, ClauseRun, ClauseRunBatchItem, ClauseRunBatchOutcome,
        ClauseRunBatchRefusal, ClauseRunBatchSelectionOutcome, ClauseRunRefusal, ClauseRunUsage,
        ClauseTraceKind, ConsequentContext, ConsequentContextKind, ConsequentContextRef,
        ConsequentEventRefusal, ConsequentObservationLimits, ConsequentSourceEvent,
        ConsequentSourceEvents, ConsequentState, CorrectionRecord, FiniteWindowPremises,
        FiniteWindowReport, FiniteWindowReportView, FiniteWindowSupport, LateEntry,
        PackageAuthentication, PackageBehaviours, PackageFrameRun, PackageSampledRequest,
        PackageSelectionNotRead, PackageSnapshotRequest, PackageStateClauseRequest,
        PackageTraceSubjectRequest, PackagesStage, PreparedClauseBatch, ProgramBatchCallOutcome,
        ProgramBatchItemResult,
        ProgramBatchOutcome, ProgramBatchRefusal, ProgramBatchSelection, ProgramCompilationRequest,
        RenderedClauseAtom, RunBinding, SharedFiniteWindowReport, TemporalAuthentication,
        TemporalBounds, TemporalValuation, TraceRefusal, TraceSubjectClauseRequest,
        ValueInvariantsBatchFailure, ValueInvariantsBatchOutcome, ValueInvariantsBatchRequest,
        CLAUSE_STATE_FORMAT,
    };
    pub(crate) use fsl_replay_clause::spine::clause;
    pub(crate) use fsl_replay_engine::spine::protocol_premises;
    use fsl_replay_engine::spine::protocol_structure;
    pub use fsl_replay_engine::spine::{
        admission_evidence, bind_scalar_operands, check, check_units, check_with_profile_catalog,
        package, package_with_temporal_selections, request_available_package_selections,
        request_check_selections, request_model_selections, request_package_selections, run,
    };
    #[cfg(feature = "filament-extraction")]
    pub use fsl_replay_engine::spine::{check_fences, check_native_fences};
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    pub use fsl_replay_spine::spine::lifecycle::UNIT_FINISHES as POSITION_UNIT_FINISHES;
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    pub use fsl_replay_certificate_check::execute::compilation::compile_request_count;
    #[cfg(feature = "test-support")]
    pub use fsl_replay_spine::spine::package_with_temporal_selections_and_probe;
    pub use fsl_replay_spine::spine::{
        admit_canonical_value_form, admit_parsed_unit_list, canonical_function_arguments,
        classify_clause_run, classify_compile, classify_refusal, core_vocabulary, effective_form,
        extension_forms, from_source_diagnostic, invalid_snapshot_relationship_identity,
        item_run_disposition_value, item_run_result_value, node_key_form, parse,
        parse_selecting_extensions, parse_selecting_extensions_context, parse_with_context,
        parse_with_extensions, parse_with_extensions_context, preflight_unit_list, query_proof,
        read_canonical_clause_run_request, read_clause_run_request, read_cover,
        read_evidence_ledger, read_labelled, read_lower_boundary, read_native_run_result,
        read_native_run_result_bounded, read_outcome_diagnostics, read_progress_assertion,
        read_route_result, read_sample_text, refusal_or_fault, relationship_call_outcome,
        relationship_package_selection, run_package, same_clause_run_disposition, sample_position,
        select, select_units, snapshot_relationship_member, temporal_disposition_json,
        tl_support_of, undefined_item_disposition_value, universe_form,
        unknown_snapshot_relationship, write_clause_run_result, write_clause_run_result_for,
        write_clause_run_result_for_with_admission, write_clause_run_result_for_with_extraction,
        AdmittedModels, AdmittedUnitList, AnchorWire, ArgumentDefect, AtomReading,
        AvailabilityState, BindIdentityCause, BindOutcome, BindRefusal, BindingWire, BoundOperand,
        BoundScalarOperands, BuildProvenance, Call, CallArgument, CallExecution, CallIncomplete,
        CallLocation, CallLocus, CallLocusRecord, CallOrigin, CallOutcome, CallRefusal,
        CallSnapshot, CallValue, CanonicalValueReadError, CheckRefusals, CheckSubject, CheckedUnit,
        CheckingLimits, Classification, ClauseArgument, ClauseArgumentValue, ClauseArgumentWire,
        ClauseRef, ClauseRunRecord, ClauseRunRequest, ClauseRunSelectionWire, ClauseRunSource,
        ClauseRunStage, ClauseSelectionParts, ClauseSelectionPartsKind, ClauseSelectionWire,
        ClockSelectionCause, ClockSelectionDeclaration, ClockSelectionRefusal, ClosureRead,
        CommandErrorRecord, CompileRefusal, ComponentKind, CorrectionRefusal, CounterexampleRead,
        CoverWire, DeclarationProfileComponent, DependencyComponent, DependencyInput,
        DependencyInputRefusal, DependencyLimits, DependencyReferenceComponent, DimensionRead,
        DocumentObject, DomainPackages, EffectiveIdRead, EmitRefusal, EmittedUnit,
        EvidenceLedgerFile, EvidenceLedgerReadError, EvidenceLimits, ExportLimits,
        ExtractionBinding, ExtractionBody, ExtractionMap, ExtractionOriginal, ExtractionOutcome,
        ExtractionPosition, ExtractionRecord, ExtractionRegion, ExtractionSegment,
        ExtractionSegments, ExtractionSpan, FairnessGranularityRead, FairnessKindRead,
        FairnessOperationRead, FairnessRead, FenceCheckCause, FieldValue, FieldsView,
        FiniteWindowAssessment, FormatMarker, FrameSelectionWire, FrontEndFailure,
        FrontEndFailurePayload, FrontEndStop, FunctionSelectionWire, GuardRead,
        IdentityEncodingRefusal, ImportRefusal, IndeterminateReasonRead, InvalidClock,
        ItemRunOutcome, KindAvailability, Label, Labelled, LateCutoff, LateInputs, Located,
        LocatedCheckRefusal, LowerBoundaryWire, ModelBindingRead, ModelComponent, ModelStepRead,
        ModelTransitionRead, NativeConstructionFailure, NativeRunLimits, NativeRunOutcome,
        NativeRunReadError, NativeRunResult, NativeRunResultError, NestedRefusal,
        ObjectReferenceWire, ObligationState, ObservationLimitsWire, ObservedValuation,
        OperandSource, OperationClause, OperationName, OrderKeyWire, OutcomeDiagnosticRead,
        OverObject, PackageAtomAttributionFailure, PackageCallResult, PackageEmissionLimits,
        PackageRun, PackageSourceAttributionFailure, PackageViews, ParseReport, ParseRequest,
        ParsedUnitSource, PendingObligation, ProfileCatalogInput, ProfileCheckFailure,
        ProfileClosureStatus, ProfileComponent, ProfileUseAdmission, ProfileUseKind,
        ProfileUseResult, ProgressLimitReached, ProgressLimits, ProgressLowerBoundary,
        ProgressRefusal, ProgressValueRead, ProgressWire, ProtocolAnalysisKind,
        ProtocolAnalysisRecord, ProtocolAnalysisSettlement, ProtocolCheckSite,
        ProtocolIncompleteCause, ProtocolInconclusiveCause, ProtocolProofBasis, ProtocolProofCause,
        ProtocolProofCorrespondence, ProtocolProofDisposition, ProtocolProofRequest,
        ProtocolProofResult, ProtocolRecordError, ProtocolResult, ProtocolSettlementEntry,
        RefinementClass, RefusalCause, RefusalLocus, RelationWire, RelationshipSelection,
        RequestClocks, RoleComponent, RoleKind, RouteResult, RunClassification, RunPosition,
        RunRefusal, RunRelation, RunRequest, RunSpan, ScalarOccurrence, SemanticDiagnostic,
        SemanticSeverity, SourceComponent, SourceHolder, SourceLocus, SourceRef, SpineLimits,
        SpineStage, StampInterval, StateClauseExecutionPoints, StaticSubject, StepTag,
        StructureError, SubjectUnavailable, SuppliedLibrary, SuppliedObservation,
        TemporalClockSelection, TemporalIndeterminateReason, TemporalOutcome,
        TemporalPositionRefusal, TemporalRecord, TemporalRefusal, TemporalTraceParts,
        TemporalTraceRefusal, TemporalUndefinedCause, TemporalVerdict, TemporalWindowRefusal,
        TimedObservation, TimestampedCover, TimestampedMissingValuation, TimestampedObservation,
        TimestampedOrderKey, TimestampedParts, TlClosure, TlSupport, TlTarget, TlUnmatched,
        TypeDeclaration, TypeReport, TypeRequirement, UndefinedLocusRead, UnitBoundDefect,
        UnitCheckOptions, UnitListRefusal, UnsupportedDiagnostic, ValueInvariantEvaluation,
        WireArgument, DEFAULT_LIVE_OCCURRENCES, DEFAULT_MODEL_MAX_CANDIDATES,
        EMIT_OUTPUT_BYTES_DEFAULT, EVIDENCE_LEDGER_FORMAT, I2_NATIVE_JOIN_STORAGE_DEFAULT,
        SAMPLE_AUTHORITY,
    };
    pub(crate) use fsl_replay_spine::spine::{call_requirements, compile};
    #[cfg(feature = "filament-extraction")]
    pub use fsl_replay_spine::spine::{
        CheckLimits, NativeFenceDiagnostic, NativeFenceReport, NativeFenceRequest,
        NativeFenceResult, NativeFenceUnit,
    };
    #[cfg(feature = "filament-extraction")]
    pub use fsl_replay_spine::spine::{
        FenceArtifact, FenceArtifactMetadata, FenceCheckRequest, FenceDiagnostic, FenceReport,
        FenceResult, FilamentFenceCheckCause,
    };
    pub use fsl_replay_spine::spine::{PositionCheckOptions, PreparedPositionInputs};
    pub use protocol_premises::protocol_premises_from_view;
    pub use protocol_structure::{arena_names, replay_protocol_analysis, ProtocolReplayRefusal};
    #[cfg(test)]
    pub(crate) mod call_site;
    #[cfg(test)]
    mod bind {
        pub(super) use fsl_replay_spine::spine::bind::*;
        #[cfg(test)]
        mod tests;
    }
    #[cfg(test)]
    mod lifecycle {
        #[cfg(test)]
        use fsl_replay_base::limits::spine_limits::PackageEmissionLimits;
        pub(super) use fsl_replay_spine::spine::lifecycle::*;
        #[cfg(test)]
        use fsl_semantics::library::extension::HeldExtensions;
        #[cfg(test)]
        mod tests;
    }

    #[cfg(test)]
    mod call {
        #[cfg(test)]
        mod tests;
    }
    #[cfg(test)]
    mod run_value {
        #[cfg(test)]
        mod accounting_tests;
        #[cfg(test)]
        #[path = "../../../../fsl-replay-spine/src/spine/run_value/fixture.rs"]
        mod fixture;
    }
    #[cfg(test)]
    #[path = "../../../fsl-replay-spine/src/spine/call/lookup_driver_fixtures.rs"]
    pub(crate) mod call_fixtures;
    #[cfg(test)]
    pub(crate) mod fixture_ids {
        pub(crate) use fsl_replay_base::test_support::fixture_universe as universe;
    }
    #[cfg(test)]
    #[path = "../../../fsl-replay-spine/src/spine/spine_model.rs"]
    pub(crate) mod spine_model;
    #[cfg(test)]
    pub(crate) use crate::composition_fixture::{compose, ComposedUnit};
}
pub mod statistical;
use fsl_replay_base::supplied_limits;
use fsl_replay_base::target;
use fsl_replay_base::witness;
use fsl_replay_base::witness_entry_name;
use fsl_replay_base::written_operation;
pub use fsl_replay_engine::value_check;
pub use written_operation::{OperationIdentities, OperationRestoreRefusal};

#[cfg(test)]
use fsl_package::ObligationIdentity;

#[cfg(test)]
#[path = "../../tests/support/replay_execution_composition.rs"]
mod composition_fixture;
#[cfg(test)]
#[path = "../../tests/support/outcome_diagnostic.rs"]
mod outcome_diagnostic_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_composite_input.rs"]
mod replay_composite;
#[cfg(test)]
#[path = "../../tests/support/replay_execution_small.rs"]
mod replay_execution;
#[cfg(test)]
#[path = "../../tests/support/replay_job.rs"]
mod replay_jobs;
#[cfg(test)]
#[path = "../../tests/support/replay_packages.rs"]
mod replay_packages;

pub use crate::proof_result::certificate_refusals::CheckerResourceRefusal;
pub use crate::proof_result::certificate_refusals::ExactProbabilityGraphError;
pub use crate::proof_result::certificate_refusals::TaskProductKeyRefusal;
pub use crate::proof_result::claim_forms::ClosedFormAnalysis;
pub use crate::proof_result::closed_form_outcome::{
    AmcEvidence, ClosedFormEvidence, ClosedFormOutcome, DemandWitness, HighModeMiss, JobIterates,
    MissEvidence, TaskFixpoint,
};
pub use crate::proof_result::proof_certificate::{
    ClosureCertificate, Component, ComponentCertificate, ComponentWitness, ProductStateRef,
    ProofCertificate,
};
pub use crate::reference_codec::{
    TaskProductReferenceError, ZoneCertificateReferenceError, ZoneCertificateWireError,
};
pub use admitted::{
    AdmittedComposite, AdmittedCompositeForm, AdmittedContext, AdmittedDimension,
    AdmittedDimensionEquivalence, AdmittedEnum, AdmittedEnumCase, AdmittedLookupRefusal,
    AdmittedRefusal, AdmittedResource, AdmittedUnionMember, AdmittedUnit,
};
pub use bounds::{BoundExceeded, ReplayLimits, DEFAULT_REPLAY_INPUT_BYTES};
pub use build_inventory::{
    build_inventory, Application, BuildInventory, Consumer, Family, InventoryList, Profile,
    UnknownInventoryList,
};
pub use call_replay_context::{
    run_with_replay_context, CallReplayContext, ReplayContextRun, RunWithReplayContext,
};
pub use certificate::closed_form::check::{
    CertificateRefusal, CheckedSchedule, ClaimTriple, ClosedFormResult,
};
pub use certificate::closed_form::recompute::{ClosedFormCheck, ClosedFormDisagreement};
pub use certificate::closed_form::task_set::{
    refusal_cause as task_set_refusal_cause, refusal_code as task_set_refusal_code,
    ClosedFormScheduleClaim, ClosedFormTask, ScheduleSubject, TaskSet, TaskSetRefusal, TimeMember,
};
pub use certificate::closure::{
    check_closure, check_components, check_components_over_stutter_closure, check_protocol_closure,
    check_protocol_components, CertificateRejection, CertificateRequest, ClosureRefusal,
    ProtocolCertificateRequest, TemporalCertificateCheck,
};
pub use certificate::product::{
    check_model_relation_closure, check_package_hyper_closure, check_product_closure,
    product_state_key, HyperExecutionEdges, HyperSubjectClosure, HyperTransitionEdge,
    HyperTransitionTuple, HyperTupleStop, ModelRelationClosureRequest, PackageHyperClosureRequest,
    ProductClosure, ProductClosureCertificate, ProductClosureCheck, ProductClosureRefusal,
    ProductClosureRelationBytes, ProductClosureRequest, ProductStateKey,
};
pub use certificate::resources::CheckerResources;
pub use certificate::settlement::ModelCheckSettlementError;
pub use certificate::simulation::{
    check_simulation_certificate, CertifiedEdge, CertifiedPosition, EvaluationOutcome, FailedStep,
    SimulationCertificate, SimulationCertificateRequest, SimulationRefusal, UndeterminedStep,
};
pub use certificate::smt::{
    check_authored_induction_smt_proof, check_exact_authored_induction_smt_proof,
    check_refinement_smt_proof, check_smt_proof, AuthoredInductionSmtCertificate, ProofFormat,
    RefinementSmtCertificate, RefinementSmtRequest, RefutedQuery, SmtProofBasis,
    SmtProofCertificate, SmtProofCheck, SmtProofOutcome,
};
pub use certificate::state_graph::{check_state_graph, StateGraphCertificateRequest};
pub use certificate::subject::{
    checked_subject, into_checked_subject, subject_binding, CheckedProductSubject, CheckedSubject,
    ModelTraceSubject, ProtocolCheckSubject, SettlementClockSelection, SubjectBinding,
    SubjectPackage, SubjectRunLimits, TimedReplay,
};
pub use certificate::task_product::wire::{
    task_product_from_wire, task_product_from_wire_with_references, task_product_to_wire,
    task_product_to_wire_with_references,
};
pub use certificate::task_product::{
    task_product_closed_finite_product, task_product_closed_no_release_product,
    task_product_no_release_from_plan, task_queue_bound_candidate_max_jobs,
    task_queue_bounds_from_evaluator_task_set, TaskArrivalKind, TaskArrivalPhase, TaskClockCeiling,
    TaskClosureEvidence, TaskClosureMethod, TaskDiagonalConstraint, TaskDiagonalOperator,
    TaskJobPhase, TaskLiveJob, TaskPendingBudgetChange, TaskProductCertificate,
    TaskProductShapeReason, TaskProductShapeRefusal, TaskQueueBound, TaskSchedulerControl,
    TaskSubtraction, TaskTimeProgress, TaskTransitionTemplateWire,
};
pub use certificate::zone::{LuBounds, Zone, ZoneError};
pub use certificate::zone_certificate::retention::ZoneCertificateScope;
#[cfg(feature = "test-support")]
pub use certificate::zone_certificate::AbstractModelJoinSupply;
#[cfg(feature = "test-support")]
pub use certificate::zone_certificate::AbstractPackageProvision;
pub use certificate::zone_certificate::{
    check_free_delay_zone_certificate, check_state_graph_certificate, check_zone_certificate,
    check_zone_certificate_accounted, read_stored_certificate, AcceptanceSet, CertEdge, CertNode,
    CertifiedItem, CheckedStateGraphCertificate, CheckerFault, ComponentReason, Components,
    DivergenceWitness, DivergentTarget, EdgeEffect, FairnessMember, ItemIdentity, NonZeno,
    ProductMark, QuotientEdge, QuotientIdentity, QuotientInitial, QuotientStop, QuotientVertex,
    RefinementIdentity, RefinementPart, SilentMove, StateGraphCertificateDecision,
    StateGraphCertificateForm, StateGraphPart, StoredCertNode, StoredZone, StoredZoneCertificate,
    TaskProductQuotient, TaskReplayResourceRefusal, TaskReplayResources, ZoneCertificate,
    ZoneCertificateRefusal, ZoneCertificateRequest, ZoneCertificateVerdict, ZoneCertificateWire,
    ZoneObligation, UNDEFINED_POSITION_STATE,
};
pub use certificate::{CertificateMember, CertificateRule};
pub use fsl_foundation::ident::{PopulationName, PopulationRef};
/// FR-322 "Operand index segments": a package's graph and its wire ids.
pub use fsl_package_base::wire_id::{structural_key, WireGraph, WireIdError};
pub use fsl_replay_base::certificate::product::vocabulary::{HyperProductMember, ProductEvidence};
pub use fsl_replay_base::model_check::state_graph_certificate::StateGraphCertificate;
pub use fsl_replay_base::proof_result::failed_step::IncompleteLimit;
pub use fsl_replay_base::proof_result::subject_universes::{
    bind_universes, check_universes, unique_source_population, AmbiguousUniversePopulation,
    SubjectDocuments, UniverseSelectionRefusal,
};
pub use fsl_replay_base::reference_codec::TaskProductWireError;
pub use fsl_replay_engine::application::{
    ApplicationBeginRefusal, ApplicationEnvironment, ApplicationRegistry, CallableLookupRefusal,
    CallableSelection, CheckedApplicationProgress, CheckedApplicationSession,
    CheckedClosureCompilation, CheckedClosureHandle, ClosureOwnerRefusal, NestedCallOccurrence,
    NestedCallSite, NestedCallSiteRefusal, NominalDeclaration, NominalDeclarationForm,
    NominalDeclarationMember, NominalDeclarationRefusal, SelectionRefusal,
};
pub use fsl_replay_engine::spine::{call_site, compile_with_requirements, run_with_requirements};
pub use fsl_replay_settle::settle::plugin_replay::ReplayRunToken;
pub use fsl_replay_spine::spine::call_site::{
    locate_in_checked, CallSite, CallSiteContext, CallSiteInputs, CallSiteRefusal,
    CallSiteSelection, CallSiteUnit, ClauseName, ClauseSite, FieldName, FieldSite, FunctionSite,
    ImportedFunctionName, ImportedFunctionSite, OperationSite, PopulationSite, ValueParitySite,
};
pub use limits::model_check_limits::ProbabilityDocumentIoLimits;
pub use limits::spine_limits::{StageLimitNameRefusal, StageLimits};
pub use limits::CertificateCheckLimits;
pub use proof_result::certificate_locus::{CertificateLocus, QueryPart};
pub use spine::call_requirements::{
    call_requirements_for, CallRequirement, CallRequirements, RunWithRequirements,
};
// FR-491: the state-clause evaluation entry and its typed result, at the root
// so CG names them without naming `spine` (ADR-011 FB-05, T-12 rule (a)).
pub use clause_evaluation::{
    evaluate_clause, ClauseEvaluation, ClauseEvaluationRequest, ClauseIncomplete,
    ClauseObservation, ClauseRefusal,
};
/// The checked owner's opaque admitted integer-division selection.
pub use filament_checked::integer_division::AdmittedIntegerDivision;
/// The semantic owner's division-definition admission and closed definition references.
pub use fsl_semantics::check::admit_integer_division;
pub use fsl_semantics::value::{DefinitionReference, DefinitionRole};

pub use crate::hybrid_replay::{ExactCheck, ExactRecord, ReplayRecord, StaticCheck, StaticReplay};
pub use crate::proof_result::bound_dimension::BoundDimension;
pub use crate::proof_result::solver_basis::ClaimHorizon;
pub use crate::proof_result::solver_basis::NegativeHorizon;
pub use crate::proof_result::solver_basis::SolverCoverage;
pub use crate::proof_result::solver_basis::SolverHorizon;
pub use crate::proof_result::solver_basis::SolverMethod;
pub use crate::proof_result::solver_basis::SolverOutcome;
pub use crate::proof_result::solver_basis::SolverStop;
pub use compile_entry::{
    acquire_checked_closure, acquire_checked_closure_with_integer_division, compile_admitted,
    compile_package, prepare_frame_replay_selection, FrameReplayAssociationReason,
    FrameReplayPreparationRefusal, PreparedFrameReplaySelection,
};
pub use composite::{replay_composite_parity, settle_verified_shadow};
pub use composite::{
    CompositeParityReport, CompositeParityResult, IncompleteStage, VerifiedShadowReport,
    VerifiedShadowResult,
};
pub use exact_probabilistic::ExactProbBuildIssue;
#[cfg(feature = "bench-counters")]
pub use execute::ParseCounts;
pub use execute::{
    parity_obligation, replay, replay_operator_parity, replay_value_parity, BoundEntries, Domain,
    ParityArgument, ParityPreimage, ReplayJob, ReplayRefusal, ReplayRoute, ValueParityReport,
    ValueParityResult,
};
pub use fsl_foundation::{InvalidQualifiedName, QualifiedName};
pub use fsl_replay_base::result::replay_values::{GraphReplayResult, GraphReplaySettlement};
pub use fsl_replay_certificate_check::execute::refusal::causes::{
    DependencySelectionsCause, FrameIdentityMismatch, MalformedOperationReason, PackageReadRefusal,
    ParityBoundRefusal, ScalarIdentityMismatch,
};
pub use fsl_replay_engine::graph_settlement_replay::GraphReplaySelection;
pub use fsl_replay_engine::source_replay::{
    check_closed_form, check_probability_certificate, check_probability_certificate_package,
    check_probability_certificate_source, replay_model_graph,
    replay_model_graph_with_cancel_and_temporal_selections,
    replay_model_graph_with_temporal_selections, replay_model_subject, replay_model_trace,
    replay_model_trace_with_temporal_selections,
    replay_protocol_model_subject_with_temporal_selections,
    replay_protocol_trace_from_model_subject, replay_protocol_trace_with_temporal_selections,
    GraphSourceReplayEvidence, ProtocolModelSubjectSelection, ProtocolReplayEvidence,
};
pub use fsl_replay_settle::hybrid_plugin_proof_record;
pub use fsl_replay_settle::settle::exact_probabilistic::settle_exact_prob_build_issue;
pub use fsl_replay_settle::settle::exact_probabilistic::ExactProbBuildRecord;
pub use fsl_replay_spine::spine::call_site::value_identity::{
    value_parity_obligation, IdentityEncodeError, ValueParityArgument, ValueParityPreimage,
};
pub use hybrid::{
    check_exact_hybrid_plan_certificate, hybrid_locus_site, hybrid_locus_wire, hybrid_term_home,
    settle_hybrid_candidates, AdmittedHybridProcessItem, AdmittedHybridProcessRequest,
    BudgetRefusal, CertificateRead, CertificateRecord, CertificateStatus, HybridAnswer,
    HybridEntryRefusal, HybridPlanAnswer, HybridPlanCertificate, HybridPlanSchedule,
    HybridPlanSolveRequest, HybridPlanVerdict, HybridProcessDependency,
    HybridProcessDependencyPackage, HybridProcessItem, HybridProcessPackageContext,
    HybridProcessRequest, HybridProcessRequestRefusal, HybridProcessStage, HybridProvider,
    HybridSettlement, HybridSolveRequest, HybridVerdict, OptionRefusal, PlanCertificateCheck,
    SolverBudget, SolverResult, UnsupportedConstruct, HYBRID_CERTIFICATE_CHECKER,
};
#[doc(hidden)]
pub use hybrid_replay::ProbeOutcome as HybridProbeOutcome;
pub use hybrid_replay::{
    admit as admit_hybrid_trace, check_certificate as check_hybrid_certificate,
    check_certificate_for as check_hybrid_certificate_for, exact_replay, exact_replay_for,
    polynomial_class_gap, read_certificate as read_hybrid_certificate, static_replay,
    static_replay_for, Acceptance as HybridCertificateAcceptance,
    CertificateOutcome as HybridCertificateOutcome, CertificateRefusal as HybridCertificateRefusal,
    Decisive as HybridDecisive, ExactGap, ExactInterval, ExactReal, ExactReplay, ExpansionGap,
    Expect as HybridCertificateExpect, ExpressionLocus, ExpressionSite, Fired as HybridFired,
    HybridBounds, HybridBox, HybridCertificate, HybridCertificateBody, HybridCertificateBox,
    HybridCertificateRule, HybridCertificateStep, HybridCheck, HybridCheckBounds,
    HybridCheckLimits, HybridCounterexample, HybridCounterexampleKind, HybridInput,
    HybridReplayBounds, HybridReplayRefusal, HybridTrace, HybridWireRefusal,
    InitialHull as HybridInitialHull, Interval as HybridInterval, JsonPointer,
    ModelReader as HybridModelReader, ProofCoverage as HybridProofCoverage,
    ReadStop as HybridReadStop, Rejection as HybridCertificateRejection, Root, TermLocus,
    TraceBefore, TraceFault, TraceJump, TraceRefusal, TraceState, Tri as HybridTri, UndefinedCause,
    UndefinedInstant, UndefinedPackage, MAX_BOXES as HYBRID_MAX_BOXES,
    MAX_COEFFICIENT_BITS as HYBRID_MAX_COEFFICIENT_BITS, MAX_CONSTRAINTS as HYBRID_MAX_CONSTRAINTS,
    MAX_REPLAY_STEPS as HYBRID_MAX_REPLAY_STEPS, MAX_WITNESSES as HYBRID_MAX_WITNESSES,
};
pub use identity::PackageId;
pub use identity::{DeclaredDomain, DefinitionSourceRef, ProfileSelection, TracePosition};
pub use limits::spine_limits::LimitAboveReader;
pub use limits::{CallerLimits, EngineLimits, RenderLimits, SmtRunLimits, WorkerCounts};
pub use model_check::counterexample::{
    undefined_finding, ClaimPredicate, ClauseRunCounterexample, ClosureStutter, CounterexampleKind,
    Lasso, LoopProofCounterexample, LoopProofFailure, LoopProofObligation, MappingSite,
    ModelClauseCounterexample, ModelStep, ObservedTemporalCounterexample, ObservedTemporalKind,
    ObservedTemporalStep, Race, StepSite, TemporalCounterexample, TimedPoint, UndefinedEvaluation,
    UndefinedLocus, UndefinedSite,
};
pub use model_check::existential_outcome::{ExistentialInstanceOutcome, ExistentialOutcome};
pub use model_check::existential_settle::{
    settle_existential, settle_existential_unchecked, settle_package_existential, ExistentialRecord,
    ExistentialSettlementRefusal,
};
pub use model_check::finite_hyper_replay::{
    replay_finite_hyper_refutation, reproduce_finite_hyper_refutation, FiniteHyperReplayFailure,
    FiniteHyperReplayRequest, PopulationDocument, PopulationTrace, ReproducedFiniteHyperRefutation,
};
pub use model_check::graph_evidence_read::{read_item_evidence, ItemEvidenceSubject, ItemOutcome};
pub use model_check::graph_replay::{replay_model_graph_from_package, GraphReplayControls};
pub use model_check::graph_settle::{
    settle_state_graph, settle_state_graph_unchecked, GraphReplayData, GraphSettlementRequest, StateGraphMethod,
    StateGraphRecord, StateGraphSettlementContext,
};
pub use model_check::hyper_counterexample::{
    HyperCounterexample, HyperCounterexampleKind, HyperLocus, HyperStep, HyperTrace,
    HyperUndefined, MatchWitness, StepMark,
};
pub use model_check::hyper_outcome::{
    BoundCovers, HyperOutcome, HyperReducedScope, HyperReductionCause,
};
pub use model_check::hyper_replay::{
    check_match_witness, replay_hyper_trace_tuple, replay_model_relation_tuple, HyperReplayRequest,
    MatchWitnessCheck,
};
pub use model_check::hyper_settle::{
    settle_hyper_check, settle_hyper_check_unchecked, settle_hyper_check_with_source,
    settle_hyper_form, settle_hyper_smt,
    settle_model_relation_check, settle_package_hyper_check, HyperRecord, HyperSettleRefusal,
    HyperSettlementRequest, LimitOrigin, SettledHyperCheck, UsedLimit,
};
pub use model_check::hyper_smt_outcome::{
    HyperProductIdentity, HyperQueryRequest, HyperSmtOutcome, HyperSmtResult, ProductMember,
    SmtMethod,
};
pub use model_check::hyper_smt_query::{encode_hyper_query, encode_hyper_query_in, HyperQuery};
pub use spine::compile::{CompileRequest, CompileUnit};
pub use spine::EmittedUnit;
/// The SMT replay API for HP-2 products, kept together as the replay module's
/// narrow downstream surface (FR-315).
pub mod replay {
    pub use crate::{
        encode_hyper_query, HyperProductIdentity, HyperQuery, HyperQueryRequest, SubjectIdentity,
    };
}
pub use crate::proof_result::verdict_label::CertificateChecker;
pub use crate::proof_result::verdict_label::Execution;
pub use crate::proof_result::verdict_label::ResultLabel;
pub use fsl_foundation::stop_record::StopRecord;
pub use fsl_replay_base::result::terminal_data::{ModelCheckLimit, ProducerLocusWire};
pub use fsl_replay_certificate_check::model_check::replay::global_conformance::replay_global_conformance;
pub use fsl_replay_settle::model_check::settle::record::ModelCheckRecord;
pub use limits::model_check_limits::{
    ExactProbLimit, ExactProbLimits, ModelCheckLimits, DEFAULT_EXACT_PROB_MAX_CLOCKS,
    DEFAULT_EXACT_PROB_MAX_CLOCK_CAP, DEFAULT_EXACT_PROB_MAX_CLOCK_SCALE,
    DEFAULT_EXACT_PROB_MAX_ITERATIONS, DEFAULT_EXACT_PROB_MAX_POLICY_ITERATIONS,
    DEFAULT_EXACT_PROB_MAX_PRECISION_BITS, DEFAULT_EXACT_PROB_MAX_RATIONAL_BITS,
    DEFAULT_EXACT_PROB_MAX_WITNESS_PATHS, DEFAULT_EXACT_PROB_PRECISION_BITS,
    DEFAULT_MAX_AUTOMATON_STATES, DEFAULT_MAX_RELATION_TUPLES, DEFAULT_MAX_WALK_STEPS,
    DEFAULT_MAX_WITNESS_SET, DEFAULT_WITNESS_SAMPLES,
};
pub use model_check::identity::{
    node_occurrence, ClauseHyperIdentity, ClauseIdentity, ClauseRootRefusal, StateGraphIdentity,
};
pub use model_check::item::{
    CheckItem, CheckItemData, Instance, InvariantClause, ItemRefusal, LivenessTranslation,
    ModelCheckInstanceContext, ModelCheckItem, OwnedCheckItem, Translation,
};
pub use model_check::limits::DEFAULT_WITNESS_SEED;
pub use model_check::outcome::{
    MemoryCause, ModelCheckOutcome, ReductionCause, RunStats, UndecidedCause,
};
pub use model_check::refinement_replay::{
    replay_free_delay_refinement_trace, replay_protocol_assumption_witness,
    replay_refinement_trace, replay_refinement_trace_accounted, replay_timed_refinement_trace,
    ProtocolAssumptionReplaySettlement,
};
pub use model_check::refinement_settle::{
    settle_refinement, settle_refinement_native_safety_finding, settle_refinement_refusal, settle_refinement_safety,
    settle_refinement_safety_with_assumption_replay, settle_refinement_with_assumption_replay,
    settle_refinement_with_evidence_mode, settle_refinement_without_finding,
    RefinementHalfValue, RefinementRecord, RetainedRefinementTraceSettlement,
};
pub use model_check::replay::native_wire::SeparatingWitnessRecordWire;
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub use model_check::replay::replay_timed_counterexample;
pub use model_check::replay::{
    clone_recording_read_json, materialize_recording_read_json,
    materialize_recording_read_json_with_ordinary_items, project_native_protocol_node_text,
    project_native_protocol_output, read_native_protocol_node_key, read_native_protocol_step_owned,
    replay_checked_source_model_trace, replay_model_subject_from_package,
    replay_model_trace_from_package, replay_model_wire, replay_protocol_model_subject_from_package,
    replay_protocol_trace_from_model_subject_package, replay_protocol_trace_from_package,
    replay_protocol_wire, replay_task_product_counterexample, BehaviourValuationEnd,
    BehaviourValuations, CheckedItemSource, ClosureRule, DelayBar, HandoffSupply,
    ModelSubjectReplayEvidence, ModelTraceEnd, ModelTraceEvidence, ModelTraceObservation,
    ModelTraceRefusal, ModelTraceReplayResult, ModelTraceRun, ModelTraceSettlement,
    ModelTraceValue, NativeProtocolPrefixView, ProtocolTraceEnd, ProtocolTraceRun,
    ProtocolTraceSubject, ReplayControls, ReplayRequestInput, StrongFairnessHint,
};
pub use model_check::settle::{
    RuntimeSettlement,
    cancelled_model_terminal, model_terminal, model_terminal_with_owner,
    move_model_diagnostics_to_terminal, native_protocol_memory_bound, retain_model_terminal, settle_global_conformance,
    settle_model_check, settle_model_check_induction, settle_model_check_observing, settle_model_check_ordinary, settle_model_check_over_stutter_closure,
    settle_model_check_unchecked, settle_model_check_without_independent_evidence,
    settle_protocol_check, settle_protocol_check_unchecked,
    settle_protocol_verdict_before_diagnostics, settle_smt_proof, settle_smt_proof_with_evidence,
    smt_query_digest, try_map_model_diagnostics, GlobalConformanceRequest,
    ModelCheckTerminalRetentionError, ModelSettlementRequest, ModelTraceReplaySelection,
    ProtocolSettlementRequest, SmtProofSettlement, TraceReplayData, TraceReplayRoute, Truth,
    EXPLICIT_STATE, K_INDUCTION,
};
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub use fsl_replay_engine::settlement_replay::with_failing_replay_emitter;
#[doc(hidden)]
pub use fsl_replay_engine::settlement_replay::{measure_replay_document, MeasuredReplayDocument};
#[cfg(feature = "test-support")]
pub use model_check::settle::{
    settle_model_check_with_source, settle_protocol_check_with_source, ModelCheckOutcomeView,
    SettledModelCheck,
};
pub use model_check::smt_query::{
    encode_smt_query, encode_temporal_smt_query, Refusal, SmtEncodingLimits, SmtEncodingRefusal,
    SmtQueryKind, SmtQuerySubject,
};
pub use model_check::state_graph::{
    GraphEvidence, GraphEvidenceEnvelope, GraphUndefined, GraphWitness, LassoWitness, ModelLasso,
    ModelPath, OpenCause, RunEnd, StateGraphInstanceOutcome, StateGraphOutcome,
    StateGraphPropertyForm, TrapClosure, WitnessPath, WitnessSource,
};
pub use model_check::step_safety::{
    certify_step_records, settle_step_records, InitialRefinementReplay, StepCertification,
    StepCertificationError, StepRecordVerdict, StepRecordsSettlement, StepSafety,
};
pub use model_check::step_settle::{
    BackendCertificate, OtherBackendResult, StepBackendOutcome, StepSimulationSettlement,
    STEP_INDUCTION_DEPTH,
};
pub use model_check::subject_identity::SubjectIdentity;
pub use model_check::trace_engine::{
    behaviour_valuations, evaluate_model_trace, evaluate_protocol_trace,
};
pub use monitor_plan::{
    canonical_rational, plan_obligations, ActivationToken, AtomId, ClockBindingKey, FormulaToken,
    MonitorAtom, MonitorPlanRefusal, MonitorProgram, MonitorSubject, MonitorTarget, PlanId,
    PlanRootPremises, PremiseDefect, SubformulaId, TickInterval, TimedMonitorPlan,
    TimingObligation, TimingObligationSettings, PLAN_ROOT_BINDINGS,
};
pub use proof_result::refinement_values::RetainedRefinementReplayParity;
pub use scalar_smt::{
    encode_induction_queries, encode_scalar_smt_query, InductionEncodingRefusal, InductionQueries,
    InductionQueryPart, ScalarSmtEncodingRefusal, ScalarSmtOperation, ScalarSmtQuery,
};
#[cfg(feature = "test-support")]
pub use scalar_smt::encode_exact_induction_candidate;

// FR-492: the refinement simulation query, its request and kind, as
// replay-owned wrappers (FR-100-AC-8), so CG names neither `spine` nor
// `fsl_eval` (ADR-011 FB-05, T-12).
pub use refinement_query::{
    encode_refinement_query, RefinementHandoffRefusal, RefinementKeyRefusal, RefinementQueryKind,
    RefinementQueryRequest, RefinementQuerySubject, RefinementUniverse,
};

pub use fsl_replay_base::certificate::simulation::vocabulary::{
    ConcreteFairness, ConcreteTransition,
};
pub use fsl_replay_base::model_check::counterexample::refinement::{
    ObservationField, ObservationLabel, TerminalSuccessDirection,
};
pub use fsl_replay_base::model_check::counterexample::{
    MappingRowRef, ObjectKey, RefinementFailure, StepArgument, StepRejection,
};
pub use fsl_replay_base::refinement::protocol_system::vocabulary::AbstractProtocolSystem;
pub use fsl_replay_base::refinement::read::vocabulary::{
    FieldMapping, HistoryRow, HistoryRows, HistoryUpdate, MappingExpression, MappingTarget,
    ObjectMapping, PopulationMapping, RefinementRead, RefinementWorld, RefinementWorldView,
    StepMapping,
};
pub use proof_result::refinement_values::RefinementTraceSettlement;
pub use refinement::{
    AbstractClass, AbstractInitial, AssumptionIdentity, AssumptionOrigin, AssumptionSelectedMember,
    AssumptionSide, AssumptionTarget, CandidateFairHop, CandidateFairState, CandidateFairStep,
    CandidateLivenessError, CandidateStep, ConcreteStep, EvalFailure, HiddenSlot, HistoryValues,
    LivenessHalf, MappedState, MappingFailure, MappingUndetermined, OpenArgumentRows,
    PackageRefinement, PackageRefinementRefusal, PairedAssumptionPath, PairedAssumptionStep,
    ProtocolAssumptionFairness, ProtocolAssumptionReason, ProtocolAssumptionWitness,
    ProtocolBindingData, ProtocolCandidate, ProtocolClassKey, ProtocolPathNode, ProtocolPathRef,
    ProtocolRelationError, ProtocolStateRelation, ProtocolStep, ProtocolStepView, ProtocolSteps,
    ProtocolSystemsRefusal, ProtocolTrace, RefinementOutcome, RefinementPosition,
    RefinementReplayRequest, RefinementSystems, RequiredTemporalFairness, SafetyOutcome,
    SafetyUndecided, SourceRefinement, StateIndex, StepResult, StepVerdict, StepViewRefusal,
    SubjectRefusal, Taken, Undetermined, UnsteppedConstruct,
};
// The equality operator a composite parity claim names (FR-358).
pub use filament_semantic_value::declaration::EqualityOperator;
// The typed identity and catalog code a `TerminalRecord` and a
// `TerminalValue` are built from, so the code generator, which depends on
// this crate alone, names them without naming `fsl_foundation`.
pub use crate::probability_certificate::document::key::{
    activated_product_key, activated_product_key_with_budget, formula_product_key_with_budget,
    model_product_key, model_product_key_with_budget, pending_product_key_with_budget,
    reset_product_key_with_budget,
};
pub use crate::probability_certificate::model_state_product_key;
pub use crate::probability_certificate::witness::{
    subsystem_from_bytes, subsystem_from_long_run, subsystem_from_measure_document,
    subsystem_from_reset_long_run, subsystem_from_value_bound, subsystem_from_weighted_long_run,
};
pub use crate::probability_certificate::witness::{
    ProbabilisticCounterexample, ProbabilitySubsystemCertificate, ProbabilityUndefinedWitness,
    ProbabilityWitnessPath, ProbabilityWitnessStep,
};
pub use crate::proof_result::claim_forms::ProbabilisticSchedulerChoice;
pub use crate::proof_result::claim_forms::ProbabilityBoundSide;
pub use crate::proof_result::claim_forms::SubsystemBoundKind;
pub use crate::proof_result::cross_check_vocabulary::CrossCheck;
pub use crate::proof_result::cross_check_vocabulary::CrossCheckRefusal;
pub use crate::proof_result::cross_check_vocabulary::CrossCheckRun;
pub use crate::proof_result::cross_check_vocabulary::CrossCheckVerdict;
pub use crate::proof_result::cross_check_vocabulary::SmtCrossCheckTool;
pub use filament_contract_model::{std001_code, Std001Code};
pub use fsl_foundation::{BackendId, Code, RequestIndex};
pub use fsl_replay_base::outcome::diagnostic::OutcomeDiagnostic;
pub use fsl_replay_base::outcome::label::{undefined_reason, ItemLabel, Operation, OUTCOME_FORMAT};
pub use fsl_replay_base::outcome::locus::OutcomeLocus;
pub use fsl_replay_base::outcome::wire_values::StateGraphInstance;
pub use fsl_replay_base::probability_certificate_data::{
    ExactProbabilityCertificate, ExactProbabilityValue, ProbabilityCertificatePart,
};
pub use fsl_replay_certificate_check::probability_certificate::document::{
    LongRunClassPair, LongRunProbabilityComponent,
};
pub use instance_records::{Combined, InstanceRecordStep, InstanceVerdict};
pub use not_digitisable::{
    digital_closed_constraint, not_digitisable_from_state_graph, NotDigitisable, NotDigitisableRule,
};
pub use outcome::move_load_buffering_diagnostics_to_outcome;
pub use outcome::{
    assignments_wire, assignments_wire_with_enum_members, certificate_identity_wire,
    claim_locus_wire, graph_evidence_wire, graph_evidence_wire_for_parameters,
    graph_undefined_occurrence, hyper_counterexample_wire, omitted_witnesses,
    package_graph_undefined_occurrence, probabilistic_undefined_wire, probabilistic_wire,
    protocol_temporal_wire, read_model_counterexample_wire, read_outcome_diagnostics,
    read_outcome_document, read_outcome_document_with_diagnostics, read_protocol_counterexample,
    read_recording_result_entry, read_task_temporal_counterexample, read_task_temporal_document,
    read_temporal_counterexample, read_temporal_counterexample_in, replay_model_trace_document,
    replay_task_product_trace, sampled_witness_wire, state_key_wire, task_product_transition_wire,
    task_source_transition_wire, task_temporal_wire, task_temporal_wire_with_queue_growth,
    task_transition_wire, temporal_wire, temporal_wire_from_initial, test_trace_wire,
    ClauseRunNotAnItem, ConformanceClosureOutput, ConformanceGlobalOutput,
    ConformanceInstanceRecoveryOutput, ConformanceMessageBoundOutput, ConformanceObligationOutput,
    ConformancePrefixOutput, ConformanceProjectionOutput, ConformanceRecordingIdentity,
    ConformanceRecoveryOutcome, ConformanceReplayOutput, CounterexampleWireError, ExecuteResult,
    ItemCause, ModelCounterexampleWire, OmittedWitness, OutcomeDiagnosticRead, OutcomeDocument,
    OutcomeDocumentRead, OutcomeItem, OutcomeItemError, OutcomeReadError, OutcomeStage,
    ParityReason, ProbabilisticValueSchema, RecordingResultCause,
    TemporalCounterexampleReadRefusal, TraceAlphabet, UnspelledMember, WitnessDeclarations,
};
pub use planner::{
    read_premise_item, read_result_entry, read_settlement_request, Budget, PlannerDeclaration,
    PlannerResult, PremiseItem, PremiseResult, ResultEntry, SettlementRequest,
};
pub use probability_certificate::digital_probability_product_key_with_delay;
pub use probability_certificate::FairnessRecord;
pub use probability_certificate::MonitorMember;
#[cfg(feature = "test-support")]
pub use probability_certificate::PhaseProbe;
pub use probability_certificate::{
    assemble_measure_probability_document, assemble_probability_proof_document,
    conditional_measure_probability_certificate, digital_probability_product_key,
    is_digital_timed_key, read_general_activation_probability_certificate,
    read_general_long_run_probability_certificate,
    read_general_long_run_reset_probability_certificate, read_long_run_probability_certificate,
    read_measure_probability_certificate, read_probability_certificate,
    read_probability_proof_document, read_reset_long_run_probability_certificate,
    read_value_bounds_measure_certificate, read_value_bounds_probability_certificate,
    read_value_bounds_probability_proof_document, read_weighted_long_run_probability_certificate,
    timed_certificate_model_state, write_elapsed_quantile_subsystem,
    write_fair_probability_certificate, write_general_activation_probability_certificate,
    write_general_long_run_probability_certificate,
    write_general_long_run_reset_probability_certificate, write_long_run_probability_certificate,
    write_measure_probability_certificate, write_on_each_window_document,
    write_probability_certificate, write_probability_proof_document,
    write_probability_proof_document_with_work_scope, write_reset_long_run_probability_certificate,
    write_scheduler_choice, write_value_bounds_certificate, write_value_bounds_measure_certificate,
    write_value_bounds_proof_document, write_weighted_long_run_probability_certificate,
    ActivationPhase, BoundMembers, CertificateRole, ChainRefusal, ClaimBinding, ClaimClock,
    ClockPlace, Corner, DigitalClockKey, DigitalDeadlineKey, DigitalProductKeyInput,
    DigitalProductKeyRead, DigitalTail, ExactProbabilityAcceptance,
    ExactProbabilityCertificateCheck, GeneralLongRunControl, GeneralLongRunDocument,
    LongRunOptimization, LongRunPolicyChoice, LongRunPolicyRow, LongRunProbabilityDocument,
    MeasureObjective, MeasurePayoffKind, MeasureProbabilityDocument, OnEachInstances,
    OnEachOutcome, OnEachWindowActivation, OnEachWindowDocument, OnEachWindowReset,
    OnEachWindowResetPolicy, OnEachWindowRoot, ProbabilityCertificateDocument,
    ProbabilityCertificateLocus, ProbabilityCertificateRejection, ProbabilityCertificateRule,
    ProbabilityConditional, ProbabilityDocumentError, ProbabilityDocumentLimit,
    ProbabilityDocumentPathSegment, ProbabilityDocumentWireLocus, ProbabilityKeyAdmission,
    ProbabilityLimitReading, ProbabilityObjective, ProbabilityPackageRequest,
    ProbabilityProductKey, ProbabilityProofDocument, ProbabilityRewardObjective,
    ProbabilitySourceError, ProbabilitySourceLimits, ProbabilitySourceRequest,
    ProbabilityStateEvent, ProbabilityValueFreeAcceptance, ProbabilityWitnessError,
    ProbabilityWitnessReplay, ProofProfile, RegionClock, RegionKey, ReproducedProbabilityWitness,
    ReproducedTimedChain, ResetLongRunAnchor, ResetLongRunControl, ResetLongRunDocument,
    ResetLongRunInterval, ResetLongRunProjection, ResetLongRunRealization, ResetLongRunScope,
    ResetLongRunSide, TimedChain, TimedChainBranch, TimedChainState, TimedProbabilityForm,
    TimedProbabilityObjective, TimedProbabilityRoute, ValueBoundsMeasureCertificate,
    ValueBoundsPolicyHint, ValueBoundsProbabilityCertificate, ValueBoundsProbabilityProofDocument,
    WeightedLongRunProbabilityDocument, WorkloadFreeDelayRefusal,
};
#[cfg(feature = "test-support")]
pub use probability_certificate::{
    BoundedFairProbabilityPhase, CyclicMdpProbabilityPhase, ProductKeyMembershipProbe,
    RewardProbabilityPhase,
};
#[cfg(feature = "test-support")]
pub use probability_certificate::{LongRunProbabilityPhase, ProbabilityWitnessSemanticPhase};
pub use probability_certificate::{NativeGeneralLongRunControl, NativeRegionKey};
pub use probability_certificate::{ProbabilityCheckSubject, ProbabilitySubjectInput};

/// Staged compilation for the independent probability checker. Only its
/// admitted request can produce the corresponding sealed reply. The ordinary
/// source and package checks at the crate root bind the production writer.
pub mod probability_compilation {
    pub use fsl_replay_engine::probability_certificate::{
        check_probability_certificate_package, check_probability_certificate_source,
        CompiledProbability, ProbabilityPreparation, ProbabilityWork, SourcePhase,
    };
}

pub use fsl_replay_settle::settle::plugin_replay::{
    PluginReplayContext, PluginReplayInvocation, PluginReplayRefusal,
};
pub use fsl_replay_settle::settle::settlement::HyperTerminalRetentionError;
pub use probability_certificate_wire::{CertificateCheck, ProbabilityCertificateWireError};
pub use product_action::{
    ClassDelta, FreeDelay, FreeDelayActionRow, FreeDelayRow, FreeDelaysRace, FreeRacer, GivenRacer,
    NotMixedRace, ProductAction, ProductActionError, ProductActionRefusal, Schedule,
};
pub use proof_result::axes::{ActivationAxis, ExecutionAxis, OutcomeAxes, TruthAxis};
pub use proof_result::native_prefix_refusal::{
    NativeProtocolPrefixMember, NativeProtocolPrefixRefusal,
};
pub use proof_result::plugin_read::{
    read_assignment_counterexample, read_first_party_solver_basis, read_plugin_assignments,
    read_plugin_basis, read_plugin_certification, read_plugin_hybrid_counterexample,
    read_plugin_hybrid_counterexample_over, read_plugin_inconclusive_cause,
    read_plugin_inconclusive_cause_over,
};
pub use proof_result::scalar_agreement::ScalarAgreement;
pub use proof_result::warning_retention::RecordWarning;
pub use proof_result::{
    read_backend_provider_envelope, read_backend_provider_envelope_with_diagnostics,
    read_plugin_cause_kind, AppliedReduction, BackendProviderSource, BoundsExploration,
    BoundsMethod, Certification, CertificationPolicy, CrossCheckRefused, DeclineCode,
    EnvelopeSourceRefusal, ExactBound, ExactEntry, ExactOrBounds, ExactRational, Extremum,
    FslOnlyCause, IncompleteCause, InconclusiveCause, InstanceBound, MemoryBound,
    MemoryBoundMember, NotStochasticState, PluginInconclusiveRefused, PluginResultRefusal,
    PremiseOutcome, ProofBasis, ProofRefusalCause, ProofResultEnvelope, ProofResultRefusal,
    Proviso, RecordWarnings, RecordedWarning, RecordedWarningView, ReportedInconclusiveCause,
    RetainedUncertifiedProof, RetainedWarningSource, SettlementBasis, SharedCertificateLocus,
    SpillStorageFailure, StaleIdentity, StatedInstanceBound, StatedMemoryBound,
    StatisticalRequestRefusal, SymmetryBrokenCause, SymmetryRefusal, TerminalRecord,
    TerminalRecordParts, TerminalRecordRefusal, TerminalValue, ToolFailure, TransferReason,
    UnavailabilityCause, ValueCheckUnsupported, ValueFault, WeakAccessFailure,
};
// The inputs `call_site` takes and the typed operation name it and FR-115
// select by. They are defined in `spine` because the spine compile reads
// them; re-exported at the root so CG names them without naming `spine`,
// which it may not (ADR-011 §3 FB-05, T-12 rule (a)).
pub use spine::{
    DependencyInput, DependencyInputRefusal, OperationName, SourceHolder, SuppliedLibrary,
};
// FR-121, FR-640: the clock selections `call_site` compiles under.
pub use spine::{InvalidClock, RequestClocks};
// The O-07 occurrence key and O-12 source region these envelopes carry
// (#213 S-4), re-exported so CG, which reaches FSL only through this crate
// (ADR-011 FB-05), can name them. CG builds an occurrence key from a node id
// and the `Origin` re-exported below; a source region's constructor inputs
// (`fsl_foundation`'s `RawSourceRef`, `Revision` and `InvalidProvenance`)
// are not re-exported, so CG builds no source region.
pub use filament_semantic_value::provenance::OccurrenceKey;
pub use fsl_foundation::source::provenance::SourceRegion;
// The kernel identity types a `ReplayRequestWire`'s or a frame
// counterexample's members are built from -- `filament_exact`'s identifier,
// occurrence origin and role, and value-accounting limits -- re-exported so
// CG, which reaches FSL only through this crate (ADR-011 FB-05), builds one
// without its own direct dependency on `filament-exact` or `fsl-foundation`.
// These re-exports add constructors CG can call directly:
// `NodeKey::new`, `SourceIdentity::new`, `Identifier::new` and `Origin::new`/`Role::new`
// among them, and with `Origin` the occurrence key's own
// `OccurrenceKey::new(NodeKey, Origin)` becomes callable. None is a
// T-12-governed constructor (ADR-011 §3 FB-05), so no rule is broken; CG
// needs exactly these to build the requests `call_site` and `replay`
// (FR-098) and `replay_frame` (FR-116) read.
pub use filament_eval::ExecutionBackendChoice;
pub use filament_exact::{Identifier, NodeKey, Origin, PathSegment, Role, Value};
pub use filament_semantic_value::supplied_stop::SuppliedLimits;
pub use fsl_foundation::SourceIdentity;
pub use fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentLimits;
// FR-395: the types of `run`'s signature and result that the root did not
// export, so a consumer calls `run_with_requirements` and reads its result
// without naming `fsl_replay::spine` or `fsl_semantics`.
pub use filament_exact::{Cancel, CancelCause};
pub use fsl_semantics::library::LibraryName;
pub use fsl_semantics::model::object_environment::ObjectEnvironment;
pub use spine::{
    Call, CallArgument, CallIncomplete, CallLocus, CallOutcome, CallRefusal, CallValue,
    ClauseRunStage, CompileRefusal, NestedRefusal, RunRefusal, RunRequest, SpineLimits,
};
// FR-535: the bounded `native-run-result/2` consumer boundary, so CG reads and
// writes the exact result bytes without naming `spine` (ADR-011 FB-05).
pub use spine::{
    read_native_run_result_bounded, same_clause_run_disposition, temporal_disposition_json,
    write_clause_run_result, CallLocation, CallLocusRecord, CallOrigin, ClauseDisposition,
    ClauseRunRecord, ClauseRunUsage, CommandErrorRecord, ConsequentSourceEvents, NativeRunLimits,
    NativeRunOutcome, NativeRunReadError, NativeRunResult, NativeRunResultError, RefusalLocus,
    RunBinding, RunSpan, SourceRef, TemporalRecord,
};
// The input refusal a `ReplayRefusal::Input` and a value-parity
// `ValueParityResult::RefusedInput` carry.
pub use filament_semantic_value::call::InputRefusal;
// The ADR-014 B-4 proof bound a `DeclaredDomain` wraps, its domain key and
// finite domain, and the kernel integer and interval an integer range is
// built from, re-exported so CG, which reaches FSL only through this crate
// (ADR-011 FB-05), builds a `DeclaredDomain` without its own direct
// dependency on `fsl-foundation` or `filament-exact`. With them come their
// constructors -- `DomainKey`'s `Node` and `Population` variants,
// `FiniteBound::cardinality`/`integer_range`/`depth`, `IntegerInterval::new` and `Integer`'s `From`
// conversions -- and the refusals they return. None is a T-12-governed
// constructor (ADR-011 §3 FB-05).
pub use filament_checked::model::domain_package::DomainPackageRef;
pub use filament_exact::{EmptyInterval, Integer, IntegerInterval};
pub use filament_semantic_value::bound::DomainKey;
pub use filament_semantic_value::value_path::{
    InvocationBinding, InvocationDocumentRef, InvocationIdentity, ObservationIdentity,
    RuntimeValuePath, ValuePathStep, ValuePathSubject,
};
pub use fsl_foundation::bound::{
    DomainKind, EmptyFiniteBound, FiniteBound, FiniteBoundKind, ProofBound, ProofBoundRefusal,
};
pub use fsl_replay_certificate_check::execute::refusal::causes::{
    ObjectEnvironmentFailure, Unresolved,
};
pub use fsl_semantics::model::accounting::ModelNormalizationLimits;
pub use object_environment::{
    read_object_environment, write_object_environment, EnvironmentLabels, EnvironmentModel,
    EnvironmentObject, EnvironmentPopulation, ObjectEnvironmentDocument, ObjectEnvironmentRef,
    ObjectEnvironmentRefusal, ObjectEnvironmentWriteError,
};
pub use object_reference_witness::{object_reference_witness, ObjectReferenceError};
pub use request::decoder::{
    decode as decode_replay_request, decode_package_route as decode_replay_request_package_route,
    decode_with_owner, to_wire as replay_request_to_wire, ReplayRequestWire,
};
pub use request::{
    ByteProvision, DependencyEntry, DependencyEntryWire, InvocationIdentityCause,
    PackageMemberCause, ReplayPackage, ReplayPackageAdmissionRefusal, ReplayRequest,
    ReplayRequestRefusal, StateEnvironment,
};

pub use result::{
    incomplete_fields_json, projected_fields_json, read_bounded, runtime_value_path_json,
    CauseCodecError, DecidingElement, DisagreementCause, EvaluatedValue, FailureEvidence,
    HybridReplayRecord, HybridReplayResult, HybridReplaySettlement, HybridTraceDisagreement,
    IncompleteProjectionNativeFailure, InputArmResult, InputSettlement, ObservedTemporalParity,
    ObservedTemporalResult, ObservedTemporalSettlement, ReplayResult, ReplayResultVerdict,
    SeparatingWitnessRecord, SeparationReason, SeparationRefusal, TemporalDecisive,
    WitnessArmResult, WitnessCheck, WitnessFailure, WitnessSettlement,
};
pub use supplied_limits::{read_supplied_limits, SuppliedLimitsRefusal};
// FSpec FR-323: the replay target a packet, envelope and request each carry.
pub use target::{
    ModelSubjectTarget, NamedKind, ReplayEntry, ReplayOverBinding, ReplayTarget,
    ReplayTargetConversionRefusal, ReplayTargetMembers, RequestTargetWire, TargetMember,
    TargetSelectionRefusal,
};
// FR-265 and FR-268: the separation-check step and the FSpec FR-207 value
// path a separating witness record carries, re-exported so CG names them
// through this crate (ADR-011 FB-05).
pub use fsl_foundation::node_wire::NodeWireError;
pub use fsl_foundation::witness::SeparationStep;
pub use fsl_replay_engine::execute::{OperatorParityReport, OperatorParityResult};
pub use scalar::{
    CompositeEvidence, CompositeIdentity, CompositeParityClaim, EqualityOutcome, FalsifiedParity,
    GeneratedFault, NativeCause, NativeOutcome, NativeParityObservation, OperandIdentity,
    OperandRefusal, OperatorClaim, OperatorIdentity, Refinement, ScalarAgreementView, ScalarClaim,
    ScalarOperand, ScalarOperation, ScalarOperator, ScalarOutcome, ValueClaim, ValueIdentity,
    VerifiedShadow,
};
pub use spine::clause::{DerivationRefusal, FrameReplayResult, StateClauseReplayResult};

pub use fsl_replay_base::result::{ObservedTemporalEnvelope, ReplaySource};
pub use fsl_replay_clause::{derive_state_clause_witness, replay_frame, replay_state_clause};
pub use witness::{
    BoundedWitnessReadError, CanonicalAssignment, ClaimedChange, DecodeRefusal, EntryFault,
    EnvelopeSource, FamilyPayload, FrameCounterexample, FrameOperation, MalformedTranscript,
    NoPayload, QuantityMagnitude, ValueTextError, Witness, WitnessBinding, WitnessEnvelope,
    WitnessField, WitnessPacket, WitnessRefusal, WitnessSlot, WitnessValue, WitnessValueType,
};
pub use witness_entry_name::witness_entry_name;
// FR-116: the FR-106 document, object and FR-115 frame witness types a
// frame counterexample and its replay result carry, re-exported so CG can
// name and build them through this crate (ADR-011 FB-05). The node and
// occurrence identities are built from the `NodeKey`, `Origin` and
// `Identifier` re-exported above.
pub use filament_checked::key::DeclarationKey;
pub use fsl_semantics::model::intake::ModelPackageInput;
pub use fsl_semantics::model::observation::{
    AdmissionFailure, AdmissionRecord, DocumentRef, FrameChange, FrameWitness, LinkDifference,
    SelectedObject,
};

// FR-122: the state-clause counterexample's replay entry, payload and
// result, and the FR-106 observation types a payload is built from and a
// refusal names, re-exported so CG can name and build them through this
// crate (ADR-011 FB-05).
pub use filament_semantic_value::temporal::StateClauseKind;
pub use fsl_replay_base::result::StateClauseCounterexample;
pub use fsl_replay_certificate_check::execute::refusal::causes::ClauseIdentityMismatch;
pub use fsl_semantics::model::observation::{
    AnchorKind, ClauseSelectionInput, ObservationForm, ObservationLimits, SelectedAnchor,
    SnapshotValue,
};

#[cfg(test)]
pub(crate) use test_support::{
    fixture_effective, fixture_node, fixture_universe, test_invocation_ref,
};

#[cfg(test)]
mod redaction_tests {
    use ix_trace_rs::trace;

    use super::*;
    use crate::test_support::fixture_identifier;

    fn value_limits(seed: u64) -> filament_exact::ValueLimits {
        filament_exact::ValueLimits {
            integer_bits: seed,
            decimal_digits: seed,
            scale_expansion: seed,
            text_input_bytes: seed,
            text_scalars: seed,
            normalized_scalars: seed,
            unit_edges: seed,
            value_occurrences: seed,
        }
    }

    /// FR-073-AC-3 (TC-211): a malformed-transcript refusal from the witness
    /// envelope renders with no unredacted content, and a separately,
    /// validly constructed value carrying the same content stays fully
    /// readable through its typed accessor.
    #[trace("TC-211", "FR-073-AC-3")]
    #[test]
    fn tc_211_refusal_causes_redact_while_typed_accessors_stay_readable() {
        // Half 1: a validly constructed request whose byte provision
        // carries entry X's exact bytes.
        let entry_x: Vec<u8> = (0..4096u32).map(|i| (i % 241) as u8).collect();
        // It returns the full content through the typed accessor.
        let valid_wire = ReplayRequestWire {
            certificate: None,
            profile_selections: vec![],
            package: crate::request::decoder::tests::raw_package_descriptor(
                "fixture",
                &[("registry".to_owned(), "pkg-a".to_owned())],
            ),
            dependencies: Vec::new(),
            replay_target: crate::RequestTargetWire::function(
                QualifiedName::new(vec![fixture_identifier("f")]).unwrap(),
                crate::target::test_key(),
            ),
            source: std::sync::Arc::new(ReplaySource::Input(vec![CanonicalAssignment {
                parameter: crate::fixture_node(9),
                value: WitnessValue::Integer(1),
            }])),
            invocation: Some(crate::test_invocation_ref()),
            observation: Some(crate::ObservationIdentity {
                authority: "test".to_owned(),
                identity: "lib-test-observation".to_owned(),
            }),
            source_invocation: Some(crate::test_invocation_ref()),
            obligation_identity: crate::ObligationIdentity::new(crate::fixture_node(2), None, 0),
            backend: "kani-backend-1".to_owned(),
            state_environment: StateEnvironment::new(vec![]),
            value_limits: value_limits(1),
            stage_limits: std::collections::BTreeMap::new(),
            supplied_limits: None,
            object_environment: None,
            declared_domains: Vec::new(),
            byte_provision: vec![("registry".to_owned(), "pkg-a".to_owned(), entry_x.clone())],
            documents: vec![],
        };
        let valid_request =
            crate::request::decoder::decode(valid_wire, crate::ReplayLimits::default()).unwrap();
        let looked_up = valid_request
            .byte_provision()
            .get(&crate::DefinitionSourceRef::new(
                "registry".to_owned(),
                "pkg-a".to_owned(),
            ))
            .unwrap();
        assert_eq!(looked_up, entry_x.as_slice());

        // Half 2: witness envelope malformed-transcript refusal.
        let marker = "MARKER-transcript-y-4c2b1a";
        let untrimmed = format!("leading-junk<<<assertion|h|c|{marker}=1>>>");
        let refusal = Witness::parse(untrimmed).unwrap_err();
        let rendered = format!("{refusal:?} {refusal}");
        assert!(!rendered.contains(marker));

        // A separately, validly constructed witness from the trimmed block
        // still returns the marker through its typed accessor.
        let valid_witness = Witness::parse(format!("<<<assertion|h|c|{marker}=1>>>")).unwrap();
        assert!(valid_witness
            .concrete_values()
            .iter()
            .any(|(name, _)| name == marker));
    }
}

#[cfg(test)]
mod model_diagnostic_ownership_tests;

#[cfg(test)]
mod statistical_outcome_tests;

#[cfg(test)]
mod exact_probabilistic_outcome_tests;

#[cfg(test)]
mod clause_accounting_outcome_tests;
#[cfg(test)]
#[path = "../../tests/support/replay_clause_compile.rs"]
mod clause_compile_fixture;
#[cfg(test)]
mod clause_frame_outcome_tests;
#[cfg(test)]
mod clause_function_outcome_tests;
#[cfg(test)]
mod clause_observation_outcome_tests;
#[cfg(test)]
mod clause_path_outcome_tests;
#[cfg(test)]
#[path = "../../tests/support/replay_clause_request.rs"]
mod clause_request_fixture;
#[cfg(test)]
mod clause_temporal_outcome_tests;
#[cfg(test)]
mod clause_witness_outcome_tests;
#[cfg(test)]
#[path = "../../tests/support/replay_config_version.rs"]
mod config_version_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_frame_fixture.rs"]
mod frame_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_history_outcome_fixture.rs"]
mod history_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_nodes_fixture.rs"]
mod nodes_fixture;
#[cfg(test)]
#[path = "../../fsl-replay-clause/src/temporal_fixture.rs"]
mod temporal_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_temporal_outcome_inputs.rs"]
mod temporal_input_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_witness_high_fixture.rs"]
mod witness_fixture;

#[cfg(test)]
mod clause_malformed_trace_outcome_tests;

#[cfg(test)]
mod clause_item_cause_tests;
#[cfg(test)]
#[path = "../../tests/support/replay_graph_fixture.rs"]
mod graph_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_observed_temporal.rs"]
mod observed_temporal_fixture;
#[cfg(test)]
mod observed_temporal_settlement_tests;
#[cfg(test)]
#[path = "../../tests/support/replay_wire_fixture.rs"]
mod wire_fixture;
