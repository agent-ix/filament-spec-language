// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-834: the FSL-owned lifecycle for `native-generate/1`.
//!
//! The driver implements [`GenerateExecutor`]. It lowers the admitted
//! checked package and resolves FR-290 candidates for every item before this
//! lifecycle dispatches any selected item-target call. This crate owns request
//! admission, ordered settlements, limit/cancellation checks and the strict
//! `filament-outcome/1` result boundary.

use std::{
    fs::{self, OpenOptions},
    io::Write,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use filament_exact::{Cancel, CancelCause};
use filament_semantic_value as semantic_value;
use fsl_replay::{read_outcome_document, OutcomeDocumentRead};
use ix_trace_rs::implements;
use serde_json::{json, Value};

use super::RunLimits;

#[cfg(test)]
#[path = "../../../tests/support/refinement_cas.rs"]
mod refinement_mapping_fixture;

const FORMAT: &str = fsl_foundation::wire_format::WireFormat::GenerateRequest.as_str();
const DEFAULT_WORK_UNITS: u64 = 16_777_216;
const DEFAULT_OUTPUT_BYTES: u64 = 16_777_216;
static NEXT_OUTPUT_STAGE: AtomicU64 = AtomicU64::new(0);

pub use fsl_analyze::analyze::document::RegistryEntry as GenerateRegistryEntry;
pub use fsl_replay::outcome::{
    GenerateArtifactData as GenerateArtifact, GenerateItemResult, GenerateSourceMapEntry,
    GenerateTarget,
};

/// One native-generate request item after FSL has admitted its shape.
#[derive(Clone, Debug)]
pub struct GenerateRequestItem {
    /// The requested claim name.
    pub claim: String,
    /// The explicitly requested FR-290 kind.
    pub kind: String,
    /// The optional caller-selected backend.
    pub backend: Option<String>,
    /// The requested generated target.
    pub target: GenerateTarget,
    /// Whether this item contributes to aggregate completeness.
    pub required: bool,
    /// Request-wide caller-supplied Kani generation bounds, present exactly
    /// for proof-harness requests. The executor parses `subject_path` after
    /// source/package admission and before candidate selection.
    pub kani: Option<GenerateKaniContext>,
}

/// The request-wide proof-harness generation context admitted by FSL.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenerateKaniContext {
    /// Exact caller memory ceiling in bytes.
    pub memory_bytes: u64,
    /// Exact caller wall-clock ceiling in milliseconds; zero is preserved.
    pub wall_clock_ms: u64,
    /// Nonempty Rust subject path, parsed by the driver after input admission.
    pub subject_path: String,
    /// The authored crate path, preserved for the driver-facing request.
    pub authored_crate: Option<String>,
    /// The crate path resolved against the request document's directory.
    pub crate_path: Option<std::path::PathBuf>,
    /// Explicit Kani unwind bound; absence uses the toolchain default.
    pub unwind: Option<u16>,
}

/// An admitted native-generate/1 request.
#[derive(Clone, Debug)]
pub struct GenerateRequest {
    /// The original closed request object, retained only by the FSL lifecycle
    /// while it admits the selected files.
    document: fsl_foundation::unique_json::Deep,
    /// Request items in their admitted order.
    pub items: Vec<GenerateRequestItem>,
    request_limits: RequestGenerateLimits,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct RequestGenerateLimits {
    work_units: Option<u64>,
    output_bytes: Option<u64>,
}

/// FSL-admitted source or checked-package inputs for driver-owned lowering.
///
/// This view contains typed results of FSL's existing source and strict
/// package readers. It deliberately has no JSON accessor.
pub enum GenerateAdmittedInputs {
    /// A source request whose selected program, libraries, models and
    /// request-level documents have been admitted by FSL.
    Source(Box<GenerateSourceInputs>),
    /// A checked package request admitted by the existing strict V2 handoff
    /// reader, with its identity and equality evidence retained.
    Package(Box<GeneratePackageInputs>),
}

impl GenerateAdmittedInputs {
    /// Borrow the admitted checked-package inputs mutably so the driver can
    /// continue consuming the original native-join ledger during prepare.
    pub fn package_mut(&mut self) -> Option<&mut GeneratePackageInputs> {
        match self {
            Self::Package(inputs) => Some(inputs),
            Self::Source(_) => None,
        }
    }
}

/// Typed source-route inputs retained for the driver's lowering and provider
/// preparation.
pub struct GenerateSourceInputs {
    pub(crate) program: crate::formal_source::FormalSource,
    pub(crate) parsed_program:
        Option<Result<fsl_replay::spine::ParsedUnitSource, fsl_replay::spine::FrontEndFailure>>,
    pub(crate) models: Vec<GenerateModelSource>,
    pub(crate) libraries: Vec<GenerateLibrarySource>,
    pub(crate) dependency_input: fsl_replay::spine::DependencyInput,
    pub(crate) package_input: fsl_semantics::model::intake::ModelPackageInput,
    pub(crate) package_name: String,
    pub(crate) spine_limits: fsl_replay::spine::SpineLimits,
    pub(crate) documents: fsl_semantics::model::observation::DocumentProvision,
    pub(crate) subject: fsl_analyze::analyze::document::SubjectSelection,
    pub(crate) memory: Vec<fsl_eval::simulation::protocol::MemorySelection>,
    pub(crate) limits: fsl_analyze::analyze::AnalyzeLimits,
    pub(crate) deadline_ms: Option<u64>,
    pub(crate) invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
    pub(crate) source_observation: Option<fsl_semantics::model::observation::DocumentRef>,
    pub(crate) certification: Option<fsl_replay::CertificationPolicy>,
    pub(crate) boundary: Option<GenerateBoundary>,
    pub(crate) diagnostics: Option<fsl_foundation::budget::RequestDiagnostics>,
    pub(crate) refinement_internals: Option<Value>,
    pub(crate) integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
    pub(crate) extension_catalog: fsl_semantics::library::bundle::DefinitionCatalog,
    pub(crate) profile_limits: fsl_semantics::library::bundle::ResolvedPackageLimits,
    pub(crate) clocks: Option<fsl_replay::spine::RequestClocks>,
    pub(crate) check_mode: semantic_value::checking::CheckMode,
}

/// A typed FSL-admitted model source and its source-format selector.
pub struct GenerateModelSource {
    pub(crate) format: String,
    pub(crate) source: crate::formal_source::FormalSource,
}

/// A typed FSL-admitted library source and its compile-time laws.
pub struct GenerateLibrarySource {
    pub(crate) identity: String,
    pub(crate) source: crate::formal_source::FormalSource,
    pub(crate) refinement_internals: Option<Value>,
    pub(crate) integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
}

/// A closed FSpec FR-822 observe-boundary choice.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GenerateBoundary {
    /// Use FR-182's model-state boundary.
    ModelState,
    /// Restrict protocol actions to the observe-only boundary.
    ObserveOnly,
}

impl GenerateBoundary {
    pub(super) fn parse(value: Option<&str>) -> Option<Option<Self>> {
        match value {
            None => Some(None),
            Some("model-state") => Some(Some(Self::ModelState)),
            Some("observe-only") => Some(Some(Self::ObserveOnly)),
            Some(_) => None,
        }
    }
}

/// Typed result of the strict checked-package handoff reader.
pub struct GeneratePackageInputs {
    pub(crate) package: std::sync::Arc<filament_contract_model::CheckedPackageV2>,
    pub(crate) package_bytes: Vec<u8>,
    pub(crate) identity_rows: fsl_package::ReadIdentityRows,
    pub(crate) equality_rows: Option<fsl_package::ReadEqualityRows>,
    pub(crate) dependencies: Vec<fsl_package::DependencyArtifact>,
    pub(crate) package_input: fsl_semantics::model::intake::ModelPackageInput,
    pub(crate) native_join_budget: filament_contract_model::NativeJoinBudget,
    pub(crate) hybrid_read: Option<fsl_package::HybridRead>,
    pub(crate) definition_catalog: fsl_semantics::library::bundle::DefinitionCatalog,
    pub(crate) package_name: String,
    pub(crate) models: Vec<GenerateModelSource>,
    pub(crate) documents: fsl_semantics::model::observation::DocumentProvision,
    pub(crate) subject: fsl_analyze::analyze::document::SubjectSelection,
    pub(crate) memory: Vec<fsl_eval::simulation::protocol::MemorySelection>,
    pub(crate) limits: fsl_analyze::analyze::AnalyzeLimits,
    pub(crate) deadline_ms: Option<u64>,
    pub(crate) invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
    pub(crate) source_observation: Option<fsl_semantics::model::observation::DocumentRef>,
    pub(crate) certification: Option<fsl_replay::CertificationPolicy>,
    pub(crate) boundary: Option<GenerateBoundary>,
    pub(crate) diagnostics: Option<fsl_foundation::budget::RequestDiagnostics>,
    pub(crate) identity_bytes: Vec<u8>,
    pub(crate) equality_bytes: Option<Vec<u8>>,
}

impl GenerateSourceInputs {
    /// The FSL-admitted program source with native and formal identities.
    pub fn program(&self) -> &crate::formal_source::FormalSource {
        &self.program
    }
    /// The single S1/S2 parse admitted by FSL, or its typed refusal. Model-unit
    /// sources are not FSL program units and therefore have no parsed unit.
    pub fn parsed_program(
        &self,
    ) -> Option<Result<&fsl_replay::spine::ParsedUnitSource, &fsl_replay::spine::FrontEndFailure>>
    {
        self.parsed_program.as_ref().map(Result::as_ref)
    }
    /// Consume the original admitted parse or its owned typed failure once.
    /// This lets preparation retain non-Clone failures without reparsing.
    #[implements("FR-280-AC-12")]
    pub fn take_parsed_program(
        &mut self,
    ) -> Option<Result<fsl_replay::spine::ParsedUnitSource, fsl_replay::spine::FrontEndFailure>>
    {
        self.parsed_program.take()
    }
    /// The selected domain model sources in request order.
    pub fn models(&self) -> &[GenerateModelSource] {
        &self.models
    }
    /// The selected library sources in request order.
    pub fn libraries(&self) -> &[GenerateLibrarySource] {
        &self.libraries
    }
    /// The FSL-parsed domain-package inputs selected by `models`.
    pub fn model_packages(&self) -> &fsl_semantics::model::intake::ModelPackageInput {
        &self.package_input
    }
    /// The checked-library dependency input built from the already-admitted
    /// library sources and their individual refinement/integer-division laws.
    pub fn dependency_input(&self) -> &fsl_replay::spine::DependencyInput {
        &self.dependency_input
    }
    /// The source package name used by the existing compiler route.
    pub fn package_name(&self) -> &str {
        &self.package_name
    }
    /// The caller's resolved source-import and model limits.
    pub fn spine_limits(&self) -> &fsl_replay::spine::SpineLimits {
        &self.spine_limits
    }
    /// The admitted document provision.
    pub fn documents(&self) -> &fsl_semantics::model::observation::DocumentProvision {
        &self.documents
    }
    /// The admitted default model subject.
    pub fn subject(&self) -> &fsl_analyze::analyze::document::SubjectSelection {
        &self.subject
    }
    /// The admitted memory selections.
    pub fn memory(&self) -> &[fsl_eval::simulation::protocol::MemorySelection] {
        &self.memory
    }
    /// The resolved analyze limits carried by this request.
    pub fn limits(&self) -> &fsl_analyze::analyze::AnalyzeLimits {
        &self.limits
    }
    /// The optional request deadline.
    pub const fn deadline_ms(&self) -> Option<u64> {
        self.deadline_ms
    }
    /// The caller-supplied invocation identity.
    pub fn invocation(
        &self,
    ) -> Option<&filament_semantic_value::value_path::InvocationDocumentRef> {
        self.invocation.as_ref()
    }
    /// The caller-selected source observation for function-target replay.
    #[implements("FR-620-AC-22")]
    pub fn source_observation(&self) -> Option<&fsl_semantics::model::observation::DocumentRef> {
        self.source_observation.as_ref()
    }
    /// The request's explicit certification policy, if present.
    pub fn certification(&self) -> Option<&fsl_replay::CertificationPolicy> {
        self.certification.as_ref()
    }
    /// The request's protocol observation boundary.
    pub const fn boundary(&self) -> Option<GenerateBoundary> {
        self.boundary
    }
    /// The request's explicitly granted diagnostics.
    pub fn diagnostics(&self) -> Option<&fsl_foundation::budget::RequestDiagnostics> {
        self.diagnostics.as_ref()
    }
    /// The program-level refinement-internals selection.
    pub fn refinement_internals(&self) -> Option<&Value> {
        self.refinement_internals.as_ref()
    }
    /// The program-level integer-division law.
    pub fn integer_division(&self) -> Option<&fsl_replay::AdmittedIntegerDivision> {
        self.integer_division.as_ref()
    }
    /// The request's validated extension definition catalog.
    pub fn extension_catalog(&self) -> &fsl_semantics::library::bundle::DefinitionCatalog {
        &self.extension_catalog
    }
    /// The profile-closure limits used by the existing compiler path.
    pub fn profile_limits(&self) -> &fsl_semantics::library::bundle::ResolvedPackageLimits {
        &self.profile_limits
    }
    /// Caller-supplied compile clock selections, already decoded by FSL.
    pub fn clocks(&self) -> Option<&fsl_replay::spine::RequestClocks> {
        self.clocks.as_ref()
    }
    /// The admitted per-function check mode (`Linked` when absent in request).
    pub const fn check_mode(&self) -> semantic_value::checking::CheckMode {
        self.check_mode
    }
}

impl GenerateModelSource {
    /// The model format selected by the request.
    pub fn format(&self) -> &str {
        &self.format
    }
    /// The FSL-admitted source.
    pub fn source(&self) -> &crate::formal_source::FormalSource {
        &self.source
    }
}

impl GenerateLibrarySource {
    /// The requested library package identity.
    pub fn identity(&self) -> &str {
        &self.identity
    }
    /// The FSL-admitted library source.
    pub fn source(&self) -> &crate::formal_source::FormalSource {
        &self.source
    }
    /// The library's source-selected refinement internals.
    pub fn refinement_internals(&self) -> Option<&Value> {
        self.refinement_internals.as_ref()
    }
    /// The admitted integer-division law selected for this library.
    pub fn integer_division(&self) -> Option<&fsl_replay::AdmittedIntegerDivision> {
        self.integer_division.as_ref()
    }
}

impl GeneratePackageInputs {
    /// The strict-reader admitted package graph.
    pub fn package(&self) -> &filament_contract_model::CheckedPackageV2 {
        &self.package
    }
    /// Resolve a request claim name against the package's admitted typed name
    /// rows, using the same package view as other FSL package readers.
    pub fn claim_occurrence(&self, name: &str) -> Option<fsl_package::ClaimOccurrence> {
        use fsl_package::AnalysisView;
        fsl_package::BarePackage::new(&self.package).claim_name(name)
    }
    /// The strict reader's typed requirement rows in admitted package order.
    pub fn requirement_items(&self) -> &[filament_contract_model::RequirementItemRow] {
        self.package.requirement_items()
    }
    /// The typed package requirement rows with their original package order
    /// and request indices. This view keeps value-validity records that are
    /// not selected by the current generate request, so the driver can retain
    /// package-wide FR-020 inputs without reparsing the package bytes.
    pub fn requirement_rows(&self) -> GeneratePackageRequirementRows<'_> {
        GeneratePackageRequirementRows::with_supply(
            &self.package,
            &self.identity_rows,
            self.equality_rows.as_ref(),
        )
    }
    /// Derive a single owned candidate context and route item from the
    /// strictly admitted package, charging the same native-join ledger used
    /// by its reader. Candidate selection remains with the driver.
    #[implements("FR-280-AC-12")]
    pub fn route_context(
        &mut self,
        row_index: usize,
        request_index: usize,
        subject: &fsl_analyze::analyze::document::SubjectSelection,
        hybrid_work_limit: u64,
    ) -> Result<
        (
            fsl_semantics::family::Requirements,
            Option<fsl_route::EvidenceKind>,
            fsl_route::request::RequirementItemParts,
        ),
        GeneratePackageItemError,
    > {
        let needs_hybrid_read = self.requirement_rows().requires_hybrid_read(row_index)?;
        if needs_hybrid_read && self.hybrid_read.is_none() {
            self.hybrid_read = Some(
                fsl_package::read_hybrids(&self.package, hybrid_work_limit)
                    .map_err(GeneratePackageItemError::HybridRead)?,
            );
        }
        let needs_model_input = self.requirement_rows().requires_model_input(row_index)?;
        let bare = fsl_package::BarePackage::new(&self.package);
        let model_input = if needs_model_input {
            Some(
                fsl_eval::simulation::model::PackageModelInput::of(
                    &bare,
                    &self.package_input,
                    self.limits.subject.normalization,
                )
                .map_err(|error| GeneratePackageItemError::ModelInputRefused {
                    row_index,
                    reason: error.to_string(),
                })?,
            )
        } else {
            None
        };
        let rows = GeneratePackageRequirementRows::with_supply(
            &self.package,
            &self.identity_rows,
            self.equality_rows.as_ref(),
        );
        rows.route_context(
            row_index,
            request_index,
            GenerateRouteInputs {
                subject,
                model_input: model_input.as_ref(),
                hybrid_read: self.hybrid_read.as_ref(),
                native_join_budget: &mut self.native_join_budget,
                hybrid_work_limit,
            },
        )
    }
    /// [`Self::route_context`] for a [`ClaimRoute`]: a row's context, or the
    /// context of a function claim, from the same resolution analyze reads.
    ///
    /// # Errors
    ///
    /// As [`Self::route_context`].
    #[implements("FSpec-FR-834-AC-23")]
    pub fn route_context_for(
        &mut self,
        route: &ClaimRoute,
        request_index: usize,
        subject: &fsl_analyze::analyze::document::SubjectSelection,
        hybrid_work_limit: u64,
    ) -> Result<
        (
            fsl_semantics::family::Requirements,
            Option<fsl_route::EvidenceKind>,
            fsl_route::request::RequirementItemParts,
        ),
        GeneratePackageItemError,
    > {
        match route {
            ClaimRoute::Row(row_index) => {
                self.route_context(*row_index, request_index, subject, hybrid_work_limit)
            }
            ClaimRoute::FunctionClause(claim) => GeneratePackageRequirementRows::with_supply(
                &self.package,
                &self.identity_rows,
                self.equality_rows.as_ref(),
            )
            .function_clause_context(
                claim,
                request_index,
                subject,
                &mut self.native_join_budget,
            ),
        }
    }
    /// Whether the selected strict package row needs model admission for its
    /// canonical route context. Other rows can be projected without creating
    /// a model reader that might refuse an unrelated package form.
    pub fn requires_model_input(&self, row_index: usize) -> Result<bool, GeneratePackageItemError> {
        self.requirement_rows().requires_model_input(row_index)
    }
    /// The shared path-condition frames referenced by typed requirement rows.
    pub fn path_condition_frames(&self) -> &[filament_contract_model::PathConditionFrame] {
        self.package.path_condition_frames()
    }
    /// The exact package bytes that passed strict admission.
    pub fn package_bytes(&self) -> &[u8] {
        &self.package_bytes
    }
    /// The strict identity rows joined to the package.
    pub fn identity_rows(&self) -> &fsl_package::ReadIdentityRows {
        &self.identity_rows
    }
    /// The optional strict equality rows joined to the package.
    pub fn equality_rows(&self) -> Option<&fsl_package::ReadEqualityRows> {
        self.equality_rows.as_ref()
    }
    /// Dependency artifacts admitted with the package.
    pub fn dependencies(&self) -> &[fsl_package::DependencyArtifact] {
        &self.dependencies
    }
    /// The already-admitted model inputs used to read this package.
    pub fn model_packages(&self) -> &fsl_semantics::model::intake::ModelPackageInput {
        &self.package_input
    }
    /// The remaining allowance after strict native joins.
    pub fn native_join_budget(&self) -> &filament_contract_model::NativeJoinBudget {
        &self.native_join_budget
    }
    /// Continue reading package route details against the same post-read
    /// identity/native-join ledger.
    pub fn native_join_budget_mut(&mut self) -> &mut filament_contract_model::NativeJoinBudget {
        &mut self.native_join_budget
    }
    /// The extension definitions admitted for this read.
    pub fn definition_catalog(&self) -> &fsl_semantics::library::bundle::DefinitionCatalog {
        &self.definition_catalog
    }
    /// The admitted package's explicit name.
    pub fn package_name(&self) -> &str {
        &self.package_name
    }
    /// The model source documents bound to the package's selections.
    pub fn models(&self) -> &[GenerateModelSource] {
        &self.models
    }
    /// The admitted document provision.
    pub fn documents(&self) -> &fsl_semantics::model::observation::DocumentProvision {
        &self.documents
    }
    /// The admitted default model subject.
    pub fn subject(&self) -> &fsl_analyze::analyze::document::SubjectSelection {
        &self.subject
    }
    /// The admitted memory selections.
    pub fn memory(&self) -> &[fsl_eval::simulation::protocol::MemorySelection] {
        &self.memory
    }
    /// The resolved analyze limits carried by this request.
    pub fn limits(&self) -> &fsl_analyze::analyze::AnalyzeLimits {
        &self.limits
    }
    /// The optional request deadline.
    pub const fn deadline_ms(&self) -> Option<u64> {
        self.deadline_ms
    }
    /// The caller-supplied invocation identity.
    pub fn invocation(
        &self,
    ) -> Option<&filament_semantic_value::value_path::InvocationDocumentRef> {
        self.invocation.as_ref()
    }
    /// The caller-selected source observation for function-target replay.
    #[implements("FR-620-AC-22")]
    pub fn source_observation(&self) -> Option<&fsl_semantics::model::observation::DocumentRef> {
        self.source_observation.as_ref()
    }
    /// The request's explicit certification policy, if present.
    pub fn certification(&self) -> Option<&fsl_replay::CertificationPolicy> {
        self.certification.as_ref()
    }
    /// The request's protocol observation boundary.
    pub const fn boundary(&self) -> Option<GenerateBoundary> {
        self.boundary
    }
    /// The request's explicitly granted diagnostics.
    pub fn diagnostics(&self) -> Option<&fsl_foundation::budget::RequestDiagnostics> {
        self.diagnostics.as_ref()
    }
    /// The exact identity evidence bytes admitted by the strict reader.
    pub fn identity_bytes(&self) -> &[u8] {
        &self.identity_bytes
    }
    /// The exact optional equality evidence bytes admitted by the strict reader.
    pub fn equality_bytes(&self) -> Option<&[u8]> {
        self.equality_bytes.as_deref()
    }
}

/// The checked package row could not be represented by the supplied route
/// item parts, or the strict package did not contain a referenced node.
#[derive(Debug, thiserror::Error)]
pub enum GeneratePackageItemError {
    /// The strict package carries no unique row for the requested claim name.
    #[error("the requested claim `{claim}` is absent or ambiguous in the strict package")]
    ClaimNameUnresolved {
        /// The claim name that did not resolve uniquely.
        claim: String,
    },
    /// The claim resolves, but the requested capability has no admitted row.
    #[error("the requested claim `{claim}` has no `{kind}` requirement row")]
    ClaimKindUnresolved {
        /// The admitted claim name.
        claim: String,
        /// The requested capability kind without an admitted row.
        kind: String,
    },
    /// No admitted requirement row exists at the requested row index.
    #[error("no admitted package requirement row at index {row_index}")]
    MissingRow {
        /// The absent row's requested index.
        row_index: usize,
    },
    /// A typed row member names no node in the strict admitted package.
    #[error("a requirement row identity is absent from the strict package")]
    NodeNotInPackage,
    /// The package name could not form the structural built-in Boolean key.
    #[error("the package's built-in Boolean key is invalid: {0}")]
    BooleanNodeKey(filament_exact::InvalidNodeKey),
    /// The strict package's hybrid projection did not agree with its admitted shape.
    #[error("the admitted package hybrid view could not be read: {0:?}")]
    HybridRead(fsl_package::HybridReadError),
    /// The strict package's schedulability projection did not agree with its admitted shape.
    #[error("the admitted package schedulability view could not be read: {0:?}")]
    SchedulabilityRead(filament_semantic_value::catalog::InternalFault),
    /// A schedulability requirement row did not resolve to its typed claim root.
    #[error("schedulability requirement row {row_index} has no admitted claim root")]
    SchedulabilityRootMissing {
        /// The requirement row whose schedulability root was absent.
        row_index: usize,
    },
    /// The original native admission refusal, including its original ledger diagnostic.
    #[error("native package projection at row {row_index} ({field}): {failure}")]
    NativeJoin {
        /// The requirement row being projected.
        row_index: usize,
        /// The original reader being invoked.
        field: &'static str,
        /// The unchanged typed owner failure with its original budget attached.
        failure: Box<fsl_package_base::NativeJoinFailure>,
    },
    /// A physical reservation refused by the original composition owner.
    #[error(transparent)]
    CompositionAllocation(fsl_package::CompositionViewRefusal),
    /// A physical reservation refused by the original fairness owner.
    #[error(transparent)]
    FairnessAllocation(Box<fsl_package::BareFairnessRefusal>),
    /// A function claim selects no form: declined as FSpec FR-484 "Claim"
    /// states, never a refusal.
    #[error("function `{function}` is not a form")]
    FunctionNotAForm {
        /// The function the claim names.
        function: String,
    },
    /// A function claim's clause could not be read to classify its extent.
    #[error("the clause of function `{function}` could not be read: {reason}")]
    FunctionClauseUnread {
        /// The function the claim names.
        function: String,
        /// The reader's refusal.
        reason: String,
        /// The supplier's typed cause when the join itself failed. A function
        /// claim has no requirement row index to identify it as a row join.
        #[source]
        native_join: Option<Box<fsl_package_base::NativeJoinFailure>>,
    },
    /// A canonical package reader refused the exact route context.
    #[error("strict package route context at row {row_index} was refused: {field}")]
    RouteContextRefused {
        /// The row whose context could not be read.
        row_index: usize,
        /// The member whose canonical read was refused.
        field: &'static str,
    },
    /// The canonical model-input reader refused the package's admitted model
    /// context needed for this route row.
    #[error("strict package model context at row {row_index} was refused: {reason}")]
    ModelInputRefused {
        /// The row whose model context could not be admitted.
        row_index: usize,
        /// The canonical model reader's refusal reason.
        reason: String,
    },
    /// The strict package row omits a route constraint needed to preserve
    /// source-route candidate computation.
    #[error("strict package row {row_index} does not expose route context `{field}`")]
    RouteContextUnavailable {
        /// The row whose context is incomplete for routing.
        row_index: usize,
        /// The precise required context.
        field: &'static str,
    },
}

impl GeneratePackageItemError {
    #[implements("FR-255-AC-19")]
    fn native_join(
        row_index: usize,
        field: &'static str,
        failure: fsl_package_base::NativeJoinFailure,
        budget: &filament_contract_model::NativeJoinBudget,
    ) -> Self {
        Self::NativeJoin {
            row_index,
            field,
            failure: Box::new(failure.with_budget(budget)),
        }
    }

    #[implements("FR-255-AC-19")]
    fn composition(
        row_index: usize,
        field: &'static str,
        error: fsl_package::CompositionViewRefusal,
        budget: &filament_contract_model::NativeJoinBudget,
    ) -> Self {
        match error {
            fsl_package::CompositionViewRefusal::Native(native) => {
                Self::native_join(row_index, field, native.into(), budget)
            }
            allocation @ fsl_package::CompositionViewRefusal::Allocation => {
                Self::CompositionAllocation(allocation)
            }
            _ => Self::RouteContextRefused { row_index, field },
        }
    }

    #[implements("FR-255-AC-19")]
    fn fairness(
        row_index: usize,
        field: &'static str,
        error: fsl_package::BareFairnessRefusal,
        budget: &filament_contract_model::NativeJoinBudget,
    ) -> Self {
        match error {
            fsl_package::BareFairnessRefusal::Native(native) => {
                Self::native_join(row_index, field, native.into(), budget)
            }
            allocation @ fsl_package::BareFairnessRefusal::Allocation(_) => {
                Self::FairnessAllocation(Box::new(allocation))
            }
            _ => Self::RouteContextRefused { row_index, field },
        }
    }

    /// Preserve an unavailable strict-package route projection as a typed
    /// per-item refusal. The request index, requested capability, target,
    /// and admitted occurrence stay attached to the failure; this method is
    /// therefore called only after the executor has resolved the row's item.
    #[implements("FSpec-FR-834-AC-5")]
    #[implements("FR-255-AC-19")]
    #[implements("FR-287-AC-15")]
    pub fn settlement_for_item(
        &self,
        request_index: usize,
        item: &GenerateRequestItem,
        claim: Option<&GenerateClaimContext>,
    ) -> GenerateSettlement {
        let native_join = match self {
            Self::NativeJoin { failure, .. }
            | Self::FunctionClauseUnread {
                native_join: Some(failure),
                ..
            } => Some(failure.as_ref()),
            _ => None,
        };
        let limit = match self {
            Self::HybridRead(error) => error.limit_exceeded(),
            _ => native_join.and_then(|failure| failure.limit()).cloned(),
        };
        if let Some(limit) = limit {
            let original = super::RunError::new(
                fsl_replay::Operation::Generate,
                super::RunCause::PackageReadLimit {
                    limit: Box::new(limit),
                    pointer: None,
                    message: self.to_string(),
                    plan_request: false,
                },
                crate::Sources::default(),
            )
            .outcome_document();
            return match GenerateSettlement::from_diagnostics(
                GenerateTerminal::Incomplete,
                original.diagnostics().to_vec(),
            ) {
                Ok(settlement) => settlement,
                Err(_) => {
                    internal_invariant_settlement("the native limit owner returned no diagnostic")
                }
            };
        }
        let allocation = matches!(
            self,
            Self::CompositionAllocation(_) | Self::FairnessAllocation(_)
        ) || matches!(
            native_join.map(fsl_package_base::NativeJoinFailure::native),
            Some(fsl_package_base::NativeJoinCause::SourceEnum(
                fsl_package_base::SourceEnumCatalogError::Allocation,
            ))
        );
        if allocation {
            // These existing owners retain no requested-byte amount. Keep
            // their typed refusal and resource class without inventing the
            // native-allocation payload's requested field or cause.
            return GenerateSettlement::from_diagnostic(
                GenerateTerminal::Incomplete,
                fsl_replay::outcome::OutcomeDiagnostic::new(
                    None,
                    fsl_foundation::Code::ResourceExhausted.as_str(),
                    None,
                    self.to_string(),
                ),
            );
        }
        let (code, cause, message, mut detail) = match self {
            Self::ClaimNameUnresolved { claim } | Self::ClaimKindUnresolved { claim, .. } => (
                "invalid-request",
                "invalid-request",
                "the requested claim is absent or ambiguous in the admitted package",
                serde_json::Map::from_iter([("claim".to_owned(), json!(claim))]),
            ),
            Self::RouteContextUnavailable { row_index, field }
            | Self::RouteContextRefused { row_index, field }
            | Self::NativeJoin {
                row_index, field, ..
            } => (
                "unsupported_projection",
                "unsupported-requested-capability",
                "the admitted package does not expose route context required by this request",
                serde_json::Map::from_iter([
                    ("row_index".to_owned(), json!(row_index)),
                    ("field".to_owned(), json!(field)),
                ]),
            ),
            Self::FunctionNotAForm { function } => (
                "unsupported_projection",
                "unsupported-requested-capability",
                "the requested function is not a form",
                serde_json::Map::from_iter([("function".to_owned(), json!(function))]),
            ),
            Self::FunctionClauseUnread {
                function, reason, ..
            } => (
                "unsupported_projection",
                "unsupported-requested-capability",
                "the clause of the requested function is not readable from the admitted package",
                serde_json::Map::from_iter([
                    ("function".to_owned(), json!(function)),
                    ("reason".to_owned(), json!(reason)),
                ]),
            ),
            Self::ModelInputRefused { row_index, reason } => (
                "unsupported_projection",
                "unsupported-requested-capability",
                "the admitted package model context is not readable for this request",
                serde_json::Map::from_iter([
                    ("row_index".to_owned(), json!(row_index)),
                    ("reason".to_owned(), json!(reason)),
                ]),
            ),
            error => (
                "runtime_invariant",
                "established-invariant-broken",
                "an admitted package route invariant could not be read",
                serde_json::Map::from_iter([("reason".to_owned(), json!(error.to_string()))]),
            ),
        };
        detail.insert("request_index".to_owned(), json!(request_index));
        detail.insert("claim".to_owned(), json!(item.claim));
        detail.insert("kind".to_owned(), json!(item.kind));
        detail.insert("target".to_owned(), json!(item.target.as_str()));
        detail.insert(
            "locus".to_owned(),
            json!(format!("/request/items/{request_index}/claim")),
        );
        if let Some(claim) = claim {
            detail.insert(
                "claim_occurrence".to_owned(),
                json!({
                    "node": claim.occurrence().node().to_string(),
                    "role": claim.occurrence().origin().role().as_str(),
                    "ordinal": claim.occurrence().origin().ordinal(),
                }),
            );
        }
        if let Self::ClaimKindUnresolved { kind, .. } = self {
            detail.insert("admitted_kind".to_owned(), json!(kind));
        }
        let terminal = if matches!(
            self,
            Self::ClaimNameUnresolved { .. } | Self::ClaimKindUnresolved { .. }
        ) {
            GenerateTerminal::InvalidRequest
        } else if matches!(self, Self::FunctionNotAForm { .. }) {
            GenerateTerminal::Unsupported
        } else {
            GenerateTerminal::Refusal
        };
        GenerateSettlement::from_disposition_diagnostic(
            terminal,
            GenerateDispositionDiagnostic::new(
                fsl_replay::outcome::OutcomeDiagnostic::new(Some(cause), code, None, message)
                    .with_details(Some(detail)),
            ),
        )
    }
}

#[implements("FR-280-AC-12")]
fn capability_from_row(
    kind: filament_contract_model::CapabilityKind,
) -> filament_checked::model::capability::Capability {
    use filament_checked::model::capability::Capability as C;
    use filament_contract_model::CapabilityKind as K;
    match kind {
        K::ValueValidity => C::ValueValidity,
        K::OperationContract => C::OperationContract,
        K::FiniteReplay => C::FiniteReplay,
        K::TemporalSatisfaction => C::TemporalSatisfaction,
        K::GlobalConformance => C::GlobalConformance,
        K::Monitorability => C::Monitorability,
        K::LocalProjection => C::LocalProjection,
        K::Refinement => C::Refinement,
        K::Realizability => C::Realizability,
        K::Composition => C::Composition,
        K::ProbabilisticSatisfaction => C::ProbabilisticSatisfaction,
        K::Schedulability => C::Schedulability,
    }
}

#[implements("FR-280-AC-12")]
fn domain_kind_from_row(
    kind: filament_contract_model::DomainKind,
) -> fsl_foundation::bound::DomainKind {
    use filament_contract_model::DomainKind as K;
    use fsl_foundation::bound::DomainKind as D;
    match kind {
        K::Collection => D::Collection,
        K::Population => D::Population,
        K::Integer => D::Integer,
        K::Recursive => D::Recursive,
        K::Quantity => D::Quantity,
        K::Loop => D::Loop,
        K::InfiniteTrace => D::InfiniteTrace,
    }
}

/// How a request claim reaches the driver's FR-290 item: by one requirement
/// row, or, for a pure function, by the clause its name denotes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ClaimRoute {
    /// The one requirement row of the claim and kind.
    Row(usize),
    /// A pure function named by a `value-validity` item: it has no row
    /// (FSpec FR-484 "Claim"); the claim is what analyze's resolver reads.
    FunctionClause(fsl_analyze::analyze::document::ValueClaim),
}

enum Resolved {
    Tables(fsl_package::ClaimOccurrence),
    Function(fsl_analyze::analyze::document::ValueClaim),
}

/// Why a resolved function claim cannot be handed to a generator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum UnsupportedClaimReason {
    /// The function is not `Boolean`-result: not a form (FSpec FR-484).
    NotAForm,
    /// A `Boolean` function whose body carries no clause occurrence.
    NoClauseOccurrence,
}

/// A function claim that resolves but is no form, settled `unsupported`
/// after FR-290 selects a backend (FSpec FR-834 "Capability and target selection").
#[derive(Clone, Debug)]
struct UnsupportedClaim {
    reason: UnsupportedClaimReason,
    function: String,
    declaration: semantic_value::provenance::OccurrenceKey,
}

impl UnsupportedClaim {
    #[implements("FSpec-FR-834-AC-24")]
    #[implements("FSpec-FR-834-AC-25")]
    fn settlement(
        &self,
        request_index: usize,
        item: &GenerateRequestItem,
        backend: &str,
    ) -> GenerateSettlement {
        let message = match self.reason {
            UnsupportedClaimReason::NotAForm => {
                "the requested function is not a Boolean-result form, so no generator emits for it"
            }
            UnsupportedClaimReason::NoClauseOccurrence => {
                "the requested Boolean function has no claim occurrence to generate for"
            }
        };
        let detail = serde_json::Map::from_iter([
            ("request_index".to_owned(), json!(request_index)),
            ("claim".to_owned(), json!(item.claim)),
            ("function".to_owned(), json!(self.function)),
            ("kind".to_owned(), json!(item.kind)),
            ("backend".to_owned(), json!(backend)),
            ("target".to_owned(), json!(item.target.as_str())),
            (
                "locus".to_owned(),
                json!(format!("/request/items/{request_index}/claim")),
            ),
            (
                "claim_occurrence".to_owned(),
                json!({
                    "node": self.declaration.node().to_string(),
                    "role": self.declaration.origin().role().as_str(),
                    "ordinal": self.declaration.origin().ordinal(),
                }),
            ),
        ]);
        GenerateSettlement::from_diagnostic(
            GenerateTerminal::Unsupported,
            fsl_replay::outcome::OutcomeDiagnostic::new(
                Some("unsupported-requested-capability"),
                "unsupported_projection",
                None,
                message,
            )
            .with_details(Some(detail)),
        )
    }
}

/// Read-only typed requirement projection over a strictly admitted package.
/// It does not select candidates or interpret request ordering; those remain
/// the driver's FR-290 responsibilities.
pub struct GeneratePackageRequirementRows<'a> {
    package: &'a filament_contract_model::CheckedPackageV2,
    rows: &'a [filament_contract_model::RequirementItemRow],
    identity_rows: Option<&'a fsl_package::ReadIdentityRows>,
    equality_rows: Option<&'a fsl_package::ReadEqualityRows>,
}

/// Borrowed request context and ledgers for one package-row projection.
pub struct GenerateRouteInputs<'a, 'model> {
    /// The admitted run-wide model or protocol subject.
    pub subject: &'a fsl_analyze::analyze::document::SubjectSelection,
    /// Original admitted model inputs, when the requirement needs them.
    pub model_input: Option<&'a fsl_eval::simulation::model::PackageModelInput<'model>>,
    /// The original admitted hybrid view, when available.
    pub hybrid_read: Option<&'a fsl_package::HybridRead>,
    /// The existing charged package-admission ledger.
    pub native_join_budget: &'a mut filament_contract_model::NativeJoinBudget,
    /// The caller's hybrid preparation work bound.
    pub hybrid_work_limit: u64,
}

impl<'a> GeneratePackageRequirementRows<'a> {
    /// Build the same typed row view over any checked package returned by
    /// FSL's strict V2 reader, including a source route's own strict read.
    pub fn new(package: &'a filament_contract_model::CheckedPackageV2) -> Self {
        Self {
            package,
            rows: package.requirement_items(),
            identity_rows: None,
            equality_rows: None,
        }
    }

    /// Build a strict package route view with the exact handoff identity and
    /// equality supplies needed by package hyper readers.
    pub fn with_supply(
        package: &'a filament_contract_model::CheckedPackageV2,
        identity_rows: &'a fsl_package::ReadIdentityRows,
        equality_rows: Option<&'a fsl_package::ReadEqualityRows>,
    ) -> Self {
        Self {
            package,
            rows: package.requirement_items(),
            identity_rows: Some(identity_rows),
            equality_rows,
        }
    }

    /// Whether the selected strict package row needs model admission for its
    /// canonical route context.
    pub fn requires_model_input(&self, row_index: usize) -> Result<bool, GeneratePackageItemError> {
        let row = self
            .rows
            .get(row_index)
            .ok_or(GeneratePackageItemError::MissingRow { row_index })?;
        let kind = capability_from_row(row.kind);
        Ok(matches!(
            kind,
            filament_checked::model::capability::Capability::Refinement
                | filament_checked::model::capability::Capability::Realizability
        ) || (kind == filament_checked::model::capability::Capability::OperationContract
            && matches!(
                row.record.as_ref(),
                Some(filament_contract_model::RequirementRecord::OperationContract(record))
                    if !record.invariant
            ))
            || (kind == filament_checked::model::capability::Capability::TemporalSatisfaction
                && matches!(
                    self.package.term(&row.claim),
                    Some(filament_contract_model::CheckedTerm::Refinement { .. })
                )))
    }

    /// Whether deriving this row's temporal candidate constraints needs the
    /// package-wide hybrid model view. The lifecycle caches that view so the
    /// configured read-work limit is charged once per admitted package.
    pub fn requires_hybrid_read(&self, row_index: usize) -> Result<bool, GeneratePackageItemError> {
        let row = self
            .rows
            .get(row_index)
            .ok_or(GeneratePackageItemError::MissingRow { row_index })?;
        Ok(capability_from_row(row.kind)
            == filament_checked::model::capability::Capability::TemporalSatisfaction
            && !matches!(
                self.package.term(&row.claim),
                Some(filament_contract_model::CheckedTerm::Refinement { .. })
            )
            && !self.is_hyper_claim(&row.claim)
            && self
                .package
                .node_kinds()
                .iter()
                .any(|kind| matches!(kind, filament_contract_model::CheckedNodeKind::Hybrid(_))))
    }

    /// Resolve a request claim against the exact strict package read used by
    /// preparation. The returned context cannot be constructed from a caller
    /// string or a driver-selected backend. A name of the clause and claim
    /// tables only: a function is reached through [`Self::claim_route`],
    /// which takes the kind.
    #[implements("FSpec-FR-834-AC-5")]
    pub fn claim_context(
        &self,
        name: &str,
    ) -> Result<GenerateClaimContext, GeneratePackageItemError> {
        let Some(Resolved::Tables(claim)) = self.resolve_claim(name, None) else {
            return Err(GeneratePackageItemError::ClaimNameUnresolved {
                claim: name.to_owned(),
            });
        };
        self.context_of_occurrence(&claim)
    }

    fn context_of_occurrence(
        &self,
        claim: &fsl_package::ClaimOccurrence,
    ) -> Result<GenerateClaimContext, GeneratePackageItemError> {
        let node = fsl_package::BarePackage::new(self.package)
            .node_key(&claim.declaration)
            .ok_or(GeneratePackageItemError::NodeNotInPackage)?;
        Ok(GenerateClaimContext::from_occurrence(
            semantic_value::provenance::OccurrenceKey::new(
                node,
                filament_exact::Origin::new(
                    filament_exact::Role::new(claim.occurrence.role.as_wire()),
                    claim.occurrence.ordinal,
                ),
            ),
        ))
    }

    /// All rows in the admitted package's original order, paired with their
    /// stable row index.
    pub fn rows(
        &self,
    ) -> impl ExactSizeIterator<Item = (usize, &'a filament_contract_model::RequirementItemRow)> + '_
    {
        self.rows.iter().enumerate()
    }

    /// The one resolution of a request claim name (FSL FR-940 "Claim names";
    /// FSpec FR-484 "Claim"): the clause and claim tables first, through
    /// `AnalysisView::claim_name`; then, for a `value-validity` item only,
    /// the pure function the name selects, through the same
    /// `fsl_analyze::package_value_claim` analyze's resolver reads.
    fn resolve_claim(
        &self,
        name: &str,
        kind: Option<filament_checked::model::capability::Capability>,
    ) -> Option<Resolved> {
        use fsl_package::AnalysisView;
        let view = fsl_package::BarePackage::new(self.package);
        if let Some(claim) = view.claim_name(name) {
            return Some(Resolved::Tables(claim));
        }
        (kind == Some(filament_checked::model::capability::Capability::ValueValidity))
            .then(|| fsl_analyze::analyze::document::package_value_claim(&view, name, None))
            .flatten()
            .map(Resolved::Function)
    }

    /// Resolve one checked-package claim name using FSL's sealed package
    /// view. The returned node and occurrence can be matched against rows
    /// without interpreting a wire name in the caller.
    pub fn claim_occurrence(&self, name: &str) -> Option<fsl_package::ClaimOccurrence> {
        match self.resolve_claim(name, None)? {
            Resolved::Tables(claim) => Some(claim),
            Resolved::Function(_) => None,
        }
    }

    /// Locate a row that is exactly the occurrence selected by the package's
    /// claim-name resolver. A claim with multiple capability rows is
    /// intentionally ambiguous here; callers must select the row kind too.
    /// `None` for a function claim, which has no row ([`Self::claim_route`]).
    pub fn row_index_for_claim(
        &self,
        name: &str,
        kind: filament_checked::model::capability::Capability,
    ) -> Option<usize> {
        match self.claim_route(name, kind) {
            Ok(ClaimRoute::Row(index)) => Some(index),
            _ => None,
        }
    }

    /// Resolve a request claim to the route the driver derives its item
    /// from: the one requirement row of a table name and kind, or, for a
    /// `value-validity` item naming a pure function, the function's clause
    /// (FSpec FR-484 "Claim": a function has no requirement row of its own).
    ///
    /// # Errors
    ///
    /// [`GeneratePackageItemError::ClaimNameUnresolved`] when no declaration
    /// carries the name, or no single row has the kind.
    #[implements("FSpec-FR-834-AC-23")]
    pub fn claim_route(
        &self,
        name: &str,
        kind: filament_checked::model::capability::Capability,
    ) -> Result<ClaimRoute, GeneratePackageItemError> {
        let unresolved = || GeneratePackageItemError::ClaimNameUnresolved {
            claim: name.to_owned(),
        };
        match self
            .resolve_claim(name, Some(kind))
            .ok_or_else(unresolved)?
        {
            Resolved::Function(claim) => Ok(ClaimRoute::FunctionClause(claim)),
            Resolved::Tables(claim) => {
                let mut found = self.rows.iter().enumerate().filter_map(|(index, row)| {
                    (row.claim == claim.declaration
                        && row.occurrence == claim.occurrence
                        && capability_from_row(row.kind) == kind)
                        .then_some(index)
                });
                let first = found.next().ok_or_else(unresolved)?;
                if found.next().is_some() {
                    return Err(unresolved());
                }
                Ok(ClaimRoute::Row(first))
            }
        }
    }

    /// The claim of a request item for the lifecycle: the table occurrence,
    /// or the occurrence a function name denotes, and whether that function
    /// is a form the generator can be asked about.
    fn claim_target(
        &self,
        name: &str,
        kind: filament_checked::model::capability::Capability,
    ) -> Result<(GenerateClaimContext, Option<UnsupportedClaim>), GeneratePackageItemError> {
        let Some(resolved) = self.resolve_claim(name, Some(kind)) else {
            return Err(GeneratePackageItemError::ClaimNameUnresolved {
                claim: name.to_owned(),
            });
        };
        match resolved {
            Resolved::Tables(claim) => Ok((self.context_of_occurrence(&claim)?, None)),
            Resolved::Function(claim) => {
                let occurrence = self.function_claim_occurrence(&claim)?;
                let unsupported = match &claim {
                    fsl_analyze::analyze::document::ValueClaim::Clause { .. } => None,
                    fsl_analyze::analyze::document::ValueClaim::NotAForm { function, .. } => {
                        Some(UnsupportedClaim {
                            reason: UnsupportedClaimReason::NotAForm,
                            function: function.name.clone(),
                            declaration: occurrence.clone(),
                        })
                    }
                    fsl_analyze::analyze::document::ValueClaim::Pending { function } => {
                        Some(UnsupportedClaim {
                            reason: UnsupportedClaimReason::NoClauseOccurrence,
                            function: function.name.clone(),
                            declaration: occurrence.clone(),
                        })
                    }
                };
                Ok((
                    GenerateClaimContext::from_occurrence(occurrence),
                    unsupported,
                ))
            }
        }
    }

    /// The occurrence a function claim is carried at: the clause for a form,
    /// the function's `declaration` otherwise.
    fn function_claim_occurrence(
        &self,
        claim: &fsl_analyze::analyze::document::ValueClaim,
    ) -> Result<semantic_value::provenance::OccurrenceKey, GeneratePackageItemError> {
        use fsl_analyze::analyze::document::ValueClaim;
        match claim {
            ValueClaim::Clause { claim, .. } | ValueClaim::NotAForm { claim, .. } => {
                Ok(claim.clone())
            }
            ValueClaim::Pending { function } => {
                let node = fsl_package::BarePackage::new(self.package)
                    .node_key(&function.node)
                    .ok_or(GeneratePackageItemError::NodeNotInPackage)?;
                Ok(semantic_value::provenance::OccurrenceKey::new(
                    node,
                    filament_exact::Origin::new(
                        filament_exact::Role::new("declaration"),
                        function.declaration.ordinal,
                    ),
                ))
            }
        }
    }

    /// The extent of a function claim, from the parameter domains of the
    /// function's clause as analyze reads them (`ValueTarget::select_package`
    /// over the identity-supplied package), so an unbounded-parameter
    /// function is `unbounded` here as it is there and FR-290 selects over
    /// that extent. A claim that is no form has no clause to classify and is
    /// `bounded`; the lifecycle settles it `unsupported` after selection.
    ///
    /// # Errors
    ///
    /// [`GeneratePackageItemError::FunctionClauseUnread`] when the identity
    /// supply or the function's projection is refused: the extent is never
    /// guessed.
    #[implements("FR-255-AC-19")]
    fn function_clause_extent(
        &self,
        claim: &fsl_analyze::analyze::document::ValueClaim,
        native_join_budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<fsl_semantics::family::ClaimExtent, GeneratePackageItemError> {
        use fsl_analyze::analyze::document::ValueClaim;
        let ValueClaim::Clause {
            function, claim, ..
        } = claim
        else {
            return Ok(fsl_semantics::family::ClaimExtent::Bounded);
        };
        let unread = |reason: String| GeneratePackageItemError::FunctionClauseUnread {
            function: function.name.clone(),
            reason,
            native_join: None,
        };
        let identities = self
            .identity_rows
            .ok_or_else(|| unread("no admitted identity rows".to_owned()))?;
        let bare = fsl_package::BarePackage::new(self.package)
            .with_supply(
                fsl_package::BareSupply {
                    identities,
                    equality: self.equality_rows,
                },
                native_join_budget,
            )
            .map_err(|failure| GeneratePackageItemError::FunctionClauseUnread {
                function: function.name.clone(),
                reason: failure.to_string(),
                native_join: Some(Box::new(failure)),
            })?;
        match fsl_analyze::analyze::document::clause_target(&bare, function, claim) {
            fsl_analyze::analyze::document::ClauseTarget::Target(target) => Ok(target
                .clause_extent()
                .cloned()
                .unwrap_or(fsl_semantics::family::ClaimExtent::Bounded)),
            fsl_analyze::analyze::document::ClauseTarget::NotAForm => {
                Err(GeneratePackageItemError::FunctionNotAForm {
                    function: function.name.clone(),
                })
            }
            fsl_analyze::analyze::document::ClauseTarget::Unread(_refusal) => Err(unread(
                "the selected function claim is not a package form yet".to_owned(),
            )),
        }
    }

    /// The route context and item parts of a function claim, from the same
    /// [`fsl_analyze::analyze::document::ValueClaim`] analyze's resolver
    /// builds its claim item from: kind `value-validity`, the claim's
    /// occurrence, the extent its parameters classify to and no form. A claim that is not a form
    /// carries its declaration occurrence; the lifecycle settles it
    /// `unsupported` once FR-290 has selected a backend.
    ///
    /// # Errors
    ///
    /// [`GeneratePackageItemError::NodeNotInPackage`] for a node the package lacks.
    #[implements("FSpec-FR-834-AC-23")]
    pub fn function_clause_context(
        &self,
        claim: &fsl_analyze::analyze::document::ValueClaim,
        request_index: usize,
        subject: &fsl_analyze::analyze::document::SubjectSelection,
        native_join_budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<
        (
            fsl_semantics::family::Requirements,
            Option<fsl_route::EvidenceKind>,
            fsl_route::request::RequirementItemParts,
        ),
        GeneratePackageItemError,
    > {
        use fsl_analyze::analyze::document::ValueClaim;
        let occurrence = self.function_claim_occurrence(claim)?;
        let claim_extent = self.function_clause_extent(claim, native_join_budget)?;
        let extent = fsl_route::request::ExtentClassification::of(&claim_extent);
        let unbounded: Vec<_> = match &claim_extent {
            fsl_semantics::family::ClaimExtent::Bounded => Vec::new(),
            fsl_semantics::family::ClaimExtent::Unbounded(domains) => domains
                .iter()
                .map(|(key, kind)| (key.clone(), kind))
                .collect(),
        };
        let kind = filament_checked::model::capability::Capability::ValueValidity;
        let mut requirements = fsl_semantics::family::Requirements::new(kind, claim_extent);
        if subject_is_model(subject) {
            requirements = requirements.over_model_subject();
        }
        let result_bound = match claim {
            ValueClaim::Clause {
                semantic_type: Some(semantic_type),
                ..
            } => semantic_type.clone(),
            _ => occurrence.node().clone(),
        };
        let parts = fsl_route::request::RequirementItemParts {
            index: fsl_foundation::RequestIndex::new(request_index),
            occurrence,
            kind,
            hybrid_dynamics: requirements.hybrid_dynamics(),
            task_product: requirements.task_product(),
            extent,
            unbounded,
            proof_bounds: Vec::new(),
            subject_proof_bounds: Vec::new(),
            model_subject: requirements.model_subject(),
            result_bound,
            conversion_context: None,
            path_condition: Vec::new(),
            unsupported: requirements.unsupported().cloned(),
            evidence: None,
            options: std::collections::BTreeMap::new(),
        };
        Ok((requirements, None, parts))
    }

    /// Derive the owned FSL candidate constraints and typed route item parts
    /// together, consuming the same admitted package views and native ledger.
    #[implements("FR-280-AC-12")]
    pub fn route_context(
        &self,
        row_index: usize,
        request_index: usize,
        inputs: GenerateRouteInputs<'_, '_>,
    ) -> Result<
        (
            fsl_semantics::family::Requirements,
            Option<fsl_route::EvidenceKind>,
            fsl_route::request::RequirementItemParts,
        ),
        GeneratePackageItemError,
    > {
        let GenerateRouteInputs {
            subject,
            model_input,
            hybrid_read,
            native_join_budget,
            hybrid_work_limit,
        } = inputs;
        let row = self
            .rows
            .get(row_index)
            .ok_or(GeneratePackageItemError::MissingRow { row_index })?;
        let view = fsl_package::BarePackage::new(self.package);
        let claim = view
            .node_key(&row.claim)
            .ok_or(GeneratePackageItemError::NodeNotInPackage)?;
        let occurrence = semantic_value::provenance::OccurrenceKey::new(
            claim.clone(),
            filament_exact::Origin::new(
                filament_exact::Role::new(row.occurrence.role.as_wire()),
                row.occurrence.ordinal,
            ),
        );
        let route = self.candidate_context(
            row_index,
            subject,
            model_input,
            hybrid_read,
            native_join_budget,
            hybrid_work_limit,
        )?;
        let requirements = route.requirements().clone();
        let kind = requirements.kind();
        let (extent, unbounded) = match &row.extent {
            filament_contract_model::RequirementExtent::Bounded => (
                fsl_route::request::ExtentClassification::Bounded,
                Vec::new(),
            ),
            filament_contract_model::RequirementExtent::Unbounded(domains) => {
                let converted_domains = domains
                    .iter()
                    .map(|(domain, kind)| {
                        let domain = match domain {
                            filament_contract_model::DomainKey::Node { node, path } => {
                                semantic_value::bound::DomainKey::Node {
                                    node: view
                                        .node_key(node)
                                        .ok_or(GeneratePackageItemError::NodeNotInPackage)?,
                                    path: path.clone(),
                                }
                            }
                            filament_contract_model::DomainKey::Population {
                                member_type,
                                ordinal,
                            } => semantic_value::bound::DomainKey::Population {
                                member_type: view
                                    .node_key(member_type)
                                    .ok_or(GeneratePackageItemError::NodeNotInPackage)?,
                                ordinal: *ordinal,
                            },
                        };
                        Ok((domain, domain_kind_from_row(*kind)))
                    })
                    .collect::<Result<Vec<_>, GeneratePackageItemError>>()?;
                let claim_extent = fsl_semantics::family::ClaimExtent::from_domains(
                    converted_domains.iter().cloned().collect(),
                );
                (
                    fsl_route::request::ExtentClassification::of(&claim_extent),
                    converted_domains,
                )
            }
        };
        let (result_bound, conversion_context, path_condition) = match &row.record {
            Some(filament_contract_model::RequirementRecord::ValueValidity(record)) => {
                let result_bound = view
                    .node_key(&record.result_bound)
                    .ok_or(GeneratePackageItemError::NodeNotInPackage)?;
                let conversion_context = record
                    .conversion
                    .as_ref()
                    .map(|(node, ordinal)| {
                        let key = view
                            .node_key(node)
                            .ok_or(GeneratePackageItemError::NodeNotInPackage)?;
                        Ok(semantic_value::provenance::OccurrenceKey::new(
                            key,
                            filament_exact::Origin::new(
                                filament_exact::Role::new("expression"),
                                *ordinal,
                            ),
                        ))
                    })
                    .transpose()?;
                let path_condition = self
                    .package
                    .path_condition(record)
                    .iter()
                    .map(|guard| {
                        let key = view
                            .node_key(guard.guard)
                            .ok_or(GeneratePackageItemError::NodeNotInPackage)?;
                        Ok(fsl_semantics::check::PathGuard::new(
                            semantic_value::provenance::OccurrenceKey::new(
                                key,
                                filament_exact::Origin::new(
                                    filament_exact::Role::new("expression"),
                                    guard.occurrence,
                                ),
                            ),
                            guard.holds,
                        ))
                    })
                    .collect::<Result<Vec<_>, GeneratePackageItemError>>()?;
                (result_bound, conversion_context, path_condition)
            }
            Some(filament_contract_model::RequirementRecord::OperationContract(record)) => {
                let result_bound = view
                    .node_key(&record.result_bound)
                    .ok_or(GeneratePackageItemError::NodeNotInPackage)?;
                (result_bound, None, Vec::new())
            }
            None if kind == filament_checked::model::capability::Capability::Composition => {
                (claim.clone(), None, Vec::new())
            }
            None => (
                fsl_semantics::check::builtin_boolean_type_key(self.package.name())
                    .map_err(GeneratePackageItemError::BooleanNodeKey)?,
                None,
                Vec::new(),
            ),
        };
        let parts = fsl_route::request::RequirementItemParts {
            index: fsl_foundation::RequestIndex::new(request_index),
            occurrence,
            kind,
            hybrid_dynamics: requirements.hybrid_dynamics(),
            task_product: requirements.task_product(),
            extent,
            unbounded,
            proof_bounds: Vec::new(),
            subject_proof_bounds: Vec::new(),
            model_subject: requirements.model_subject(),
            result_bound,
            conversion_context,
            path_condition,
            unsupported: requirements.unsupported().cloned(),
            evidence: route.evidence(),
            options: std::collections::BTreeMap::new(),
        };
        Ok((requirements, route.evidence(), parts))
    }

    /// Candidate constraints canonically recoverable from the strict row and
    /// package views. No registry filtering is performed here.
    #[implements("FR-280-AC-12")]
    pub fn candidate_context(
        &self,
        row_index: usize,
        subject: &fsl_analyze::analyze::document::SubjectSelection,
        model_input: Option<&fsl_eval::simulation::model::PackageModelInput<'_>>,
        hybrid_read: Option<&fsl_package::HybridRead>,
        native_join_budget: &mut filament_contract_model::NativeJoinBudget,
        _hybrid_work_limit: u64,
    ) -> Result<GeneratePackageCandidateContext, GeneratePackageItemError> {
        let row = self
            .rows
            .get(row_index)
            .ok_or(GeneratePackageItemError::MissingRow { row_index })?;
        let kind = capability_from_row(row.kind);
        let extent = self.claim_extent(row_index)?;
        let mut requirements = fsl_semantics::family::Requirements::new(kind, extent);
        if subject_is_model(subject) {
            requirements = requirements.over_model_subject();
        }
        if let Some(filament_contract_model::RequirementRecord::OperationContract(record)) =
            row.record.as_ref()
        {
            if record.invariant {
                requirements = requirements.of_invariant_clause();
            } else if kind == filament_checked::model::capability::Capability::OperationContract {
                let owner =
                    model_input.ok_or(GeneratePackageItemError::RouteContextUnavailable {
                        row_index,
                        field: "admitted package model input for operation-contract selection",
                    })?;
                let occurrence = self.claim_context_for_row(row_index)?.occurrence().clone();
                match fsl_analyze::contract_check::select_package_contract(owner, &occurrence) {
                    Ok(claim) if claim.bound() => {}
                    Ok(_) | Err(fsl_replay::contract_check::ContractSelection::Unbound(_)) => {
                        return Err(GeneratePackageItemError::RouteContextUnavailable {
                            row_index,
                            field: "unbound operation-contract items are not generated",
                        });
                    }
                    Err(_) => {
                        return Err(GeneratePackageItemError::RouteContextRefused {
                            row_index,
                            field: "operation-contract selection",
                        });
                    }
                }
            }
        } else if kind == filament_checked::model::capability::Capability::OperationContract {
            return Err(GeneratePackageItemError::RouteContextUnavailable {
                row_index,
                field: "operation-contract invariant marker",
            });
        }
        if kind == filament_checked::model::capability::Capability::Schedulability {
            let roots = fsl_package::schedulability_roots(self.package)
                .map_err(GeneratePackageItemError::SchedulabilityRead)?;
            let occurrence = self.claim_context_for_row(row_index)?;
            let root = roots
                .into_iter()
                .find(|root| root.occurrence() == occurrence.occurrence())
                .ok_or(GeneratePackageItemError::SchedulabilityRootMissing { row_index })?;
            if root.claim().kind()
                == filament_contract_model::CheckedSchedulabilityKind::Schedulable
                && root.claim().release_bindings().next().is_some()
            {
                requirements = requirements.for_task_product();
            }
        }
        let mut evidence = None;
        if kind == filament_checked::model::capability::Capability::ProbabilisticSatisfaction {
            let claim = self
                .package
                .probabilistic_claims()
                .iter()
                .find(|claim| claim.node == row.claim)
                .ok_or(GeneratePackageItemError::RouteContextUnavailable {
                    row_index,
                    field: "probabilistic claim evidence form",
                })?;
            let exact_only = matches!(
                claim.form,
                filament_contract_model::ProbabilisticClaimForm::Reach { .. }
                    | filament_contract_model::ProbabilisticClaimForm::ExpectedReward { .. }
                    | filament_contract_model::ProbabilisticClaimForm::ExpectedElapsed { .. }
            ) || matches!(
                claim.scheduler,
                filament_contract_model::ProbabilisticScheduler::Every(_)
            ) || claim.confidence.is_none();
            let selected = if exact_only {
                fsl_route::EvidenceKind::Exact
            } else {
                fsl_route::EvidenceKind::Statistical
            };
            requirements = requirements.with_evidence(match selected {
                fsl_route::EvidenceKind::Exact => fsl_semantics::family::ClaimEvidence::Exact,
                fsl_route::EvidenceKind::Statistical => {
                    fsl_semantics::family::ClaimEvidence::Statistical
                }
            });
            evidence = Some(selected);
            if let filament_contract_model::ProbabilisticScheduler::Every(fairness) =
                &claim.scheduler
            {
                let kinds = fairness.iter().map(|member| match member.kind {
                    filament_contract_model::CheckedFairnessKind::Weak => {
                        filament_semantic_value::fairness::FairnessKind::Weak
                    }
                    filament_contract_model::CheckedFairnessKind::Strong => {
                        filament_semantic_value::fairness::FairnessKind::Strong
                    }
                });
                requirements = requirements.with_fairness(kinds);
            }
        }
        let refinement_form = matches!(
            self.package.term(&row.claim),
            Some(filament_contract_model::CheckedTerm::Refinement { .. })
        );
        if kind == filament_checked::model::capability::Capability::TemporalSatisfaction
            && !refinement_form
        {
            if self.is_hyper_claim(&row.claim) {
                let identities = self.identity_rows.ok_or(
                    GeneratePackageItemError::RouteContextUnavailable {
                        row_index,
                        field: "admitted identity rows for hyper claim classification",
                    },
                )?;
                let bare = fsl_package::BarePackage::new(self.package)
                    .with_supply(
                        fsl_package::BareSupply {
                            identities,
                            equality: self.equality_rows,
                        },
                        native_join_budget,
                    )
                    .map_err(|failure| {
                        GeneratePackageItemError::native_join(
                            row_index,
                            "hyper claim identity supply",
                            failure,
                            native_join_budget,
                        )
                    })?;
                let claim = self.claim_context_for_row(row_index)?;
                let reason = bare
                    .hyper_clause_hp4_reason(claim.occurrence())
                    .map_err(|_| GeneratePackageItemError::RouteContextRefused {
                        row_index,
                        field: "hyper claim form",
                    })?;
                if let Some(reason) = reason {
                    requirements = fsl_semantics::family::Requirements::hyper_form(
                        self.claim_extent(row_index)?,
                        &filament_checked::model::hyper::HyperForm::Other { reason },
                    );
                }
            } else {
                let (hybrid, timed, fairness) =
                    self.temporal_profile_context(row_index, native_join_budget, hybrid_read)?;
                if hybrid {
                    requirements = requirements.with_hybrid_dynamics();
                }
                if timed {
                    requirements = requirements.over_timed();
                }
                requirements = requirements
                    .with_fairness(fairness.into_iter().map(|constraint| constraint.kind()));
            }
        }
        if matches!(
            kind,
            filament_checked::model::capability::Capability::Refinement
                | filament_checked::model::capability::Capability::Realizability
                | filament_checked::model::capability::Capability::Composition
        ) || refinement_form
        {
            self.add_model_candidate_context(
                row_index,
                kind,
                model_input,
                native_join_budget,
                &mut requirements,
            )?;
        }
        Ok(GeneratePackageCandidateContext {
            requirements,
            evidence,
        })
    }

    #[implements("FR-280-AC-12")]
    fn claim_extent(
        &self,
        row_index: usize,
    ) -> Result<fsl_semantics::family::ClaimExtent, GeneratePackageItemError> {
        let row = self
            .rows
            .get(row_index)
            .ok_or(GeneratePackageItemError::MissingRow { row_index })?;
        let view = fsl_package::BarePackage::new(self.package);
        match &row.extent {
            filament_contract_model::RequirementExtent::Bounded => {
                Ok(fsl_semantics::family::ClaimExtent::Bounded)
            }
            filament_contract_model::RequirementExtent::Unbounded(domains) => {
                let converted = domains
                    .iter()
                    .map(|(domain, kind)| {
                        let domain = match domain {
                            filament_contract_model::DomainKey::Node { node, path } => {
                                semantic_value::bound::DomainKey::Node {
                                    node: view
                                        .node_key(node)
                                        .ok_or(GeneratePackageItemError::NodeNotInPackage)?,
                                    path: path.clone(),
                                }
                            }
                            filament_contract_model::DomainKey::Population {
                                member_type,
                                ordinal,
                            } => semantic_value::bound::DomainKey::Population {
                                member_type: view
                                    .node_key(member_type)
                                    .ok_or(GeneratePackageItemError::NodeNotInPackage)?,
                                ordinal: *ordinal,
                            },
                        };
                        Ok((domain, domain_kind_from_row(*kind)))
                    })
                    .collect::<Result<std::collections::BTreeMap<_, _>, GeneratePackageItemError>>(
                    )?;
                Ok(fsl_semantics::family::ClaimExtent::from_domains(converted))
            }
        }
    }

    fn is_hyper_claim(&self, claim: &filament_contract_model::CheckedNodeId) -> bool {
        use filament_contract_model::{CheckedNodeKind, ClaimForm};
        let Some(index) = self
            .package
            .resolved_graph()
            .nodes
            .iter()
            .position(|node| &node.node_id == claim)
        else {
            return false;
        };
        self.package.node_kinds().get(index)
            == Some(&CheckedNodeKind::Claim(ClaimForm::Hyperproperty))
    }

    #[implements("FR-280-AC-12")]
    fn add_model_candidate_context(
        &self,
        row_index: usize,
        kind: filament_checked::model::capability::Capability,
        model_input: Option<&fsl_eval::simulation::model::PackageModelInput<'_>>,
        budget: &mut filament_contract_model::NativeJoinBudget,
        requirements: &mut fsl_semantics::family::Requirements,
    ) -> Result<(), GeneratePackageItemError> {
        let row = self
            .rows
            .get(row_index)
            .ok_or(GeneratePackageItemError::MissingRow { row_index })?;
        let package = fsl_package::BarePackage::new(self.package);
        use fsl_package::AnalysisView;

        match kind {
            filament_checked::model::capability::Capability::Composition => {
                let composition = package
                    .composition_with_budget(&row.claim, budget)
                    .map_err(|failure| {
                        GeneratePackageItemError::composition(
                            row_index,
                            "composition declaration",
                            failure,
                            budget,
                        )
                    })?;
                // The iterator lends the original mutable ledger. Preserve
                // the first refusal after releasing that borrow.
                let mut members = composition.members_with_budget(budget);
                let failure = members.find_map(Result::err);
                drop(members);
                if let Some(failure) = failure {
                    return Err(GeneratePackageItemError::composition(
                        row_index,
                        "composition member context",
                        failure,
                        budget,
                    ));
                }
            }
            filament_checked::model::capability::Capability::TemporalSatisfaction
                if matches!(
                    self.package.term(&row.claim),
                    Some(filament_contract_model::CheckedTerm::Refinement { .. })
                ) =>
            {
                let input =
                    model_input.ok_or(GeneratePackageItemError::RouteContextUnavailable {
                        row_index,
                        field: "admitted package model input for refinement selection",
                    })?;
                let identities = self.identity_rows.ok_or(
                    GeneratePackageItemError::RouteContextUnavailable {
                        row_index,
                        field: "admitted identity rows for refinement selection",
                    },
                )?;
                let package = package
                    .with_supply(
                        fsl_package::BareSupply {
                            identities,
                            equality: self.equality_rows,
                        },
                        budget,
                    )
                    .map_err(|failure| {
                        GeneratePackageItemError::native_join(
                            row_index,
                            "refinement identity supply",
                            failure,
                            budget,
                        )
                    })?;
                let view = package.refinement_with_fairness(&row.claim).map_err(|_| {
                    GeneratePackageItemError::RouteContextRefused {
                        row_index,
                        field: "refinement form",
                    }
                })?;
                let fairness = view
                    .assume()
                    .iter()
                    .map(|row| row.kind)
                    .chain(view.ensure().iter().map(|row| row.kind))
                    .map(|kind| match kind {
                        filament_contract_model::RefinementFairnessKind::Weak => {
                            filament_semantic_value::fairness::FairnessKind::Weak
                        }
                        filament_contract_model::RefinementFairnessKind::Strong => {
                            filament_semantic_value::fairness::FairnessKind::Strong
                        }
                    })
                    .collect::<Vec<_>>();
                let liveness = !view.ensure().is_empty();
                fsl_analyze::read_package_refinement(
                    view,
                    &package,
                    input,
                    fsl_replay::OpenArgumentRows::Refuse,
                )
                .map_err(|_| GeneratePackageItemError::RouteContextRefused {
                    row_index,
                    field: "refinement model mapping",
                })?;
                *requirements =
                    fsl_semantics::family::Requirements::new(kind, self.claim_extent(row_index)?)
                        .over_model_subject()
                        .with_fairness(fairness)
                        .with_property_form(
                            filament_semantic_value::fairness::PropertyForm::Refinement {
                                liveness,
                            },
                        );
            }
            filament_checked::model::capability::Capability::Realizability => {
                let input =
                    model_input.ok_or(GeneratePackageItemError::RouteContextUnavailable {
                        row_index,
                        field: "admitted package model input for realizability selection",
                    })?;
                let named = self
                    .package
                    .claim_names()
                    .unwrap_or_default()
                    .iter()
                    .find(|claim| claim.declaration == row.claim)
                    .map(|claim| claim.name.as_ref())
                    .ok_or(GeneratePackageItemError::RouteContextUnavailable {
                        row_index,
                        field: "realizability claim name",
                    })?;
                input
                    .package()
                    .protocol_execution_named(named)
                    .map_err(|_| GeneratePackageItemError::RouteContextRefused {
                        row_index,
                        field: "realizability protocol execution",
                    })?
                    .ok_or(GeneratePackageItemError::RouteContextUnavailable {
                        row_index,
                        field: "realizability protocol execution",
                    })?;
            }
            _ => {}
        }
        Ok(())
    }

    #[implements("FSpec-FR-834-AC-5")]
    fn claim_context_for_row(
        &self,
        row_index: usize,
    ) -> Result<GenerateClaimContext, GeneratePackageItemError> {
        let row = self
            .rows
            .get(row_index)
            .ok_or(GeneratePackageItemError::MissingRow { row_index })?;
        let node = fsl_package::BarePackage::new(self.package)
            .node_key(&row.claim)
            .ok_or(GeneratePackageItemError::NodeNotInPackage)?;
        Ok(GenerateClaimContext::from_occurrence(
            semantic_value::provenance::OccurrenceKey::new(
                node,
                filament_exact::Origin::new(
                    filament_exact::Role::new(row.occurrence.role.as_wire()),
                    row.occurrence.ordinal,
                ),
            ),
        ))
    }

    #[implements("FR-280-AC-12")]
    fn temporal_profile_context(
        &self,
        row_index: usize,
        budget: &mut filament_contract_model::NativeJoinBudget,
        hybrid_read: Option<&fsl_package::HybridRead>,
    ) -> Result<
        (
            bool,
            bool,
            Vec<filament_semantic_value::fairness::FairnessConstraint>,
        ),
        GeneratePackageItemError,
    > {
        let row = self
            .rows
            .get(row_index)
            .ok_or(GeneratePackageItemError::MissingRow { row_index })?;
        let identities =
            self.identity_rows
                .ok_or(GeneratePackageItemError::RouteContextUnavailable {
                    row_index,
                    field: "admitted identity rows for temporal fairness projection",
                })?;
        let view = fsl_package::BarePackage::new(self.package)
            .with_supply(
                fsl_package::BareSupply {
                    identities,
                    equality: self.equality_rows,
                },
                budget,
            )
            .map_err(|failure| {
                GeneratePackageItemError::native_join(
                    row_index,
                    "temporal fairness identity supply",
                    failure,
                    budget,
                )
            })?;
        let subject =
            fsl_package::AnalysisView::temporal_subject(&view, &row.claim).map_err(|_| {
                GeneratePackageItemError::RouteContextUnavailable {
                    row_index,
                    field: "temporal subject profile",
                }
            })?;
        let profile = &subject.profile().definition.identity;
        let profile = fsl_semantics::check::temporal_profile_from_identity(profile).ok_or(
            GeneratePackageItemError::RouteContextUnavailable {
                row_index,
                field: "recognized temporal profile identity",
            },
        )?;
        let timed = profile == filament_checked::model::temporal::TemporalProfile::Timed;
        let fairness = view
            .temporal_clause_fairness_with_budget(&row.claim, budget)
            .map_err(|failure| {
                GeneratePackageItemError::fairness(
                    row_index,
                    "temporal fairness clause projection",
                    failure,
                    budget,
                )
            })?;
        let claim = self.claim_context_for_row(row_index)?;
        let hybrid = hybrid_read.is_some_and(|hybrid_read| {
            hybrid_read
                .claims
                .iter()
                .find(|entry| entry.node == *claim.occurrence().node())
                .and_then(|entry| hybrid_read.models.get(entry.claim.model.get()))
                .is_some_and(|model| {
                    model.model.variables.iter().any(|variable| {
                        variable.class == fsl_semantics::check::VariableClass::Hybrid
                    })
                })
        });
        Ok((hybrid, timed, fairness))
    }

    /// Every package-wide value-validity record and its owning requirement
    /// row/index, including records the caller did not request.
    pub fn value_validity_records(
        &self,
    ) -> impl Iterator<Item = GenerateValueValidityRecord<'a>> + '_ {
        self.rows.iter().enumerate().filter_map(|(index, row)| {
            let Some(filament_contract_model::RequirementRecord::ValueValidity(record)) =
                row.record.as_ref()
            else {
                return None;
            };
            Some(GenerateValueValidityRecord {
                index,
                package: self.package,
                row,
                record,
            })
        })
    }

    /// Resolve a checked node id to its structural key in the same admitted
    /// package graph. No key is synthesized from a wire spelling.
    pub fn node_key(
        &self,
        node: &filament_contract_model::CheckedNodeId,
    ) -> Option<filament_exact::NodeKey> {
        fsl_package::BarePackage::new(self.package).node_key(node)
    }

    /// The shared path-condition frames referenced by rows in this view.
    pub fn path_condition_frames(&self) -> &'a [filament_contract_model::PathConditionFrame] {
        self.package.path_condition_frames()
    }
}

fn subject_is_model(subject: &fsl_analyze::analyze::document::SubjectSelection) -> bool {
    subject.protocol.is_none()
}

/// One package-wide value-validity row, retaining its package index and
/// strict graph identities for the caller's backend projection.
pub struct GenerateValueValidityRecord<'a> {
    index: usize,
    package: &'a filament_contract_model::CheckedPackageV2,
    row: &'a filament_contract_model::RequirementItemRow,
    record: &'a filament_contract_model::ValueValidityRecord,
}

/// FSL-derived candidate constraints for one admitted package requirement.
/// The driver still owns registry filtering and FR-290 selection.
pub struct GeneratePackageCandidateContext {
    requirements: fsl_semantics::family::Requirements,
    evidence: Option<fsl_route::EvidenceKind>,
}

impl GeneratePackageCandidateContext {
    /// The canonical constraints for the driver's candidate calculation.
    pub fn requirements(&self) -> &fsl_semantics::family::Requirements {
        &self.requirements
    }

    /// The admitted evidence kind for a probabilistic requirement, if any.
    pub const fn evidence(&self) -> Option<fsl_route::EvidenceKind> {
        self.evidence
    }
}

impl<'a> GenerateValueValidityRecord<'a> {
    /// The row's original index in the admitted package.
    pub const fn index(&self) -> usize {
        self.index
    }
    /// The admitted requirement row that owns this record.
    pub fn row(&self) -> &'a filament_contract_model::RequirementItemRow {
        self.row
    }
    /// The complete typed FR-020 value-validity record.
    pub fn record(&self) -> &'a filament_contract_model::ValueValidityRecord {
        self.record
    }
    /// The exact checked occurrence that owns this value-validity row.
    pub fn record_occurrence(&self) -> Option<semantic_value::provenance::OccurrenceKey> {
        let package = fsl_package::BarePackage::new(self.package);
        let node = package.node_key(&self.row.claim)?;
        Some(semantic_value::provenance::OccurrenceKey::new(
            node,
            filament_exact::Origin::new(
                filament_exact::Role::new(self.row.occurrence.role.as_wire()),
                self.row.occurrence.ordinal,
            ),
        ))
    }
    /// The record's application node, resolved in the same checked graph.
    pub fn application_key(&self) -> Option<filament_exact::NodeKey> {
        fsl_package::BarePackage::new(self.package).node_key(&self.record.application)
    }
    /// The result-bound type node, resolved in the same checked graph.
    pub fn result_bound_key(&self) -> Option<filament_exact::NodeKey> {
        fsl_package::BarePackage::new(self.package).node_key(&self.record.result_bound)
    }
    /// The function owner node, resolved in the same checked graph.
    pub fn owner_key(&self) -> Option<filament_exact::NodeKey> {
        fsl_package::BarePackage::new(self.package).node_key(&self.record.owner)
    }
    /// The wrapping conversion node and occurrence, if the record has one.
    pub fn conversion_key(&self) -> Option<Option<(filament_exact::NodeKey, u64)>> {
        self.record.conversion.as_ref().map(|(node, occurrence)| {
            fsl_package::BarePackage::new(self.package)
                .node_key(node)
                .map(|key| (key, *occurrence))
        })
    }
    /// The wrapping conversion occurrence, if present, with its exact checked
    /// node identity and expression role.
    pub fn conversion_occurrence(
        &self,
    ) -> Option<Option<semantic_value::provenance::OccurrenceKey>> {
        self.record.conversion.as_ref().map(|(node, ordinal)| {
            fsl_package::BarePackage::new(self.package)
                .node_key(node)
                .map(|key| {
                    semantic_value::provenance::OccurrenceKey::new(
                        key,
                        filament_exact::Origin::new(
                            filament_exact::Role::new("expression"),
                            *ordinal,
                        ),
                    )
                })
        })
    }
    /// Ordered path guards, with each guard's checked identity, occurrence
    /// and required truth value preserved.
    pub fn path_condition(&self) -> filament_contract_model::PathConditionView<'_> {
        self.package.path_condition(self.record)
    }
}

/// A native-generate request admission error.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("invalid native-generate/1 request at {pointer}: {message}")]
pub struct GenerateAdmissionError {
    /// JSON pointer naming the first invalid member.
    pub pointer: String,
    /// Human-readable reason.
    pub message: String,
}

impl GenerateRequest {
    /// Read and admit one native-generate/1 request document through the
    /// shared FSL request-shape reader.
    #[implements("FR-280-AC-12")]
    #[implements("FSpec-FR-834-AC-3")]
    #[implements("FSpec-FR-834-AC-4")]
    pub fn read(bytes: &[u8]) -> Result<Self, GenerateAdmissionError> {
        super::request_shape::admit(super::request_shape::Family::Generate, bytes).map_err(
            |cause| GenerateAdmissionError {
                pointer: String::new(),
                message: cause.to_string(),
            },
        )?;
        let document =
            fsl_foundation::unique_json::read(bytes).map_err(|error| GenerateAdmissionError {
                pointer: String::new(),
                message: error.to_string(),
            })?;
        Self::admit(document.into_inner())
    }

    /// Admit the outer format and generation-specific members of a request.
    /// Shared source, package and document members are retained for the
    /// driver's normal FSL admission and lowering path.
    #[implements("FR-280-AC-12")]
    #[implements("FSpec-FR-834-AC-3")]
    #[implements("FSpec-FR-834-AC-4")]
    #[implements("FSpec-FR-834-AC-21", "FSpec-FR-834-AC-22")]
    #[implements("FSpec-FR-834-AC-20")]
    #[implements("FR-964-AC-6", "FSpec-FR-520-AC-21")]
    pub fn admit(document: Value) -> Result<Self, GenerateAdmissionError> {
        let document = fsl_foundation::unique_json::Deep::new(document);
        let invalid = |pointer: &str, message: &str| GenerateAdmissionError {
            pointer: pointer.to_owned(),
            message: message.to_owned(),
        };
        let Some(object) = document.as_object() else {
            return Err(invalid("", "document must be an object"));
        };
        if object
            .keys()
            .any(|key| !matches!(key.as_str(), "format" | "request"))
        {
            if let Some(key) = object
                .keys()
                .find(|key| !matches!(key.as_str(), "format" | "request"))
            {
                return Err(invalid(&format!("/{key}"), "unknown outer member"));
            }
        }
        if object.get("format").and_then(Value::as_str) != Some(FORMAT) {
            return Err(invalid("/format", "format must be `native-generate/1`"));
        }
        let Some(request) = object.get("request").and_then(Value::as_object) else {
            return Err(invalid("/request", "request must be an object"));
        };
        // FSpec FR-834: the analyze request's members (one list, shared)
        // plus `kani`.
        if let Some(key) = request.keys().find(|key| {
            key.as_str() != "kani"
                && !super::wire::SHARED_ANALYZE_REQUEST_MEMBERS.contains(&key.as_str())
        }) {
            return Err(invalid(
                &format!("/request/{key}"),
                "unknown request member",
            ));
        }
        if request.contains_key("program") == request.contains_key("package") {
            return Err(invalid(
                "/request/program",
                "exactly one of `program` and `package` is required",
            ));
        }
        let request_limits = parse_request_limits(request.get("limits"))?;
        let Some(items) = request.get("items").and_then(Value::as_array) else {
            return Err(invalid("/request/items", "items must be a nonempty array"));
        };
        if items.is_empty() {
            return Err(invalid("/request/items", "items must be nonempty"));
        }
        let has_proof_harness = items
            .iter()
            .any(|item| item.get("target").and_then(Value::as_str) == Some("proof-harness"));
        let kani = match (has_proof_harness, request.get("kani")) {
            (false, None) => None,
            (false, Some(_)) => {
                return Err(invalid(
                    "/request/kani",
                    "kani is only admitted when an item targets proof-harness",
                ))
            }
            (true, None) => {
                return Err(invalid(
                    "/request/kani",
                    "kani is required for proof-harness items",
                ))
            }
            (true, Some(value)) => Some(parse_kani_context(value, &invalid)?),
        };
        let mut admitted = Vec::with_capacity(items.len());
        for (index, value) in items.iter().enumerate() {
            let pointer = format!("/request/items/{index}");
            let Some(item) = value.as_object() else {
                return Err(invalid(&pointer, "item must be an object"));
            };
            const ITEM_MEMBERS: &[&str] = &["claim", "kind", "backend", "target", "required"];
            if let Some(key) = item
                .keys()
                .find(|key| !ITEM_MEMBERS.contains(&key.as_str()))
            {
                return Err(invalid(&format!("{pointer}/{key}"), "unknown item member"));
            }
            let string_member = |name: &str| {
                item.get(name)
                    .and_then(Value::as_str)
                    .filter(|text| !text.is_empty())
            };
            let Some(claim) = string_member("claim") else {
                return Err(invalid(
                    &format!("{pointer}/claim"),
                    "claim must be a nonempty string",
                ));
            };
            let Some(kind) = string_member("kind") else {
                return Err(invalid(
                    &format!("{pointer}/kind"),
                    "kind must be a nonempty string",
                ));
            };
            if fsl_semantics::check::capability_from_wire(kind).is_err() {
                return Err(invalid(&format!("{pointer}/kind"), "unknown FR-290 kind"));
            }
            let Some(target) = string_member("target").and_then(GenerateTarget::parse) else {
                return Err(invalid(
                    &format!("{pointer}/target"),
                    "target is missing or unknown",
                ));
            };
            let backend = match item.get("backend") {
                None => None,
                Some(Value::String(value)) if !value.is_empty() => Some(value.clone()),
                _ => {
                    return Err(invalid(
                        &format!("{pointer}/backend"),
                        "backend must be a nonempty string",
                    ))
                }
            };
            let required = match item.get("required") {
                None => true,
                Some(Value::Bool(value)) => *value,
                _ => {
                    return Err(invalid(
                        &format!("{pointer}/required"),
                        "required must be a boolean",
                    ))
                }
            };
            admitted.push(GenerateRequestItem {
                claim: claim.to_owned(),
                kind: kind.to_owned(),
                backend,
                target,
                required,
                kani: (target == GenerateTarget::ProofHarness).then(|| {
                    kani.clone()
                        .expect("proof-harness requires admitted Kani context")
                }),
            });
        }
        Ok(Self {
            document,
            items: admitted,
            request_limits,
        })
    }

    #[implements("FSpec-FR-834-AC-18")]
    fn effective_limits(
        &self,
        caller: &super::limits::CommandLimits,
    ) -> Result<GenerateLimits, GenerateAdmissionError> {
        let invalid = |setting: &str| GenerateAdmissionError {
            pointer: format!("/request/limits/generate.{setting}"),
            message: "the setting was also supplied with caller `--limit`; specify it once"
                .to_owned(),
        };
        caller
            .require(super::limits::LimitedOperation::Generate)
            .map_err(|error| GenerateAdmissionError {
                pointer: "/request/limits".to_owned(),
                message: error.to_string(),
            })?;
        if self.request_limits.work_units.is_some()
            && caller.has_stage_limit(fsl_foundation::Setting::GenerateWorkUnits)
        {
            return Err(invalid("work_units"));
        }
        if self.request_limits.output_bytes.is_some()
            && caller.has_stage_limit(fsl_foundation::Setting::GenerateOutputBytes)
        {
            return Err(invalid("output_bytes"));
        }
        let caller = caller.generate_limits();
        Ok(GenerateLimits {
            work_units: self.request_limits.work_units.unwrap_or(caller.work_units),
            output_bytes: self
                .request_limits
                .output_bytes
                .unwrap_or(caller.output_bytes),
        })
    }

    pub(super) fn admission_document(&self) -> fsl_foundation::unique_json::Deep {
        let mut document = self.document.clone();
        if let Some(envelope) = document.as_object_mut() {
            envelope.insert(
                "format".to_owned(),
                Value::String(
                    fsl_foundation::wire_format::WireFormat::AnalyzeRequest
                        .as_str()
                        .to_owned(),
                ),
            );
            if let Some(request) = envelope.get_mut("request").and_then(Value::as_object_mut) {
                request.remove("items");
                request.remove("kani");
                if let Some(limits) = request.get_mut("limits").and_then(Value::as_object_mut) {
                    limits.remove("generate.work_units");
                    limits.remove("generate.output_bytes");
                    if limits.is_empty() {
                        request.remove("limits");
                    }
                }
            }
        }
        document
    }

    fn resolve_kani_paths(&mut self, directory: &Path) {
        for item in &mut self.items {
            let Some(kani) = &mut item.kani else {
                continue;
            };
            kani.crate_path = kani
                .authored_crate
                .as_deref()
                .map(|path| directory.join(Path::new(path)));
        }
    }
}

#[implements("FSpec-FR-834-AC-19")]
#[implements("FSpec-FR-834-AC-20")]
fn parse_kani_context(
    value: &Value,
    invalid: &impl Fn(&str, &str) -> GenerateAdmissionError,
) -> Result<GenerateKaniContext, GenerateAdmissionError> {
    let Some(object) = value.as_object() else {
        return Err(invalid("/request/kani", "kani must be an object"));
    };
    const MEMBERS: &[&str] = &[
        "memory_bytes",
        "wall_clock_ms",
        "subject_path",
        "crate",
        "unwind",
    ];
    if let Some(key) = object.keys().find(|key| !MEMBERS.contains(&key.as_str())) {
        return Err(invalid(
            &format!("/request/kani/{key}"),
            "unknown Kani member",
        ));
    }
    let read_integer = |name: &str, min: u64, max: u64| {
        object
            .get(name)
            .and_then(Value::as_u64)
            .filter(|value| (min..=max).contains(value))
            .ok_or_else(|| {
                invalid(
                    &format!("/request/kani/{name}"),
                    "must be an integer within the admitted range",
                )
            })
    };
    let memory_bytes = read_integer("memory_bytes", 1, 9_007_199_254_740_991)?;
    let wall_clock_ms = read_integer("wall_clock_ms", 0, 9_007_199_254_740_991)?;
    let subject_path = object
        .get("subject_path")
        .and_then(Value::as_str)
        .filter(|path| !path.is_empty())
        .ok_or_else(|| invalid("/request/kani/subject_path", "must be a nonempty string"))?
        .to_owned();
    let authored_crate = match object.get("crate") {
        None => None,
        Some(Value::String(path)) if !path.is_empty() && !Path::new(path).is_absolute() => {
            Some(path.clone())
        }
        _ => {
            return Err(invalid(
                "/request/kani/crate",
                "must be a nonempty relative path",
            ))
        }
    };
    let unwind = object
        .contains_key("unwind")
        .then(|| read_integer("unwind", 1, 1024))
        .transpose()?
        .map(u16::try_from)
        .transpose()
        .map_err(|_| {
            invalid(
                "/request/kani/unwind",
                "must fit the admitted unsigned 16-bit range",
            )
        })?;
    Ok(GenerateKaniContext {
        memory_bytes,
        wall_clock_ms,
        subject_path,
        authored_crate,
        crate_path: None,
        unwind,
    })
}

#[implements("FSpec-FR-834-AC-18")]
fn parse_request_limits(
    value: Option<&Value>,
) -> Result<RequestGenerateLimits, GenerateAdmissionError> {
    let invalid = |pointer: &str, message: &str| GenerateAdmissionError {
        pointer: pointer.to_owned(),
        message: message.to_owned(),
    };
    let Some(value) = value else {
        return Ok(RequestGenerateLimits::default());
    };
    let Some(limits) = value.as_object() else {
        return Err(invalid("/request/limits", "limits must be an object"));
    };
    if limits.contains_key("generate") {
        return Err(invalid(
            "/request/limits/generate",
            "generation limits use direct dotted member names",
        ));
    }
    if let Some(key) = limits.keys().find(|key| {
        !matches!(
            key.as_str(),
            "accounting"
                | "observation"
                | "normalization"
                | "generate.work_units"
                | "generate.output_bytes"
        )
    }) {
        return Err(invalid(
            &format!("/request/limits/{key}"),
            "unknown limits group",
        ));
    }
    let read = |name: &str| -> Result<Option<u64>, GenerateAdmissionError> {
        let Some(value) = limits.get(name) else {
            return Ok(None);
        };
        let Some(value) = value
            .as_u64()
            .filter(|value| (1..=9_007_199_254_740_991).contains(value))
        else {
            return Err(invalid(
                &format!("/request/limits/{name}"),
                "limit must be a positive JSON safe integer",
            ));
        };
        Ok(Some(value))
    };
    Ok(RequestGenerateLimits {
        work_units: read("generate.work_units")?,
        output_bytes: read("generate.output_bytes")?,
    })
}

/// One driver-produced FR-290 disposition. These are returned for all items
/// before any target generation callback is dispatched.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GenerateSelection {
    /// FR-290 selected this backend for the item.
    Selected {
        /// The selected provider identity.
        backend: String,
    },
    /// FR-290 settled this item without dispatch.
    Settled(GenerateSettlement),
}

/// Authenticated source identity for one selected generate item.
pub struct GenerateClaimContext {
    occurrence: semantic_value::provenance::OccurrenceKey,
    contract: Option<fsl_replay::contract_check::ContractClaim>,
    obligation: Result<fsl_package::ObligationIdentity, fsl_package::ObligationIdentityError>,
    reads_user_code: bool,
}

impl GenerateClaimContext {
    /// The exact admitted occurrence selected by FR-290.
    pub fn occurrence(&self) -> &semantic_value::provenance::OccurrenceKey {
        &self.occurrence
    }

    /// The selected checked clause's claim locus. FSL supplies its exact
    /// node and occurrence names; the driver builds its own proof scope.
    #[implements("FSpec-FR-834-AC-5")]
    pub fn claim_locus(&self) -> &semantic_value::provenance::OccurrenceKey {
        &self.occurrence
    }

    /// The already-selected contract for this item, when its prepared route
    /// carries one. This is the same typed claim used by its admitted bound
    /// item; it is never reconstructed from the occurrence.
    #[implements("FSpec-FR-834-AC-5")]
    pub fn contract(&self) -> Option<&fsl_replay::contract_check::ContractClaim> {
        self.contract.as_ref()
    }

    /// The source or admitted FR-307 view from this item's existing prepared
    /// facts. The borrow lasts only for this accessor call; the claim context
    /// owns no copy of the binding or its checked package.
    #[implements("FSpec-FR-834-AC-5")]
    pub fn prepared_bound_item<'p, P: GeneratePrepared>(
        &self,
        prepared: &'p P,
        request_index: usize,
    ) -> Option<
        Result<
            fsl_analyze::provider::ProviderBoundItemView<'p>,
            &'p fsl_analyze::provider::ProviderBoundItemRefusal,
        >,
    > {
        let facts = prepared.claim_facts(request_index)?;
        if facts.contract.claim() != &self.occurrence {
            return None;
        }
        facts.bound_item
    }

    /// Borrow the core proof job for this selected request position from its
    /// prepared owner. The job does not retain or clone package facts.
    #[implements("FSpec-FR-834-AC-5")]
    pub fn proof_job<'p, P: GeneratePrepared>(
        &'p self,
        prepared: &'p P,
        request_index: usize,
        kind: filament_checked::model::capability::Capability,
    ) -> Option<Result<fsl_package::ProofJob<'p>, GenerateProofJobRefusal<'p>>> {
        let facts = prepared.claim_facts(request_index)?;
        if facts.contract.claim() != &self.occurrence
            || !std::ptr::eq(prepared.checked_package(), facts.package)
        {
            return Some(Err(GenerateProofJobRefusal::ClaimMismatch));
        }
        if let Some(error) = facts.proof_input_error {
            return Some(Err(GenerateProofJobRefusal::Input(error)));
        }
        let contract = self.contract.as_ref()?;
        match contract.subject() {
            fsl_replay::contract_check::ContractSubject::Postcondition { .. }
            | fsl_replay::contract_check::ContractSubject::Frame => match facts.bound_item {
                Some(Ok(fsl_analyze::provider::ProviderBoundItemView::Bound(bound)))
                    if bound.item == self.occurrence => {}
                Some(Ok(fsl_analyze::provider::ProviderBoundItemView::Admitted(
                    fsl_package::ProviderBoundItem::AdmittedOperationContract(bound),
                ))) if std::ptr::eq(bound.package(), facts.package)
                    && bound.item().occurrence.ordinal == self.occurrence.origin().ordinal()
                    && bound.item().occurrence.role.as_wire()
                        == self.occurrence.origin().role().as_str() => {}
                Some(Err(refusal)) => {
                    return Some(Err(GenerateProofJobRefusal::BoundItem(refusal)));
                }
                _ => return Some(Err(GenerateProofJobRefusal::MissingBoundItem)),
            },
            fsl_replay::contract_check::ContractSubject::Invariant { .. }
                if !facts.entry_values.preservation().is_empty() =>
            {
                match facts.bound_item {
                    Some(Ok(
                        fsl_analyze::provider::ProviderBoundItemView::InvariantOperations(
                            fsl_package::ProviderBoundItem::InvariantOperations(links),
                        ),
                    )) if std::ptr::eq(links, facts.entry_values.preservation()) => {}
                    Some(Err(refusal)) => {
                        return Some(Err(GenerateProofJobRefusal::BoundItem(refusal)));
                    }
                    _ => return Some(Err(GenerateProofJobRefusal::MissingBoundItem)),
                }
            }
            _ => {}
        }
        let obligation = match &self.obligation {
            Ok(obligation) => obligation,
            Err(error) => return Some(Err(GenerateProofJobRefusal::Identity(*error))),
        };
        if let Some(Err(refusal)) = facts.bound_item.as_ref() {
            return Some(Err(GenerateProofJobRefusal::BoundItem(refusal)));
        }
        let binding = match facts.bound_item {
            Some(Ok(fsl_analyze::provider::ProviderBoundItemView::InvariantOperations(
                binding,
            ))) => Some(binding),
            Some(Ok(fsl_analyze::provider::ProviderBoundItemView::Admitted(
                binding @ fsl_package::ProviderBoundItem::AdmittedOperationContract(_),
            ))) => Some(binding),
            _ => None,
        };
        Some(
            fsl_package::ProofJob::new(
                facts.package,
                &self.occurrence,
                kind,
                obligation,
                facts.entry_values,
                binding,
                facts.constraint,
                facts.premises,
                facts.dependencies,
                facts.initial_cases,
            )
            .map_err(GenerateProofJobRefusal::Job),
        )
    }

    fn requires_user_crate(&self) -> bool {
        let Some(contract) = &self.contract else {
            return false;
        };
        match contract.subject() {
            fsl_replay::contract_check::ContractSubject::Postcondition { .. }
            | fsl_replay::contract_check::ContractSubject::Frame => true,
            fsl_replay::contract_check::ContractSubject::Invariant { .. } => self.reads_user_code,
            fsl_replay::contract_check::ContractSubject::Precondition { .. }
            | fsl_replay::contract_check::ContractSubject::NotStepSimulable
            | fsl_replay::contract_check::ContractSubject::StepRelation
            | fsl_replay::contract_check::ContractSubject::Simulation { .. } => false,
        }
    }

    fn from_occurrence(occurrence: semantic_value::provenance::OccurrenceKey) -> Self {
        Self {
            obligation: fsl_package::ObligationIdentity::from_claim_occurrence(&occurrence),
            occurrence,
            contract: None,
            reads_user_code: false,
        }
    }

    fn with_prepared_facts(
        self,
        facts: GeneratePreparedClaimFacts<'_>,
        row_index: usize,
    ) -> Result<Self, GeneratePackageItemError> {
        if facts.contract.claim() != &self.occurrence {
            return Err(GeneratePackageItemError::RouteContextRefused {
                row_index,
                field: "prepared contract identity",
            });
        }
        match facts.contract.subject() {
            fsl_replay::contract_check::ContractSubject::Postcondition { .. }
            | fsl_replay::contract_check::ContractSubject::Frame => {
                if !matches!(
                    facts.bound_item,
                    Some(Ok(fsl_analyze::provider::ProviderBoundItemView::Bound(_)))
                        | Some(Ok(fsl_analyze::provider::ProviderBoundItemView::Admitted(
                            fsl_package::ProviderBoundItem::AdmittedOperationContract(_)
                        )))
                ) {
                    return Err(GeneratePackageItemError::RouteContextUnavailable {
                        row_index,
                        field: "bound FR-307 operation for linked proof",
                    });
                }
                ()
            }
            fsl_replay::contract_check::ContractSubject::Invariant { .. } => match facts.bound_item
            {
                Some(Ok(fsl_analyze::provider::ProviderBoundItemView::InvariantOperations(
                    fsl_package::ProviderBoundItem::InvariantOperations(_),
                ))) => {}
                None if facts.entry_values.preservation().is_empty() => {}
                None => {
                    return Err(GeneratePackageItemError::RouteContextUnavailable {
                        row_index,
                        field: "FR-307 invariant operation links",
                    });
                }
                Some(Err(_)) => {
                    return Err(GeneratePackageItemError::RouteContextUnavailable {
                        row_index,
                        field: "FR-307 invariant operation links",
                    });
                }
                Some(Ok(_)) => {
                    return Err(GeneratePackageItemError::RouteContextRefused {
                        row_index,
                        field: "invariant operation-link result",
                    });
                }
            },
            _ => {}
        }
        let mut context = self;
        context.contract = Some(facts.contract.clone());
        context.reads_user_code = matches!(
            facts.contract.subject(),
            fsl_replay::contract_check::ContractSubject::Postcondition { .. }
                | fsl_replay::contract_check::ContractSubject::Frame
        ) || matches!(
            facts.contract.subject(),
            fsl_replay::contract_check::ContractSubject::Invariant { .. }
        ) && !facts.entry_values.preservation().is_empty();
        Ok(context)
    }
}

/// Typed facts the driver retains from the same admitted item selection.
/// FSL owns the EntryValues projection and retains these facts without
/// reconstructing a target from its occurrence.
#[derive(Clone, Copy)]
pub struct GeneratePreparedClaimFacts<'a> {
    /// The exact checked package retained by this prepared owner.
    pub package: &'a filament_contract_model::CheckedPackageV2,
    /// Existing source/package contract selection for this item.
    pub contract: &'a fsl_replay::contract_check::ContractClaim,
    /// The exact export result computed from the admitted package.
    pub bound_item: Option<
        Result<
            fsl_analyze::provider::ProviderBoundItemView<'a>,
            &'a fsl_analyze::provider::ProviderBoundItemRefusal,
        >,
    >,
    /// FSL's canonical typed projection from the admitted checked package.
    pub entry_values: &'a fsl_analyze::provider::EntryValues,
    /// The optional checked state constraint selected for the proof.
    pub constraint: Option<&'a semantic_value::provenance::OccurrenceKey>,
    /// The checked rule premises prepared for this item.
    pub premises: &'a [fsl_package::RulePremise],
    /// The admitted initial cases in their selected order.
    pub initial_cases: &'a [fsl_package::InitialCase],
    /// The admitted checked dependency closure in dependency order.
    pub dependencies: &'a [&'a filament_contract_model::CheckedPackageV2],
    /// A typed refusal while preparing the proof inputs, if one occurred.
    pub proof_input_error: Option<&'a fsl_package::ProofInputError>,
}

/// Why a generate item's borrowed proof job could not be provided.
#[derive(Debug)]
pub enum GenerateProofJobRefusal<'a> {
    /// The prepared facts do not describe this context's exact claim/package.
    ClaimMismatch,
    /// The selected contract requires an FR-307 result that was not prepared.
    MissingBoundItem,
    /// The shared entry/premise preparation refused.
    Input(&'a fsl_package::ProofInputError),
    /// The claim occurrence could not form an obligation identity.
    Identity(fsl_package::ObligationIdentityError),
    /// The exact FR-307 result refused.
    BoundItem(&'a fsl_analyze::provider::ProviderBoundItemRefusal),
    /// The proof-job package/fact join refused.
    Job(fsl_package::ProofJobRefusal),
}

impl GenerateSelection {
    /// Preserve the driver's FR-290 disposition without selecting or
    /// substituting a backend in FSL.
    #[implements("FR-280-AC-12")]
    pub fn from_disposition(
        disposition: fsl_route::routing::RouteDisposition,
        diagnostic: Option<GenerateDispositionDiagnostic>,
    ) -> Result<Self, GenerateDispositionError> {
        match disposition {
            fsl_route::routing::RouteDisposition::Supported(candidate) => {
                if diagnostic.is_some() {
                    return Err(GenerateDispositionError::UnexpectedDiagnostic);
                }
                Ok(Self::Selected {
                    backend: candidate.id().as_str().to_owned(),
                })
            }
            fsl_route::routing::RouteDisposition::RequiresBound => Ok(Self::Settled(
                GenerateSettlement::from_disposition_diagnostic(
                    GenerateTerminal::Unsupported,
                    diagnostic.ok_or(GenerateDispositionError::MissingDiagnostic)?,
                ),
            )),
            fsl_route::routing::RouteDisposition::Unsupported => Ok(Self::Settled(
                GenerateSettlement::from_disposition_diagnostic(
                    GenerateTerminal::Unsupported,
                    diagnostic.ok_or(GenerateDispositionError::MissingDiagnostic)?,
                ),
            )),
            fsl_route::routing::RouteDisposition::InvalidRequest => Ok(Self::Settled(
                GenerateSettlement::from_disposition_diagnostic(
                    GenerateTerminal::InvalidRequest,
                    diagnostic.ok_or(GenerateDispositionError::MissingDiagnostic)?,
                ),
            )),
        }
    }
}

/// The typed FR-290 disposition did not agree with its typed diagnostic.
#[derive(Debug, thiserror::Error)]
pub enum GenerateDispositionError {
    /// A non-supported FR-290 disposition requires its diagnostic.
    #[error("a non-supported generate disposition requires its typed diagnostic")]
    MissingDiagnostic,
    /// A supported candidate has no disposition diagnostic.
    #[error("a supported generate disposition cannot carry a diagnostic")]
    UnexpectedDiagnostic,
}

/// The existing FSL FR-272 code and typed payload carried by a disposition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenerateDispositionDiagnostic {
    diagnostic: fsl_replay::outcome::OutcomeDiagnostic,
}

impl GenerateDispositionDiagnostic {
    /// Retain the existing typed FSL FR-272 diagnostic.
    pub fn new(diagnostic: fsl_replay::outcome::OutcomeDiagnostic) -> Self {
        Self { diagnostic }
    }
}

/// The FR-331 terminal class for a typed pre-generation settlement.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GenerateTerminal {
    /// The request names a claim that is not admitted by the checked package.
    InvalidRequest,
    /// The request or admitted input is refused.
    Refusal,
    /// No selected backend supports this item.
    Unsupported,
    /// A resource or cancellation stop prevented completion.
    Incomplete,
    /// An internal or output failure prevented completion.
    InternalFailure,
}

/// An FSL-owned FR-331 terminal settlement supplied by the driver adapter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenerateSettlement {
    result: GenerateItemResult,
    record: GenerateRecord,
    diagnostics: Vec<fsl_replay::outcome::OutcomeDiagnostic>,
    last_stage: Option<fsl_replay::OutcomeStage>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum GenerateRecord {
    Backend {
        backend: String,
    },
    RouteDisposition {
        diagnostic: Box<fsl_replay::outcome::OutcomeDiagnostic>,
    },
    Diagnostics {
        first: Box<fsl_replay::outcome::OutcomeDiagnostic>,
    },
}

impl GenerateSettlement {
    fn from_disposition_diagnostic(
        terminal: GenerateTerminal,
        diagnostic: GenerateDispositionDiagnostic,
    ) -> Self {
        let result = item_result(terminal);
        let diagnostic = diagnostic.diagnostic;
        Self {
            result,
            record: GenerateRecord::RouteDisposition {
                diagnostic: Box::new(diagnostic.clone()),
            },
            diagnostics: vec![diagnostic],
            last_stage: None,
        }
    }

    /// Construct a typed terminal item settlement without exposing FR-331
    /// JSON records or diagnostics to the caller.
    #[implements("FR-280-AC-12")]
    pub fn from_diagnostic(
        terminal: GenerateTerminal,
        diagnostic: fsl_replay::outcome::OutcomeDiagnostic,
    ) -> Self {
        Self {
            result: item_result(terminal),
            record: GenerateRecord::RouteDisposition {
                diagnostic: Box::new(diagnostic.clone()),
            },
            diagnostics: vec![diagnostic],
            last_stage: None,
        }
    }

    /// Construct a successful item settlement owned by the selected backend.
    #[implements("FR-280-AC-12")]
    pub fn generated(backend: impl Into<String>) -> Self {
        Self {
            result: GenerateItemResult::Generated,
            record: GenerateRecord::Backend {
                backend: backend.into(),
            },
            diagnostics: Vec::new(),
            last_stage: None,
        }
    }

    /// The typed terminal result.
    pub fn result(&self) -> GenerateItemResult {
        self.result
    }

    /// Construct the FR-331 disposition record from typed FSL diagnostics.
    /// The first diagnostic owns the record; remaining diagnostics retain
    /// their order in the item's diagnostic list.
    #[implements("FR-280-AC-12")]
    pub fn from_diagnostics(
        terminal: GenerateTerminal,
        diagnostics: Vec<fsl_replay::outcome::OutcomeDiagnostic>,
    ) -> Result<Self, GenerateSettlementError> {
        let first = diagnostics
            .first()
            .ok_or(GenerateSettlementError::MissingDiagnostic)?;
        Ok(Self {
            result: item_result(terminal),
            record: GenerateRecord::Diagnostics {
                first: Box::new(first.clone()),
            },
            diagnostics,
            last_stage: None,
        })
    }

    /// Preserve the ordinary FSL check or package lifecycle mapping for a
    /// source preparation failure, including its terminal category,
    /// diagnostics and last completed stage.
    #[implements("FSpec-FR-834-AC-9")]
    pub fn from_front_end_failure(
        operation: fsl_replay::Operation,
        failure: fsl_replay::spine::FrontEndFailure,
    ) -> Result<Self, GenerateSettlementError> {
        let outcome = match operation {
            fsl_replay::Operation::Check => {
                fsl_replay::outcome::OutcomeDocument::from_check(&Err(failure))
            }
            fsl_replay::Operation::Package => {
                fsl_replay::outcome::OutcomeDocument::from_package(&Err(failure))
            }
            _ => return Err(GenerateSettlementError::UnexpectedPreparationOperation),
        };
        let terminal = terminal_for_category(outcome.category())?;
        let mut settlement = Self::from_diagnostics(terminal, outcome.diagnostics().to_vec())?;
        settlement.last_stage = outcome.last_stage();
        Ok(settlement)
    }

    /// Preserve the FSL check lifecycle's typed result and diagnostics when
    /// source/profile checking refuses before target selection.
    #[implements("FSpec-FR-834-AC-9")]
    pub fn from_profile_check_failure(
        failure: fsl_replay::spine::ProfileCheckFailure,
    ) -> Result<Self, GenerateSettlementError> {
        use fsl_replay::spine::{ProfileCheckFailure, ProfileClosureStatus, ProfileUseAdmission};
        match failure {
            ProfileCheckFailure::Check { failure, .. } => {
                let outcome = fsl_replay::outcome::OutcomeDocument::from_check(&Err(*failure));
                let terminal = match outcome.category() {
                    filament_semantic_value::catalog::Category::Refusal => {
                        GenerateTerminal::Refusal
                    }
                    filament_semantic_value::catalog::Category::Unsupported => {
                        GenerateTerminal::Unsupported
                    }
                    filament_semantic_value::catalog::Category::Incomplete => {
                        GenerateTerminal::Incomplete
                    }
                    filament_semantic_value::catalog::Category::InternalFailure => {
                        GenerateTerminal::InternalFailure
                    }
                    category => {
                        return Err(GenerateSettlementError::UnexpectedCheckCategory(
                            category.as_str(),
                        ))
                    }
                };
                let mut settlement =
                    Self::from_diagnostics(terminal, outcome.diagnostics().to_vec())?;
                settlement.last_stage = outcome.last_stage();
                Ok(settlement)
            }
            ProfileCheckFailure::Closure { profile_uses } => {
                let diagnostics = profile_uses
                    .iter()
                    .filter(|profile_use| {
                        profile_use.admission == ProfileUseAdmission::ClosureRefused
                            || matches!(profile_use.closure, ProfileClosureStatus::Refused(_))
                    })
                    .map(profile_closure_diagnostic)
                    .collect::<Vec<_>>();
                Self::from_diagnostics(GenerateTerminal::Unsupported, diagnostics)
            }
        }
    }

    /// Typed runtime-invariant failure from an adapter that could not safely
    /// produce the requested artifact shape.
    pub fn internal_failure(diagnostic: fsl_replay::outcome::OutcomeDiagnostic) -> Self {
        Self::from_diagnostic(GenerateTerminal::InternalFailure, diagnostic)
    }

    /// Typed unsupported target/backend result.
    pub fn unsupported(diagnostic: fsl_replay::outcome::OutcomeDiagnostic) -> Self {
        Self::from_diagnostic(GenerateTerminal::Unsupported, diagnostic)
    }
}

#[implements("FR-286-AC-44")]
fn item_result(terminal: GenerateTerminal) -> GenerateItemResult {
    match terminal {
        GenerateTerminal::InvalidRequest => GenerateItemResult::InvalidRequest,
        GenerateTerminal::Refusal => GenerateItemResult::Refusal,
        GenerateTerminal::Unsupported => GenerateItemResult::Unsupported,
        GenerateTerminal::Incomplete => GenerateItemResult::Incomplete,
        GenerateTerminal::InternalFailure => GenerateItemResult::InternalFailure,
    }
}

#[implements("FR-280-AC-12")]
fn terminal_for_category(
    category: filament_semantic_value::catalog::Category,
) -> Result<GenerateTerminal, GenerateSettlementError> {
    match category {
        filament_semantic_value::catalog::Category::Refusal => Ok(GenerateTerminal::Refusal),
        filament_semantic_value::catalog::Category::Unsupported => {
            Ok(GenerateTerminal::Unsupported)
        }
        filament_semantic_value::catalog::Category::Incomplete => Ok(GenerateTerminal::Incomplete),
        filament_semantic_value::catalog::Category::InternalFailure => {
            Ok(GenerateTerminal::InternalFailure)
        }
        other => Err(GenerateSettlementError::UnexpectedCheckCategory(
            other.as_str(),
        )),
    }
}

/// A typed pre-generation settlement could not be written.
#[derive(Debug, thiserror::Error)]
pub enum GenerateSettlementError {
    /// The FR-331 disposition requires a diagnostic.
    #[error("a generate disposition must retain at least one diagnostic")]
    MissingDiagnostic,
    /// A check failure unexpectedly produced a non-terminal failure category.
    #[error("unexpected check-failure category `{0}`")]
    UnexpectedCheckCategory(&'static str),
    /// The typed front-end settlement helper received an operation other
    /// than check or package.
    #[error("a generate front-end failure must come from check or package")]
    UnexpectedPreparationOperation,
}

#[implements("FSpec-FR-834-AC-9")]
fn profile_closure_diagnostic(
    profile_use: &fsl_replay::spine::ProfileUseResult,
) -> fsl_replay::outcome::OutcomeDiagnostic {
    use fsl_replay::spine::ProfileClosureStatus;
    let (code, cause, message) = match &profile_use.closure {
        ProfileClosureStatus::Refused(
            fsl_semantics::library::profile_closure::ProfileClosureRefusal::MissingSelection(_),
        ) => (
            "unknown_profile",
            "unsupported-selection",
            "the selected protocol profile is not registered",
        ),
        ProfileClosureStatus::Refused(
            fsl_semantics::library::profile_closure::ProfileClosureRefusal::Dependency(refusal),
        ) => (
            refusal.code.as_str(),
            refusal.cause_tag.as_str(),
            "the selected protocol profile dependency closure was refused",
        ),
        ProfileClosureStatus::Refused(
            fsl_semantics::library::profile_closure::ProfileClosureRefusal::IncompatibleProtocolDependency,
        ) => (
            "unknown_profile",
            "wrong-selection-role",
            "the selected profile does not close over a protocol profile",
        ),
        _ => (
            "runtime_invariant",
            "established-invariant-broken",
            "a profile closure refusal did not retain a refused closure",
        ),
    };
    let details = serde_json::Map::from_iter([
        ("alias".to_owned(), Value::String(profile_use.alias.clone())),
        (
            "protocol".to_owned(),
            Value::String(profile_use.protocol.clone()),
        ),
        (
            "selected".to_owned(),
            profile_use
                .selected
                .as_ref()
                .map_or(Value::Null, |selected| Value::String(selected.clone())),
        ),
    ]);
    fsl_replay::outcome::OutcomeDiagnostic::new(Some(cause), code, None, message)
        .with_details(Some(details))
}

/// Successful or typed unsuccessful result of one selected item-target call.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenerateExecution {
    /// The item settlement.
    pub settlement: GenerateSettlement,
    /// Artifacts are retained only when the lifecycle's post-call checks pass.
    pub artifacts: Vec<GenerateArtifact>,
}

/// Strict package produced by the driver's prepare phase. FSL uses this
/// reader-owned view to resolve each requested claim before dispatch.
pub trait GeneratePrepared {
    /// The exact checked package returned by FSL's strict read in preparation.
    fn checked_package(&self) -> &filament_contract_model::CheckedPackageV2;

    /// Typed facts borrowed from the same source/package admission for the
    /// request item at `request_index`: exact package, claim, entry values,
    /// premises, initial cases and dependency closure. `None` is appropriate
    /// for items with no contract selection; a contract is never synthesized
    /// from the claim occurrence by FSL.
    fn claim_facts(&self, _request_index: usize) -> Option<GeneratePreparedClaimFacts<'_>> {
        None
    }
}

/// The executor's prepared subject, ordered selections and registered tools.
pub type GeneratePreparation<P> =
    Result<(P, Vec<GenerateSelection>, Vec<GenerateRegistryEntry>), GenerateSettlement>;

/// The FSL-owned callback boundary implemented by the driver.
pub trait GenerateExecutor {
    /// Driver-owned lowered package and complete ordered FR-290 plan.
    type Prepared: GeneratePrepared;

    /// Lower and select all items in request order before target dispatch.
    /// Every charged source admission, lowering and selection step polls the
    /// supplied cancellation token.
    fn prepare(
        &mut self,
        inputs: &mut GenerateAdmittedInputs,
        items: &[GenerateRequestItem],
        cancel: &Cancel,
    ) -> GeneratePreparation<Self::Prepared>;

    /// Invoke the selected backend for one item-target pair.
    fn generate_item(
        &mut self,
        prepared: &mut Self::Prepared,
        request_index: usize,
        item: &GenerateRequestItem,
        backend: &str,
        claim: &GenerateClaimContext,
    ) -> GenerateExecution;
}

/// Effective request limits for the FSL lifecycle adapter.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GenerateLimits {
    /// Maximum dispatched item-target calls.
    pub work_units: u64,
    /// Maximum exact artifact payload bytes across the run.
    pub output_bytes: u64,
}

impl Default for GenerateLimits {
    #[implements("FSpec-FR-834-AC-18")]
    fn default() -> Self {
        Self {
            work_units: DEFAULT_WORK_UNITS,
            output_bytes: DEFAULT_OUTPUT_BYTES,
        }
    }
}

/// A completed native-generate lifecycle and its schema-validated outcome.
#[derive(Clone, Debug)]
pub struct GenerateResult {
    /// FR-301 exit code from the aggregate result category.
    pub exit_code: u8,
    /// Canonical `filament-outcome/1` bytes.
    pub bytes: Vec<u8>,
    /// Strict-read outcome document.
    pub outcome: OutcomeDocumentRead,
}

/// A whole-request failure before a complete outcome can be constructed.
#[derive(Debug, thiserror::Error)]
pub enum GenerateRunFailure {
    /// Request admission failed.
    #[error(transparent)]
    Admission(#[from] GenerateAdmissionError),
    /// The request document could not be read. Keep the original typed cause
    /// so the command adapter can preserve its category and diagnostic.
    #[error("native-generate request could not be read: {0}")]
    InputAdmission(#[source] Box<super::RunCause>),
    /// The executor returned a malformed selection plan.
    #[error("the driver returned an invalid FR-290 selection plan")]
    SelectionPlan,
    /// The strict outcome reader refused the generated document.
    #[error("the generated outcome failed strict readback: {0}")]
    Outcome(#[from] fsl_replay::OutcomeReadError),
    /// A typed lifecycle settlement could not be assembled.
    #[error("the native-generate outcome could not be assembled: {0}")]
    Settlement(#[from] GenerateSettlementError),
    /// Canonical encoding failed.
    #[error("the generated outcome could not be encoded: {0}")]
    Encoding(#[from] fsl_foundation::canonical_json::CanonicalJsonError),
    /// The requested target already exists; it is left untouched.
    #[error("the output directory already exists: {path}")]
    OutputExists {
        /// The path whose existing entry was preserved.
        path: PathBuf,
    },
}

/// Run the ordered FSL lifecycle over an already-read native-generate
/// document. The driver adapter supplies preparation, the ordered provider
/// registry and generation only.
#[implements("FR-280-AC-12")]
pub fn generate<E: GenerateExecutor>(
    document: Value,
    inputs: GenerateAdmittedInputs,
    executor: &mut E,
    limits: GenerateLimits,
    output: Option<&Path>,
    cancel: &Cancel,
) -> Result<GenerateResult, GenerateRunFailure> {
    generate_admitted(
        GenerateRequest::admit(document)?,
        inputs,
        executor,
        limits,
        output,
        cancel,
    )
}

#[implements("FR-280-AC-12")]
#[implements("FSpec-FR-834-AC-5")]
#[implements("FSpec-FR-834-AC-8")]
#[implements("FSpec-FR-834-AC-10")]
#[implements("FSpec-FR-834-AC-12")]
#[implements("FSpec-FR-834-AC-13")]
#[implements("FSpec-FR-834-AC-14")]
#[implements("FSpec-FR-834-AC-16")]
fn generate_admitted<E: GenerateExecutor>(
    request: GenerateRequest,
    mut inputs: GenerateAdmittedInputs,
    executor: &mut E,
    limits: GenerateLimits,
    output: Option<&Path>,
    cancel: &Cancel,
) -> Result<GenerateResult, GenerateRunFailure> {
    if let Some(path) = output {
        match fs::symlink_metadata(path) {
            Ok(_) => {
                return Err(GenerateRunFailure::OutputExists {
                    path: path.to_path_buf(),
                })
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(source) => {
                return output_failure_result(request, Vec::new(), path, source);
            }
        }
    }
    let (mut prepared, mut selections, registry) =
        match executor.prepare(&mut inputs, &request.items, cancel) {
            Ok(prepared) => prepared,
            Err(settlement) => {
                let items = request
                    .items
                    .iter()
                    .enumerate()
                    .map(|(index, item)| outcome_item(index, item, &settlement, &[]))
                    .collect::<Vec<_>>();
                return strict_result_at(items, Vec::new(), Vec::new(), settlement.last_stage);
            }
        };
    if selections.len() != request.items.len() {
        return Err(GenerateRunFailure::SelectionPlan);
    }
    let rows = GeneratePackageRequirementRows::new(prepared.checked_package());
    let mut claim_contexts = Vec::with_capacity(request.items.len());
    let mut unsupported_claims: Vec<Option<UnsupportedClaim>> =
        Vec::with_capacity(request.items.len());
    for (index, item) in request.items.iter().enumerate() {
        let resolved = fsl_semantics::check::capability_from_wire(&item.kind)
            .map_err(|_| GenerateRunFailure::SelectionPlan)
            .map(|kind| rows.claim_target(&item.claim, kind));
        match resolved? {
            Ok((context, unsupported)) => {
                let kind = fsl_semantics::check::capability_from_wire(&item.kind)
                    .map_err(|_| GenerateRunFailure::SelectionPlan)?;
                let context = match prepared.claim_facts(index) {
                    Some(facts) => context.with_prepared_facts(facts, index),
                    None if kind
                        == filament_checked::model::capability::Capability::OperationContract =>
                    {
                        Err(GeneratePackageItemError::RouteContextUnavailable {
                            row_index: index,
                            field: "prepared operation-contract facts",
                        })
                    }
                    None => Ok(context),
                };
                match context {
                    Ok(context) => {
                        claim_contexts.push(Some(context));
                        unsupported_claims.push(unsupported);
                    }
                    Err(error) => {
                        selections[index] = GenerateSelection::Settled(
                            error.settlement_for_item(index, item, None),
                        );
                        claim_contexts.push(None);
                        unsupported_claims.push(None);
                    }
                }
            }
            Err(error) => {
                selections[index] =
                    GenerateSelection::Settled(error.settlement_for_item(index, item, None));
                claim_contexts.push(None);
                unsupported_claims.push(None);
            }
        }
    }
    drop(rows);
    let mut items = Vec::with_capacity(request.items.len());
    let mut output_files = Vec::new();
    let mut used_work = 0_u64;
    let mut used_bytes = 0_u64;
    let mut stopped: Option<GenerateSettlement> = None;
    let mut incomplete_item = false;
    'items: for (index, (item, selection)) in request.items.iter().zip(selections).enumerate() {
        if stopped.is_none() && cancel.poll() {
            stopped = Some(stopped_settlement(
                "incomplete",
                "incomplete",
                cancel.cause(),
            ));
        }
        if let Some(settlement) = &stopped {
            items.push(outcome_item(index, item, settlement, &[]));
            continue;
        }
        let settlement = match selection {
            GenerateSelection::Settled(settlement) => {
                incomplete_item |= settlement.result() == GenerateItemResult::Incomplete;
                outcome_item(index, item, &settlement, &[])
            }
            GenerateSelection::Selected { backend } => {
                if let Some(unsupported) = unsupported_claims[index].as_ref() {
                    items.push(outcome_item(
                        index,
                        item,
                        &unsupported.settlement(index, item, &backend),
                        &[],
                    ));
                    continue 'items;
                }
                if cancel.poll() {
                    let settlement = stopped_settlement("incomplete", "incomplete", cancel.cause());
                    stopped = Some(settlement.clone());
                    items.push(outcome_item(index, item, &settlement, &[]));
                    continue 'items;
                }
                let Some(next_work) = used_work.checked_add(1) else {
                    let settlement =
                        limit_settlement("generate.work_units", limits.work_units, u64::MAX);
                    stopped = Some(settlement.clone());
                    items.push(outcome_item(index, item, &settlement, &[]));
                    continue 'items;
                };
                if next_work > limits.work_units {
                    let settlement =
                        limit_settlement("generate.work_units", limits.work_units, next_work);
                    stopped = Some(settlement.clone());
                    items.push(outcome_item(index, item, &settlement, &[]));
                    continue 'items;
                }
                used_work = next_work;
                if cancel.poll() {
                    let settlement = stopped_settlement("incomplete", "incomplete", cancel.cause());
                    stopped = Some(settlement.clone());
                    items.push(outcome_item(index, item, &settlement, &[]));
                    continue 'items;
                }
                let claim = claim_contexts[index]
                    .as_ref()
                    .ok_or(GenerateRunFailure::SelectionPlan)?;
                if claim.requires_user_crate()
                    && item
                        .kani
                        .as_ref()
                        .is_some_and(|kani| kani.crate_path.is_none())
                {
                    let missing = fsl_replay::outcome::OutcomeDiagnostic::new(
                        Some("missing-member"),
                        fsl_foundation::Code::InvalidRequest.as_str(),
                        None,
                        "a linked operation proof requires the Kani crate member",
                    )
                    .with_details(Some(serde_json::Map::from_iter([(
                        "missing".to_owned(),
                        serde_json::json!(["/request/kani/crate"]),
                    )])));
                    let settlement =
                        GenerateSettlement::from_diagnostic(GenerateTerminal::Refusal, missing);
                    items.push(outcome_item(index, item, &settlement, &[]));
                    continue 'items;
                }
                let execution = executor.generate_item(&mut prepared, index, item, &backend, claim);
                if cancel.poll() {
                    let settlement = stopped_settlement("incomplete", "incomplete", cancel.cause());
                    stopped = Some(settlement.clone());
                    items.push(outcome_item(index, item, &settlement, &[]));
                    continue 'items;
                }
                incomplete_item |= execution.settlement.result() == GenerateItemResult::Incomplete;
                let successful = execution.settlement.result() == GenerateItemResult::Generated;
                if successful != !execution.artifacts.is_empty() {
                    let settlement = internal_invariant_settlement(
                        "only a generated item may own artifacts, and it must own at least one",
                    );
                    items.push(outcome_item(index, item, &settlement, &[]));
                    continue 'items;
                }
                if execution.artifacts.iter().any(|artifact| {
                    artifact.source_map.is_empty()
                        || artifact.source_map.iter().any(|entry| {
                            entry.node != claim.occurrence.node().to_string()
                                || entry.occurrence != claim.occurrence.to_string()
                                || entry.start > entry.end
                                || entry.end
                                    > u64::try_from(artifact.bytes.len()).unwrap_or(u64::MAX)
                        })
                }) {
                    let settlement = internal_invariant_settlement(
                        "generated artifact source map is not owned by the selected claim",
                    );
                    items.push(outcome_item(index, item, &settlement, &[]));
                    continue 'items;
                }
                if cancel.poll() {
                    let settlement = stopped_settlement("incomplete", "incomplete", cancel.cause());
                    stopped = Some(settlement.clone());
                    items.push(outcome_item(index, item, &settlement, &[]));
                    continue 'items;
                }
                let item_bytes = execution.artifacts.iter().try_fold(0_u64, |sum, artifact| {
                    let bytes = u64::try_from(artifact.bytes.len()).ok()?;
                    sum.checked_add(bytes)
                });
                let Some(item_bytes) = item_bytes else {
                    let settlement =
                        limit_settlement("generate.output_bytes", limits.output_bytes, u64::MAX);
                    stopped = Some(settlement.clone());
                    items.push(outcome_item(index, item, &settlement, &[]));
                    continue 'items;
                };
                let Some(next_bytes) = used_bytes.checked_add(item_bytes) else {
                    let settlement =
                        limit_settlement("generate.output_bytes", limits.output_bytes, u64::MAX);
                    stopped = Some(settlement.clone());
                    items.push(outcome_item(index, item, &settlement, &[]));
                    continue 'items;
                };
                if next_bytes > limits.output_bytes {
                    let settlement =
                        limit_settlement("generate.output_bytes", limits.output_bytes, next_bytes);
                    stopped = Some(settlement.clone());
                    items.push(outcome_item(index, item, &settlement, &[]));
                    continue 'items;
                }
                used_bytes = next_bytes;
                for (artifact_index, artifact) in execution.artifacts.iter().enumerate() {
                    output_files.push((index, artifact_index, artifact.bytes.clone()));
                }
                outcome_item(index, item, &execution.settlement, &execution.artifacts)
            }
        };
        items.push(settlement);
    }
    if cancel.poll() {
        return cancelled_result(&request, items, registry, cancel);
    }
    let result = strict_result(items.clone(), registry.clone(), Vec::new())?;
    if cancel.poll() {
        return cancelled_result(&request, items, registry, cancel);
    }
    if let Some(path) = output {
        if stopped.is_none()
            && !incomplete_item
            && !matches!(
                result.outcome.category(),
                "incomplete" | "refusal" | "internal-failure"
            )
        {
            if let Err(source) = publish_artifacts(path, &output_files, cancel) {
                if cancel.poll() {
                    return cancelled_result(&request, items, registry, cancel);
                }
                if source.kind() == std::io::ErrorKind::AlreadyExists {
                    return Err(GenerateRunFailure::OutputExists {
                        path: path.to_path_buf(),
                    });
                }
                return output_failure_result(request, registry, path, source);
            }
        }
    }
    Ok(result)
}

#[implements("FR-280-AC-12", "FSpec-FR-834-AC-13")]
fn cancelled_result(
    request: &GenerateRequest,
    mut items: Vec<fsl_replay::outcome::GenerateOutcomeItem>,
    registry: Vec<GenerateRegistryEntry>,
    cancel: &Cancel,
) -> Result<GenerateResult, GenerateRunFailure> {
    let settlement = stopped_settlement("incomplete", "incomplete", cancel.cause());
    if let Some(index) = items.len().checked_sub(1) {
        items[index] = outcome_item(index, &request.items[index], &settlement, &[]);
    }
    strict_result_with(items, registry, Vec::new())
}

/// Read, admit and settle a native-generate/1 request document.
#[implements("FR-280-AC-12")]
#[implements("FSpec-FR-834-AC-9")]
#[implements("FR-255-AC-16")]
#[implements("FR-287-AC-15")]
pub fn generate_bytes<E: GenerateExecutor>(
    directory: &Path,
    bytes: &[u8],
    executor: &mut E,
    caller_limits: &super::limits::CommandLimits,
    read_limits: RunLimits,
    output: Option<&Path>,
    cancel: &Cancel,
) -> Result<GenerateResult, GenerateRunFailure> {
    let mut request = GenerateRequest::read(bytes)?;
    request.resolve_kani_paths(directory);
    let limits = request.effective_limits(caller_limits)?;
    let inputs = match super::analyze::admit_generate_inputs(
        directory,
        &request.admission_document(),
        read_limits,
        caller_limits,
        cancel,
    ) {
        Ok(inputs) => inputs,
        Err(cause) => {
            let original = super::RunError::new(
                fsl_replay::Operation::Generate,
                cause,
                crate::Sources::from_sources([]),
            )
            .outcome_document();
            let terminal = terminal_for_category(original.category())?;
            let settlement =
                GenerateSettlement::from_diagnostics(terminal, original.diagnostics().to_vec())?;
            let items = request
                .items
                .iter()
                .enumerate()
                .map(|(index, item)| outcome_item(index, item, &settlement, &[]))
                .collect();
            return strict_result_at(
                items,
                Vec::new(),
                original.diagnostics().to_vec(),
                original.last_stage(),
            );
        }
    };
    let resolved_output = output.map(|path| {
        if path.is_absolute() {
            path.to_path_buf()
        } else {
            directory.join(path)
        }
    });
    generate_admitted(
        request,
        inputs,
        executor,
        limits,
        resolved_output.as_deref(),
        cancel,
    )
}

/// Read a native-generate request and resolve every selected path against the
/// request file's parent directory. The output destination is a CLI argument,
/// never a member of the request document.
#[implements("FR-280-AC-12")]
pub fn generate_from_path<E: GenerateExecutor>(
    request_path: &Path,
    output: Option<&Path>,
    executor: &mut E,
    caller_limits: &super::limits::CommandLimits,
    read_limits: RunLimits,
    cancel: &Cancel,
) -> Result<GenerateResult, GenerateRunFailure> {
    let bytes = super::read_file(request_path, read_limits.request_bytes)
        .map_err(|cause| GenerateRunFailure::InputAdmission(Box::new(cause)))?;
    let directory = request_path.parent().unwrap_or_else(|| Path::new("."));
    generate_bytes(
        directory,
        &bytes,
        executor,
        caller_limits,
        read_limits,
        output,
        cancel,
    )
}

#[implements("FR-280-AC-12")]
fn publish_artifacts(
    path: &Path,
    files: &[(usize, usize, Vec<u8>)],
    cancel: &Cancel,
) -> std::io::Result<()> {
    let poll = || {
        if cancel.poll() {
            Err(std::io::Error::from(std::io::ErrorKind::Interrupted))
        } else {
            Ok(())
        }
    };
    poll()?;
    if fs::symlink_metadata(path).is_ok() {
        return Err(std::io::Error::from(std::io::ErrorKind::AlreadyExists));
    }
    let name = path.file_name().ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "output path has no directory name",
        )
    })?;
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    let mut stage = PathBuf::new();
    let mut directory = false;
    for _ in 0..64 {
        poll()?;
        let mut stage_name = std::ffi::OsString::from(".");
        stage_name.push(name);
        stage_name.push(format!(
            ".writing-{}-{}",
            std::process::id(),
            NEXT_OUTPUT_STAGE.fetch_add(1, Ordering::Relaxed)
        ));
        stage = parent.join(stage_name);
        match fs::create_dir(&stage) {
            Ok(()) => {
                directory = true;
                break;
            }
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(error),
        }
    }
    if !directory {
        return Err(std::io::Error::from(std::io::ErrorKind::AlreadyExists));
    }
    let built = (|| {
        for (item, artifact, bytes) in files {
            poll()?;
            let parent = stage.join(format!("item-{item:06}"));
            fs::create_dir_all(&parent)?;
            let target = parent.join(format!("artifact-{artifact:06}"));
            let mut file = OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(target)?;
            file.write_all(bytes)?;
            poll()?;
            file.sync_all()?;
            poll()?;
        }
        if fs::symlink_metadata(path).is_ok() {
            return Err(std::io::Error::from(std::io::ErrorKind::AlreadyExists));
        }
        poll()?;
        rename_directory_noreplace(&stage, path)
    })();
    if built.is_err() {
        let _ = fs::remove_dir_all(&stage);
    }
    built
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[implements("FSpec-FR-834-AC-13")]
fn rename_directory_noreplace(stage: &Path, target: &Path) -> std::io::Result<()> {
    rustix::fs::renameat_with(
        rustix::fs::CWD,
        stage,
        rustix::fs::CWD,
        target,
        rustix::fs::RenameFlags::NOREPLACE,
    )
    .map_err(|error| std::io::Error::from_raw_os_error(error.raw_os_error()))
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
#[implements("FSpec-FR-834-AC-13")]
fn rename_directory_noreplace(_stage: &Path, _target: &Path) -> std::io::Result<()> {
    Err(std::io::Error::new(
        std::io::ErrorKind::Unsupported,
        "atomic no-replace directory publication is unsupported on this platform",
    ))
}

#[implements("FR-286-AC-44")]
fn outcome_item(
    index: usize,
    item: &GenerateRequestItem,
    settlement: &GenerateSettlement,
    artifacts: &[GenerateArtifact],
) -> fsl_replay::outcome::GenerateOutcomeItem {
    use fsl_replay::outcome::{
        GenerateArtifact as OutcomeArtifact, GenerateItemRecord, GenerateOutcomeItem,
    };
    let record = match &settlement.record {
        GenerateRecord::Backend { backend } => GenerateItemRecord::Backend {
            backend: backend.clone(),
        },
        GenerateRecord::RouteDisposition { diagnostic } => GenerateItemRecord::Disposition {
            diagnostic: Box::new(diagnostic.as_ref().clone()),
        },
        GenerateRecord::Diagnostics { first } => GenerateItemRecord::Disposition {
            diagnostic: Box::new(first.as_ref().clone()),
        },
    };
    let artifacts = artifacts
        .iter()
        .cloned()
        .map(|artifact| OutcomeArtifact::from_data(index, artifact))
        .collect();
    GenerateOutcomeItem::new(
        index,
        item.target,
        item.required,
        settlement.result(),
        record,
        settlement.diagnostics.clone(),
        artifacts,
    )
}

#[implements("FR-286-AC-44")]
fn strict_result(
    items: Vec<fsl_replay::outcome::GenerateOutcomeItem>,
    registry: Vec<GenerateRegistryEntry>,
    diagnostics: Vec<fsl_replay::outcome::OutcomeDiagnostic>,
) -> Result<GenerateResult, GenerateRunFailure> {
    strict_result_with(items, registry, diagnostics)
}

#[implements("FSpec-FR-834-AC-13")]
fn output_failure_result(
    request: GenerateRequest,
    registry: Vec<GenerateRegistryEntry>,
    path: &Path,
    source: std::io::Error,
) -> Result<GenerateResult, GenerateRunFailure> {
    let settlement = output_failure_settlement();
    let items = request
        .items
        .iter()
        .enumerate()
        .map(|(index, item)| outcome_item(index, item, &settlement, &[]))
        .collect();
    let diagnostic = fsl_replay::outcome::OutcomeDiagnostic::new(
        Some("output-failure"),
        "output-failure",
        None,
        format!(
            "could not publish generated artifacts at {}: {source}",
            path.display()
        ),
    );
    strict_result_at(
        items,
        registry,
        vec![diagnostic],
        Some(fsl_replay::OutcomeStage::S5),
    )
}

#[implements("FSpec-FR-834-AC-13")]
fn output_failure_settlement() -> GenerateSettlement {
    let diagnostic = fsl_replay::outcome::OutcomeDiagnostic::new(
        Some("output-failure"),
        "output-failure",
        None,
        "generated artifacts could not be published",
    );
    GenerateSettlement {
        result: GenerateItemResult::InternalFailure,
        record: GenerateRecord::RouteDisposition {
            diagnostic: Box::new(diagnostic.clone()),
        },
        diagnostics: vec![diagnostic],
        last_stage: None,
    }
}

fn internal_invariant_settlement(message: &str) -> GenerateSettlement {
    let diagnostic = fsl_replay::outcome::OutcomeDiagnostic::new(
        Some("established-invariant-broken"),
        "runtime_invariant",
        None,
        message,
    );
    GenerateSettlement {
        result: GenerateItemResult::InternalFailure,
        record: GenerateRecord::RouteDisposition {
            diagnostic: Box::new(diagnostic.clone()),
        },
        diagnostics: vec![diagnostic],
        last_stage: None,
    }
}

#[implements("FR-286-AC-44")]
fn strict_result_with(
    items: Vec<fsl_replay::outcome::GenerateOutcomeItem>,
    registry: Vec<GenerateRegistryEntry>,
    diagnostics: Vec<fsl_replay::outcome::OutcomeDiagnostic>,
) -> Result<GenerateResult, GenerateRunFailure> {
    strict_result_at(
        items,
        registry,
        diagnostics,
        Some(fsl_replay::OutcomeStage::S5),
    )
}

#[implements("FR-286-AC-44")]
fn strict_result_at(
    items: Vec<fsl_replay::outcome::GenerateOutcomeItem>,
    registry: Vec<GenerateRegistryEntry>,
    diagnostics: Vec<fsl_replay::outcome::OutcomeDiagnostic>,
    last_stage: Option<fsl_replay::OutcomeStage>,
) -> Result<GenerateResult, GenerateRunFailure> {
    let mut registry = registry;
    registry.sort_by(|left, right| left.backend.cmp(&right.backend));
    let registry = registry.iter().map(GenerateRegistryEntry::wire).collect();
    let document =
        fsl_replay::outcome::OutcomeDocument::from_generate_at(last_stage, items, registry)
            .with_diagnostics(diagnostics);
    let bytes = crate::outcome_format::outcome_document_bytes(&document)?;
    let outcome = read_outcome_document(&bytes)?;
    let exit_code = match outcome.category() {
        "success" => 0,
        "unsupported" => 21,
        "incomplete" => 22,
        "refusal" => 20,
        "internal-failure" => 30,
        _ => 22,
    };
    Ok(GenerateResult {
        exit_code,
        bytes,
        outcome,
    })
}

#[implements("FSpec-FR-834-AC-10")]
fn limit_settlement(setting: &str, limit: u64, value: u64) -> GenerateSettlement {
    let details = serde_json::Map::from_iter([
        ("setting".to_owned(), Value::String(setting.to_owned())),
        ("bound".to_owned(), Value::from(limit)),
        ("value".to_owned(), Value::from(value)),
    ]);
    let diagnostic = fsl_replay::outcome::OutcomeDiagnostic::new(
        Some("limit-reached"),
        "stage_limit_exceeded",
        None,
        "the generate stage exceeded its configured limit",
    )
    .with_details(Some(details));
    GenerateSettlement {
        result: GenerateItemResult::Incomplete,
        record: GenerateRecord::RouteDisposition {
            diagnostic: Box::new(diagnostic.clone()),
        },
        diagnostics: vec![diagnostic],
        last_stage: None,
    }
}

#[implements("FR-280-AC-12")]
fn stopped_settlement(
    result: &str,
    category: &str,
    cause: Option<CancelCause>,
) -> GenerateSettlement {
    let typed_result = match (result, category) {
        ("internal-failure", _) => GenerateItemResult::InternalFailure,
        ("refusal", _) => GenerateItemResult::Refusal,
        ("unsupported", _) => GenerateItemResult::Unsupported,
        _ => GenerateItemResult::Incomplete,
    };
    let diagnostic = fsl_replay::outcome::OutcomeDiagnostic::new(
        Some("cancelled"),
        "cancelled",
        None,
        "generation was cancelled",
    )
    .with_details(Some(serde_json::Map::from_iter([(
        "cause".to_owned(),
        Value::String(format!("{cause:?}")),
    )])));
    GenerateSettlement {
        result: typed_result,
        record: GenerateRecord::RouteDisposition {
            diagnostic: Box::new(diagnostic.clone()),
        },
        diagnostics: vec![diagnostic],
        last_stage: None,
    }
}

#[cfg(test)]
mod claim_route_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-255-AC-19")]
    #[test]
    fn unread_function_claim_message_omits_debug_refusal_payload() {
        let error = GeneratePackageItemError::FunctionClauseUnread {
            function: "Counter::step".to_owned(),
            reason: "the selected function claim is not a package form yet".to_owned(),
            native_join: None,
        };
        let message = error.to_string();
        assert!(message.contains("Counter::step"), "{message}");
        assert!(message.contains("not a package form yet"), "{message}");
        assert!(!message.contains("Unread"), "{message}");
        assert!(
            !message.contains('{') && !message.contains('}'),
            "{message}"
        );
    }

    const REQUEST: &str = r#"{"format":"native-generate/1","request":{"program":{"source":{"file":"input.fsl","authority":"test","identity":"input","document":"Input","formal_revision":1}},"kani":{"memory_bytes":1048576,"wall_clock_ms":0,"subject_path":"crate::subject","crate":"src/main.rs","unwind":1},"items":[{"claim":"Counter::step","kind":"temporal-satisfaction","target":"proof-harness"},{"claim":"Counter::step","kind":"temporal-satisfaction","target":"aot-crate"}]}}"#;

    const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile ep = \"filament.temporal.event-position.false-extension/v1\";\n\
        record Sample { ok: Boolean; }\n\
        temporal Unused using ep over (s: Sample) clock \"events\" on origin { always[0, 1] holds(s.ok) }\n";

    const PACKAGE_REQUEST: &str = r#"{"format":"native-generate/1","request":{"models":[],"package":{"directory":"handoff"},"items":[{"claim":"Unused","kind":"temporal-satisfaction","target":"aot-crate"},{"claim":"Unused","kind":"temporal-satisfaction","target":"runtime-monitor"}]}}"#;

    struct FakePrepared(filament_contract_model::CheckedPackageV2);

    impl GeneratePrepared for FakePrepared {
        fn checked_package(&self) -> &filament_contract_model::CheckedPackageV2 {
            &self.0
        }
    }

    struct FakeExecutor<'a> {
        cancel_in_callback: Option<&'a Cancel>,
        calls: usize,
    }

    fn package_request(directory: &Path) -> PathBuf {
        package_request_unit(directory, UNIT)
    }

    fn package_request_unit(directory: &Path, unit: &str) -> PathBuf {
        std::fs::write(directory.join("unit.native"), unit).expect("fixture source");
        let compile_request = json!({"format":"native-compile/1","request":{
            "models":[],
            "program":{"source":{"file":"unit.native","authority":"agent-ix",
                "identity":"test:requirements","document":"Requirements","formal_revision":1}},
            "clocks":{"events":{"kind":"event_position","sequence_authority":"events"}},
            "handoff":{"directory":"handoff","package_name":"test:requirements",
                "native_join":{"work_units":1099511627776_u64,"storage":16777216_u64}}
        }});
        let compile_path = directory.join("compile.json");
        std::fs::write(&compile_path, compile_request.to_string()).expect("compile request");
        super::super::compile(&crate::command::CompileRequest::new(&compile_path))
            .expect("the strict package fixture emits");
        let request_path = directory.join("generate.json");
        std::fs::write(&request_path, PACKAGE_REQUEST).expect("generate request");
        request_path
    }

    #[test]
    #[trace("FR-280-AC-12")]
    fn route_subject_flag_follows_the_admitted_model_or_protocol_subject() {
        let model = fsl_analyze::analyze::document::SubjectSelection::default();
        assert!(subject_is_model(&model));

        let protocol = fsl_analyze::analyze::document::SubjectSelection {
            protocol: Some(fsl_analyze::analyze::document::ProtocolSelection {
                protocol: "Orders::Placement".to_owned(),
                over: None,
                roles: std::collections::BTreeMap::new(),
                capacities: std::collections::BTreeMap::new(),
            }),
            ..Default::default()
        };
        assert!(!subject_is_model(&protocol));
    }

    #[test]
    #[trace("FR-280-AC-12")]
    fn generate_refinement_context_keeps_real_mapping_admission_and_typed_refusals() {
        use super::refinement_mapping_fixture as fixture;
        use fsl_package::AnalysisView;
        let kind = filament_checked::model::capability::Capability::TemporalSatisfaction;
        for open in [false, true] {
            let text = if open {
                fixture::cas_refines_counter_add()
            } else {
                fixture::cas_refines_counter()
            };
            let variant = if open {
                fixture::Variant::ADD
            } else {
                fixture::Variant::CAS
            };
            let world = fixture::World::with(variant, &text);
            let request = fsl_package::EmitRequest::fixture();
            let emitted = fsl_package::emit(world.package(), &request).unwrap();
            let read = fsl_package::read_evaluation_emission(
                world.package(),
                &emitted,
                fsl_semantics::library::LibraryName::new(emitted.package().name()).unwrap(),
                world.package_provision(),
                fsl_package_base::V2ReadLimits::fixture(),
                fsl_package_base::EmitLimits::fixture(),
                fsl_package::SourceWitnessSupplier::new(&emitted),
            )
            .unwrap();
            let admitted = read.admitted();
            let mut budget = fsl_package_base::V2ReadLimits::fixture().native_join_budget();
            let identities = fsl_package::identity_rows(&emitted, admitted, &mut budget).unwrap();
            let equality = fsl_package::equality_witness(&emitted, admitted, &mut budget).unwrap();
            let bare = fsl_package::BarePackage::new(admitted)
                .with_supply(
                    fsl_package::BareSupply {
                        identities: &identities,
                        equality: Some(&equality),
                    },
                    &mut budget,
                )
                .unwrap();
            let input = fsl_eval::simulation::model::PackageModelInput::of(
                &bare,
                world.package_provision(),
                fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            )
            .unwrap();
            let rows =
                GeneratePackageRequirementRows::with_supply(admitted, &identities, Some(&equality));
            let row_index = rows.row_index_for_claim("CasRefinesCounter", kind).unwrap();
            let subject = fsl_analyze::analyze::document::SubjectSelection::default();
            let unsupplied = GeneratePackageRequirementRows::new(admitted);
            assert!(
                matches!(unsupplied.candidate_context(row_index, &subject, Some(&input), None, &mut budget, 1_048_576),
                Err(GeneratePackageItemError::RouteContextUnavailable { row_index: at,
                    field: "admitted identity rows for refinement selection" }) if at == row_index)
            );
            assert!(
                matches!(rows.candidate_context(row_index, &subject, None, None, &mut budget, 1_048_576),
                Err(GeneratePackageItemError::RouteContextUnavailable { row_index: at,
                    field: "admitted package model input for refinement selection" }) if at == row_index)
            );
            let result = rows.candidate_context(
                row_index,
                &subject,
                Some(&input),
                None,
                &mut budget,
                1_048_576,
            );
            if open {
                assert!(
                    matches!(result, Err(GeneratePackageItemError::RouteContextRefused { row_index: at,
                    field: "refinement model mapping" }) if at == row_index)
                );
                let row = rows.rows().nth(row_index).unwrap().1;
                let view = bare.refinement_with_fairness(&row.claim).unwrap();
                assert!(
                    fsl_analyze::read_package_refinement(
                        view,
                        &bare,
                        &input,
                        fsl_replay::OpenArgumentRows::Admit
                    )
                    .is_ok(),
                    "the authored open mapping is otherwise admitted"
                );
                let view = bare.refinement_with_fairness(&row.claim).unwrap();
                assert!(matches!(
                    fsl_analyze::read_package_refinement(
                        view,
                        &bare,
                        &input,
                        fsl_replay::OpenArgumentRows::Refuse
                    ),
                    Err(fsl_replay::PackageRefinementRefusal::Unsupported(
                        "open step arguments"
                    ))
                ));
            } else {
                let context = result.expect("the supplied producer mapping is admitted");
                assert_eq!(context.requirements().kind(), kind);
                assert!(context.requirements().model_subject());
                assert!(matches!(
                    context.requirements().property_form(),
                    Some(
                        filament_semantic_value::fairness::PropertyForm::Refinement {
                            liveness: true
                        }
                    )
                ));
                let mut denied = filament_contract_model::NativeJoinBudget::new(7, 1_048_576);
                denied
                    .accounted_charge(
                        filament_contract_model::NativeJoinChargeKind::Work,
                        7,
                        filament_contract_model::NativeJoinLocus {
                            source: filament_contract_model::NativeJoinLocusSource::AdapterRow(
                                row_index,
                            ),
                            form: "generate-refinement-prefix",
                        },
                    )
                    .unwrap();
                let error = rows
                    .candidate_context(
                        row_index,
                        &subject,
                        Some(&input),
                        None,
                        &mut denied,
                        1_048_576,
                    )
                    .err()
                    .expect("the original native join allowance is exhausted");
                assert!(
                    matches!(error, GeneratePackageItemError::NativeJoin { row_index: at,
                    field: "refinement identity supply", ref failure } if at == row_index && failure.limit().is_some()),
                    "{error:?}"
                );
                assert_eq!(denied.work_limit(), 7);
                assert_eq!(denied.consumed().work, 7);
                assert_eq!(
                    denied.first_unpaid().unwrap().kind,
                    filament_contract_model::NativeJoinChargeKind::Work
                );
            }
        }
    }

    #[test]
    #[trace("FR-280-AC-12")]
    #[trace("FR-255-AC-60")]
    #[trace("FSpec-FR-834-AC-18")]
    fn request_generate_limits_use_direct_dotted_members_and_refuse_cli_duplicates() {
        let mut document: Value = serde_json::from_str(REQUEST).unwrap();
        document["request"]["limits"] = json!({
            "generate.work_units": 7,
            "generate.output_bytes": 99,
        });
        let request = GenerateRequest::admit(document).expect("direct dotted limits are admitted");
        let caller = super::super::limits::CommandLimits::generate();
        assert_eq!(
            request.effective_limits(&caller).unwrap(),
            GenerateLimits {
                work_units: 7,
                output_bytes: 99,
            }
        );

        let mut caller = super::super::limits::CommandLimits::generate();
        caller
            .set(
                fsl_foundation::SettingName::Stage(fsl_foundation::Setting::GenerateWorkUnits),
                8,
            )
            .unwrap();
        let duplicate = request.effective_limits(&caller).unwrap_err();
        assert_eq!(duplicate.pointer, "/request/limits/generate.work_units");

        let mut nested: Value = serde_json::from_str(REQUEST).unwrap();
        nested["request"]["limits"] = json!({"generate": {"work_units": 7}});
        let nested = GenerateRequest::admit(nested).unwrap_err();
        assert_eq!(nested.pointer, "/request/limits/generate");
    }

    #[test]
    #[trace("FR-280-AC-12")]
    fn an_unreadable_request_preserves_its_typed_io_cause() {
        let directory = tempfile::tempdir().expect("temporary directory");
        let path = directory.path().join("missing.json");
        let mut executor = FakeExecutor {
            cancel_in_callback: None,
            calls: 0,
        };
        let error = generate_from_path(
            &path,
            None,
            &mut executor,
            &super::super::limits::CommandLimits::generate(),
            super::RunLimits::default(),
            &Cancel::new(),
        )
        .expect_err("missing request file is a typed I/O failure");
        assert!(matches!(
            error,
            GenerateRunFailure::InputAdmission(cause) if matches!(*cause, super::super::RunCause::Io { .. })
        ));
        assert_eq!(executor.calls, 0);
    }

    fn run_fake(
        executor: &mut FakeExecutor<'_>,
        limits: GenerateLimits,
        output: Option<&Path>,
        cancel: &Cancel,
    ) -> Result<GenerateResult, GenerateRunFailure> {
        let directory = tempfile::tempdir().expect("fixture directory");
        let request_path = package_request(directory.path());
        let mut caller_limits = super::super::limits::CommandLimits::generate();
        caller_limits
            .set(
                fsl_foundation::SettingName::Stage(fsl_foundation::Setting::GenerateWorkUnits),
                limits.work_units,
            )
            .expect("valid work limit");
        caller_limits
            .set(
                fsl_foundation::SettingName::Stage(fsl_foundation::Setting::GenerateOutputBytes),
                limits.output_bytes,
            )
            .expect("valid byte limit");
        generate_from_path(
            &request_path,
            output,
            executor,
            &caller_limits,
            super::RunLimits::default(),
            cancel,
        )
    }

    impl GenerateExecutor for FakeExecutor<'_> {
        type Prepared = FakePrepared;

        fn prepare(
            &mut self,
            inputs: &mut GenerateAdmittedInputs,
            items: &[GenerateRequestItem],
            _cancel: &Cancel,
        ) -> Result<
            (
                Self::Prepared,
                Vec<GenerateSelection>,
                Vec<GenerateRegistryEntry>,
            ),
            GenerateSettlement,
        > {
            let GenerateAdmittedInputs::Package(package) = inputs else {
                panic!("the fixture exercises the strictly admitted package route")
            };
            Ok((
                FakePrepared(package.package().clone()),
                items
                    .iter()
                    .map(|_| GenerateSelection::Selected {
                        backend: "en-1".to_owned(),
                    })
                    .collect(),
                vec![GenerateRegistryEntry {
                    backend: fsl_foundation::BackendId::new("en-1"),
                    tool: fsl_analyze::analyze::BackendTool::new("test-driver", "1")
                        .expect("tool metadata is valid"),
                }],
            ))
        }

        fn generate_item(
            &mut self,
            _prepared: &mut Self::Prepared,
            _request_index: usize,
            item: &GenerateRequestItem,
            backend: &str,
            claim: &GenerateClaimContext,
        ) -> GenerateExecution {
            self.calls += 1;
            if let Some(cancel) = self.cancel_in_callback {
                cancel.cancel(CancelCause::Requested);
            }
            GenerateExecution {
                settlement: GenerateSettlement::generated(backend),
                artifacts: vec![GenerateArtifact {
                    kind: match item.target {
                        GenerateTarget::ProofHarness => "proof-harness",
                        GenerateTarget::AotCrate => "aot-crate",
                        GenerateTarget::RuntimeMonitor => "runtime-monitor",
                    }
                    .to_owned(),
                    identity: format!("sq/{:?}", item.target),
                    bytes: b"generated bytes".to_vec(),
                    source_map: vec![GenerateSourceMapEntry::whole_artifact(
                        claim.occurrence(),
                        b"generated bytes".len(),
                    )],
                }],
            }
        }
    }

    #[test]
    #[trace("FR-280-AC-12")]
    #[trace("FSpec-FR-834-AC-10")]
    #[trace("FR-286-AC-44")]
    fn a_one_unit_limit_stops_before_the_second_item_target_call() {
        let cancel = Cancel::new();
        let mut executor = FakeExecutor {
            cancel_in_callback: None,
            calls: 0,
        };
        let result = run_fake(
            &mut executor,
            GenerateLimits {
                work_units: 1,
                output_bytes: 1024,
            },
            None,
            &cancel,
        )
        .expect("the limit is an item settlement");
        assert_eq!(executor.calls, 1);
        assert_eq!(result.outcome.operation(), fsl_replay::Operation::Generate);
        assert_eq!(result.outcome.items().len(), 2);
        assert_eq!(result.outcome.items()[0]["result"], "generated");
        assert_eq!(
            result.outcome.items()[0]["artifacts"]
                .as_array()
                .unwrap()
                .len(),
            1
        );
        assert_eq!(result.outcome.items()[1]["result"], "incomplete");
        assert!(result.outcome.items()[1]["artifacts"]
            .as_array()
            .unwrap()
            .is_empty());
        assert!(result.outcome.artifacts().is_empty());
        assert_eq!(result.exit_code, 22);
    }

    #[test]
    #[trace("FR-280-AC-12")]
    #[trace("FSpec-FR-834-AC-13")]
    #[trace("FR-286-AC-44")]
    fn cancellation_during_the_callback_discards_its_returned_artifact() {
        let directory = tempfile::tempdir().expect("temporary directory");
        let target = directory.path().join("artifacts");
        let cancel = Cancel::new();
        let mut executor = FakeExecutor {
            cancel_in_callback: Some(&cancel),
            calls: 0,
        };
        let result = run_fake(
            &mut executor,
            GenerateLimits::default(),
            Some(&target),
            &cancel,
        )
        .expect("cancellation settles the current item");
        assert_eq!(executor.calls, 1);
        assert_eq!(result.outcome.items()[0]["result"], "incomplete");
        assert!(result.outcome.items()[0]["artifacts"]
            .as_array()
            .unwrap()
            .is_empty());
        assert_eq!(result.outcome.items()[1]["result"], "incomplete");
        assert!(result.outcome.items()[1]["artifacts"]
            .as_array()
            .unwrap()
            .is_empty());
        assert!(!target.exists());
        assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 0);
    }

    #[test]
    #[trace("FR-280-AC-12")]
    fn an_existing_output_symlink_is_refused_before_preparation() {
        let directory = tempfile::tempdir().expect("temporary directory");
        let target = directory.path().join("artifacts");
        #[cfg(unix)]
        std::os::unix::fs::symlink("missing-target", &target).expect("symlink");
        let cancel = Cancel::new();
        let mut executor = FakeExecutor {
            cancel_in_callback: None,
            calls: 0,
        };
        let error = run_fake(
            &mut executor,
            GenerateLimits::default(),
            Some(&target),
            &cancel,
        )
        .expect_err("the existing symlink is refused");
        assert!(matches!(error, GenerateRunFailure::OutputExists { .. }));
        assert_eq!(executor.calls, 0);
        assert!(std::fs::symlink_metadata(&target).is_ok());
    }

    #[test]
    #[trace("FR-280-AC-12")]
    fn an_existing_output_file_or_directory_is_refused_before_preparation() {
        let directory = tempfile::tempdir().expect("temporary directory");
        for (name, create) in [("file", 0_u8), ("directory", 1_u8)] {
            let target = directory.path().join(name);
            if create == 0 {
                std::fs::write(&target, b"keep").expect("existing output file");
            } else {
                std::fs::create_dir(&target).expect("existing output directory");
            }
            let cancel = Cancel::new();
            let mut executor = FakeExecutor {
                cancel_in_callback: None,
                calls: 0,
            };
            let error = run_fake(
                &mut executor,
                GenerateLimits::default(),
                Some(&target),
                &cancel,
            )
            .expect_err("existing output is refused");
            assert!(matches!(error, GenerateRunFailure::OutputExists { .. }));
            assert_eq!(executor.calls, 0);
            if create == 0 {
                assert_eq!(std::fs::read(&target).unwrap(), b"keep");
            } else {
                assert_eq!(std::fs::read_dir(&target).unwrap().count(), 0);
            }
        }
    }

    #[test]
    #[trace("FR-280-AC-12")]
    fn a_staging_write_failure_is_a_typed_internal_failure_without_partial_artifacts() {
        let directory = tempfile::tempdir().expect("temporary directory");
        let target = directory.path().join("missing-parent/artifacts");
        let cancel = Cancel::new();
        let mut executor = FakeExecutor {
            cancel_in_callback: None,
            calls: 0,
        };
        let result = run_fake(
            &mut executor,
            GenerateLimits::default(),
            Some(&target),
            &cancel,
        )
        .expect("a write failure is a typed outcome");
        assert_eq!(executor.calls, 2);
        assert_eq!(result.exit_code, 30);
        assert_eq!(result.outcome.category(), "internal-failure");
        assert_eq!(result.outcome.diagnostics()[0]["code"], "output-failure");
        assert!(result
            .outcome
            .items()
            .iter()
            .all(|item| item["artifacts"].as_array().unwrap().is_empty()));
        assert!(!target.exists());
        assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 0);
    }

    #[test]
    #[trace("FR-280-AC-12")]
    fn atomic_directory_publish_does_not_replace_a_late_empty_directory() {
        let directory = tempfile::tempdir().expect("temporary directory");
        let stage = directory.path().join("staging");
        let target = directory.path().join("artifacts");
        std::fs::create_dir(&stage).expect("staging directory");
        std::fs::write(stage.join("artifact"), b"staged").expect("staged bytes");
        std::fs::create_dir(&target).expect("racing empty target");
        let error = rename_directory_noreplace(&stage, &target)
            .expect_err("atomic no-replace refuses the target");
        assert_eq!(error.kind(), std::io::ErrorKind::AlreadyExists);
        assert!(stage.join("artifact").exists());
        assert_eq!(std::fs::read_dir(&target).unwrap().count(), 0);
    }

    #[test]
    #[trace("FR-280-AC-12")]
    #[trace("FR-286-AC-44", "FSpec-FR-834-AC-12", "FSpec-FR-331-AC-37")]
    fn generated_files_are_published_only_after_a_complete_outcome() {
        let directory = tempfile::tempdir().expect("temporary directory");
        let target = directory.path().join("artifacts");
        let cancel = Cancel::new();
        let mut executor = FakeExecutor {
            cancel_in_callback: None,
            calls: 0,
        };
        let result = run_fake(
            &mut executor,
            GenerateLimits::default(),
            Some(&target),
            &cancel,
        )
        .expect("artifacts publish after strict outcome readback");
        assert_eq!(
            result.outcome.registry().unwrap()[0]["tool"],
            json!({"name":"test-driver", "version":"1"})
        );
        GenerateRegistryEntry::read(&result.outcome.registry().unwrap()[0])
            .expect("the registry owner's strict reader accepts its writer");
        assert_eq!(result.exit_code, 0);
        assert_eq!(executor.calls, 2);
        assert_eq!(result.outcome.items().len(), 2);
        assert_eq!(result.outcome.items()[0]["request_index"], 0);
        assert_eq!(result.outcome.items()[0]["target"], "aot-crate");
        assert_eq!(result.outcome.items()[0]["required"], true);
        assert_eq!(result.outcome.items()[0]["result"], "generated");
        assert_eq!(
            result.outcome.items()[0]["artifacts"][0]["bytes"],
            "Z2VuZXJhdGVkIGJ5dGVz"
        );
        let source_map = &result.outcome.items()[0]["artifacts"][0]["source_map"][0];
        assert!(!source_map["node"].as_str().unwrap().is_empty());
        assert!(!source_map["occurrence"].as_str().unwrap().is_empty());
        assert_eq!(source_map["start"], 0);
        assert_eq!(source_map["end"], b"generated bytes".len());
        assert!(result.outcome.artifacts().is_empty());
        assert_eq!(
            std::fs::read(target.join("item-000000/artifact-000000")).unwrap(),
            b"generated bytes"
        );
        assert_eq!(
            std::fs::read(target.join("item-000001/artifact-000000")).unwrap(),
            b"generated bytes"
        );
        assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 1);
    }

    #[test]
    #[trace("FR-286-AC-44")]
    fn strict_reader_rejects_incomplete_or_unknown_generate_members() {
        let cancel = Cancel::new();
        let mut executor = FakeExecutor {
            cancel_in_callback: None,
            calls: 0,
        };
        let result = run_fake(&mut executor, GenerateLimits::default(), None, &cancel)
            .expect("the generated result is schema-valid");
        for (member, invalid) in [("artifacts", json!([{}])), ("result", json!({}))] {
            let mut document: Value = serde_json::from_slice(&result.bytes).unwrap();
            document[member] = invalid;
            assert!(read_outcome_document(
                &fsl_foundation::canonical_json::encode(&document).unwrap()
            )
            .is_err());
        }
        let mut document: Value = serde_json::from_slice(&result.bytes).unwrap();
        document.as_object_mut().unwrap().remove("aggregate");
        let bytes = fsl_foundation::canonical_json::encode(&document).unwrap();
        assert!(read_outcome_document(&bytes).is_err());

        let mut document: Value = serde_json::from_slice(&result.bytes).unwrap();
        document["items"][0]["artifacts"][0]
            .as_object_mut()
            .unwrap()
            .remove("source_map");
        let bytes = fsl_foundation::canonical_json::encode(&document).unwrap();
        assert!(read_outcome_document(&bytes).is_err());

        let mut document: Value = serde_json::from_slice(&result.bytes).unwrap();
        document["items"][0]["unexpected"] = Value::Null;
        let bytes = fsl_foundation::canonical_json::encode(&document).unwrap();
        assert!(read_outcome_document(&bytes).is_err());
    }

    #[test]
    #[trace("FR-280-AC-12")]
    fn incomplete_runs_leave_no_output_directory_or_staging_directory() {
        let directory = tempfile::tempdir().expect("temporary directory");
        let target = directory.path().join("artifacts");
        let cancel = Cancel::new();
        let mut executor = FakeExecutor {
            cancel_in_callback: None,
            calls: 0,
        };
        let result = run_fake(
            &mut executor,
            GenerateLimits {
                work_units: 1,
                output_bytes: 1024,
            },
            Some(&target),
            &cancel,
        )
        .expect("incomplete generation is a typed outcome");
        assert_eq!(result.exit_code, 22);
        assert!(!target.exists());
        assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 0);
    }

    #[test]
    #[trace("FR-280-AC-12")]
    fn output_byte_limit_discards_the_current_item_artifacts() {
        let cancel = Cancel::new();
        let mut executor = FakeExecutor {
            cancel_in_callback: None,
            calls: 0,
        };
        let result = run_fake(
            &mut executor,
            GenerateLimits {
                work_units: 4,
                output_bytes: 14,
            },
            None,
            &cancel,
        )
        .expect("output limit is a typed item settlement");
        assert_eq!(executor.calls, 1);
        assert_eq!(result.outcome.items()[0]["result"], "incomplete");
        assert!(result.outcome.items()[0]["artifacts"]
            .as_array()
            .unwrap()
            .is_empty());
        assert_eq!(result.outcome.items()[1]["result"], "incomplete");
        assert_eq!(result.exit_code, 22);
    }
    #[test]
    #[trace("FSpec-FR-834-AC-3", "FSpec-FR-834-AC-4", "FSpec-FR-834-AC-11")]
    fn malformed_requests_refuse_before_input_or_executor_admission() {
        let original: Value = serde_json::from_str(PACKAGE_REQUEST).unwrap();
        let mut cases = Vec::new();
        let mut both = original.clone();
        both["request"]["program"] = json!({});
        cases.push(both);
        let mut neither = original.clone();
        neither["request"]
            .as_object_mut()
            .unwrap()
            .remove("package");
        cases.push(neither);
        for (member, value) in [
            ("items", json!([])),
            ("items", Value::Null),
            ("provider_config", json!({})),
            ("provider_limits", json!({})),
        ] {
            let mut value_document = original.clone();
            value_document["request"][member] = value;
            cases.push(value_document);
        }
        for (member, value) in [
            ("claim", Value::Null),
            ("kind", json!("not-a-capability")),
            ("target", json!("not-a-target")),
            ("extra", json!(true)),
            ("required", json!("true")),
        ] {
            let mut value_document = original.clone();
            value_document["request"]["items"][0][member] = value;
            cases.push(value_document);
        }
        for member in ["claim", "kind", "target"] {
            let mut missing = original.clone();
            missing["request"]["items"][0]
                .as_object_mut()
                .unwrap()
                .remove(member);
            cases.push(missing);
        }
        let mut wrong_format = original.clone();
        wrong_format["format"] = json!("native-analyze/1");
        cases.push(wrong_format);
        let mut extra_outer = original.clone();
        extra_outer["extra"] = json!(0);
        cases.push(extra_outer);
        cases.push(json!({"format":"native-generate/1"}));
        cases.push(json!({"format":"native-generate/1","request":[]}));
        let directory = tempfile::tempdir().unwrap();
        for document in cases {
            let mut executor = FakeExecutor {
                cancel_in_callback: None,
                calls: 0,
            };
            let result = generate_bytes(
                directory.path(),
                &serde_json::to_vec(&document).unwrap(),
                &mut executor,
                &super::super::limits::CommandLimits::generate(),
                RunLimits::default(),
                None,
                &Cancel::new(),
            );
            assert!(
                matches!(result, Err(GenerateRunFailure::Admission(_))),
                "{document}: {result:?}"
            );
            assert_eq!(executor.calls, 0);
        }
        assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 0);
        assert!(GenerateRequest::read(
            br#"{"format":"native-generate/1","request":{"package":{},"items":[],"items":[]}}"#
        )
        .is_err());
    }

    #[test]
    #[trace("FSpec-FR-834-AC-18")]
    fn generation_limits_preserve_defaults_and_refuse_every_non_safe_positive_kind() {
        let original: Value = serde_json::from_str(PACKAGE_REQUEST).unwrap();
        let defaults = GenerateRequest::admit(original.clone())
            .unwrap()
            .effective_limits(&super::super::limits::CommandLimits::generate())
            .unwrap();
        assert_eq!(
            defaults,
            GenerateLimits {
                work_units: 16777216,
                output_bytes: 16777216
            }
        );
        for member in ["generate.work_units", "generate.output_bytes"] {
            for value in [
                json!(0),
                json!(-1),
                json!(1.5),
                json!("1"),
                json!(true),
                Value::Null,
                json!(9007199254740992_u64),
            ] {
                let mut document = original.clone();
                document["request"]["limits"] = json!({(member): value});
                let failure = GenerateRequest::admit(document).unwrap_err();
                assert_eq!(failure.pointer, format!("/request/limits/{member}"));
            }
        }
    }

    #[test]
    #[trace("FSpec-FR-834-AC-19", "FSpec-FR-834-AC-20")]
    fn proof_items_share_only_the_explicit_validated_kani_context() {
        let mut document: Value = serde_json::from_str(REQUEST).unwrap();
        document["request"]["items"][1]["target"] = json!("proof-harness");
        let request = GenerateRequest::admit(document.clone()).unwrap();
        let expected = GenerateKaniContext {
            memory_bytes: 1048576,
            wall_clock_ms: 0,
            subject_path: "crate::subject".into(),
            authored_crate: Some("src/main.rs".into()),
            crate_path: None,
            unwind: Some(1),
        };
        assert_eq!(request.items[0].kani.as_ref(), Some(&expected));
        assert_eq!(request.items[1].kani.as_ref(), Some(&expected));
        for (member, value) in [
            ("memory_bytes", json!(0)),
            ("wall_clock_ms", json!(-1)),
            ("subject_path", json!("")),
            ("unwind", json!(0)),
            ("unwind", json!(1025)),
            ("crate", json!("/absolute/crate.rs")),
            ("extra", json!(1)),
        ] {
            let mut malformed = document.clone();
            malformed["request"]["kani"][member] = value;
            assert!(GenerateRequest::admit(malformed).is_err());
        }
        let mut absolute_crate = document.clone();
        absolute_crate["request"]["kani"]["crate"] = json!("/absolute/crate.rs");
        let refusal = GenerateRequest::admit(absolute_crate).unwrap_err();
        assert_eq!(refusal.pointer, "/request/kani/crate");
        assert_eq!(refusal.message, "must be a nonempty relative path");
        document["request"].as_object_mut().unwrap().remove("kani");
        assert_eq!(
            GenerateRequest::admit(document).unwrap_err().pointer,
            "/request/kani"
        );
        let mut non_proof: Value = serde_json::from_str(PACKAGE_REQUEST).unwrap();
        non_proof["request"]["kani"] = json!({});
        assert_eq!(
            GenerateRequest::admit(non_proof).unwrap_err().pointer,
            "/request/kani"
        );
    }

    struct SettlingExecutor {
        inner: FakeExecutor<'static>,
        settled_from: usize,
        prepared: usize,
    }

    impl GenerateExecutor for SettlingExecutor {
        type Prepared = FakePrepared;
        fn prepare(
            &mut self,
            inputs: &mut GenerateAdmittedInputs,
            items: &[GenerateRequestItem],
            cancel: &Cancel,
        ) -> Result<
            (
                Self::Prepared,
                Vec<GenerateSelection>,
                Vec<GenerateRegistryEntry>,
            ),
            GenerateSettlement,
        > {
            self.prepared += 1;
            let (prepared, mut plan, registry) = self.inner.prepare(inputs, items, cancel)?;
            for selection in plan.iter_mut().skip(self.settled_from) {
                *selection = GenerateSelection::Settled(GenerateSettlement::from_diagnostic(
                    GenerateTerminal::Unsupported,
                    fsl_replay::outcome::OutcomeDiagnostic::new(
                        Some("unsupported-requested-capability"),
                        "unsupported_projection",
                        None,
                        "the fixture port has no target emitter",
                    ),
                ));
            }
            Ok((prepared, plan, registry))
        }
        fn generate_item(
            &mut self,
            prepared: &mut Self::Prepared,
            index: usize,
            item: &GenerateRequestItem,
            backend: &str,
            claim: &GenerateClaimContext,
        ) -> GenerateExecution {
            self.inner
                .generate_item(prepared, index, item, backend, claim)
        }
    }

    #[test]
    #[trace("FSpec-FR-834-AC-19", "FSpec-FR-834-AC-20")]
    fn kani_crate_is_optional_and_resolves_from_the_request_directory() {
        let mut document: Value = serde_json::from_str(REQUEST).unwrap();
        document["request"]["items"][1]["target"] = json!("proof-harness");
        document["request"]["kani"]
            .as_object_mut()
            .unwrap()
            .remove("unwind");
        let mut request = GenerateRequest::admit(document).unwrap();
        let kani = request.items[0].kani.as_ref().unwrap();
        assert_eq!(kani.authored_crate.as_deref(), Some("src/main.rs"));
        assert_eq!(kani.crate_path, None);
        assert_eq!(kani.unwind, None, "absent selects the toolchain default");
        request.resolve_kani_paths(std::path::Path::new("/work/request"));
        assert_eq!(
            request.items[0]
                .kani
                .as_ref()
                .unwrap()
                .crate_path
                .as_deref(),
            Some(std::path::Path::new("/work/request/src/main.rs"))
        );
    }

    #[test]
    #[trace(
        "FSpec-FR-834-AC-5",
        "FSpec-FR-834-AC-8",
        "FSpec-FR-834-AC-14",
        "FSpec-FR-834-AC-16"
    )]
    fn ordered_settlements_preserve_siblings_completeness_and_empty_output() {
        let directory = tempfile::tempdir().unwrap();
        let request_path = package_request(directory.path());
        let original: Value = serde_json::from_str(PACKAGE_REQUEST).unwrap();
        for required in [true, false] {
            let mut document = original.clone();
            document["request"]["items"][1]["required"] = json!(required);
            let mut executor = SettlingExecutor {
                inner: FakeExecutor {
                    cancel_in_callback: None,
                    calls: 0,
                },
                settled_from: 1,
                prepared: 0,
            };
            let result = generate_bytes(
                directory.path(),
                &serde_json::to_vec(&document).unwrap(),
                &mut executor,
                &super::super::limits::CommandLimits::generate(),
                RunLimits::default(),
                None,
                &Cancel::new(),
            )
            .unwrap();
            assert_eq!(executor.prepared, 1);
            assert_eq!(executor.inner.calls, 1);
            assert_eq!(result.exit_code, 21);
            assert_eq!(result.outcome.items()[0]["result"], "generated");
            assert_eq!(result.outcome.items()[1]["result"], "unsupported");
            assert!(result.outcome.items()[1]["artifacts"]
                .as_array()
                .unwrap()
                .is_empty());
            assert_eq!(
                result.outcome.aggregate().unwrap()["status"],
                if required { "incomplete" } else { "complete" }
            );
        }
        let mut missing = original.clone();
        missing["request"]["items"][0]["claim"] = json!("Absent");
        let mut executor = SettlingExecutor {
            inner: FakeExecutor {
                cancel_in_callback: None,
                calls: 0,
            },
            settled_from: 0,
            prepared: 0,
        };
        let result = generate_bytes(
            directory.path(),
            &serde_json::to_vec(&missing).unwrap(),
            &mut executor,
            &super::super::limits::CommandLimits::generate(),
            RunLimits::default(),
            None,
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(result.exit_code, 20);
        assert_eq!(result.outcome.items()[0]["result"], "invalid-request");
        assert_eq!(result.outcome.items()[1]["result"], "unsupported");
        let diagnostic = &result.outcome.items()[0]["diagnostics"][0];
        assert!(diagnostic["locus"].is_null());
        assert_eq!(diagnostic["details"]["locus"], "/request/items/0/claim");
        let output = directory.path().join("empty-output");
        let result = generate_from_path(
            &request_path,
            Some(&output),
            &mut executor,
            &super::super::limits::CommandLimits::generate(),
            RunLimits::default(),
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(result.exit_code, 21);
        assert_eq!(executor.inner.calls, 0);
        assert_eq!(std::fs::read_dir(output).unwrap().count(), 0);
        assert!(result.outcome.items().iter().all(|item| item["diagnostics"]
            .as_array()
            .unwrap()
            .len()
            == 1));
    }

    #[test]
    #[trace("FSpec-FR-834-AC-9")]
    fn a_missing_handoff_member_retains_the_strict_readers_diagnostic() {
        let directory = tempfile::tempdir().unwrap();
        let request = package_request(directory.path());
        let handoff = directory.path().join("handoff");
        let package = std::fs::read_dir(&handoff)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .find(|path| {
                path.extension()
                    .is_some_and(|extension| extension == "json")
            })
            .unwrap();
        let removed = package.file_name().unwrap().to_string_lossy().into_owned();
        std::fs::remove_file(package).unwrap();
        let mut executor = FakeExecutor {
            cancel_in_callback: None,
            calls: 0,
        };
        let result = generate_from_path(
            &request,
            None,
            &mut executor,
            &super::super::limits::CommandLimits::generate(),
            RunLimits::default(),
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(executor.calls, 0);
        assert_eq!(result.exit_code, 20);
        assert!(result
            .outcome
            .items()
            .iter()
            .all(|item| item["artifacts"].as_array().unwrap().is_empty()));
        assert!(String::from_utf8(result.bytes).unwrap().contains(&removed));
    }

    struct BothInputRoutes {
        inner: FakeExecutor<'static>,
        retained: Option<(
            filament_contract_model::CheckedPackageV2,
            Vec<GenerateSelection>,
            Vec<GenerateRegistryEntry>,
        )>,
        source: PathBuf,
        preparations: usize,
    }

    impl GenerateExecutor for BothInputRoutes {
        type Prepared = FakePrepared;
        fn prepare(
            &mut self,
            inputs: &mut GenerateAdmittedInputs,
            items: &[GenerateRequestItem],
            cancel: &Cancel,
        ) -> Result<
            (
                Self::Prepared,
                Vec<GenerateSelection>,
                Vec<GenerateRegistryEntry>,
            ),
            GenerateSettlement,
        > {
            self.preparations += 1;
            match inputs {
                GenerateAdmittedInputs::Package(_) => {
                    let (prepared, selections, registry) =
                        self.inner.prepare(inputs, items, cancel)?;
                    self.retained =
                        Some((prepared.0.clone(), selections.clone(), registry.clone()));
                    Ok((prepared, selections, registry))
                }
                GenerateAdmittedInputs::Source(source) => {
                    assert_eq!(source.program().source().text(), UNIT);
                    assert!(matches!(source.parsed_program(), Some(Ok(_))));
                    assert!(matches!(source.take_parsed_program(), Some(Ok(_))));
                    assert!(source.take_parsed_program().is_none());
                    assert_eq!(
                        source.program().source().identity(),
                        &fsl_foundation::SourceIdentity::new("agent-ix", "test:requirements")
                    );
                    // This fixture executor returns the real package compiled
                    // from this same source. Removing the input proves that the
                    // lifecycle continues with its admitted input, without a
                    // second file read. Driver lowering is tested by its owner.
                    std::fs::remove_file(&self.source).unwrap();
                    let (package, selections, registry) = self.retained.as_ref().unwrap();
                    Ok((
                        FakePrepared(package.clone()),
                        selections.clone(),
                        registry.clone(),
                    ))
                }
            }
        }
        fn generate_item(
            &mut self,
            prepared: &mut Self::Prepared,
            index: usize,
            item: &GenerateRequestItem,
            backend: &str,
            claim: &GenerateClaimContext,
        ) -> GenerateExecution {
            self.inner
                .generate_item(prepared, index, item, backend, claim)
        }
    }

    #[test]
    #[trace(
        "FSpec-FR-834-AC-1",
        "FSpec-FR-834-AC-2",
        "FSpec-FR-834-AC-12",
        "FR-286-AC-44"
    )]
    fn source_and_package_public_ports_retain_identical_artifacts_without_rereading_source() {
        let directory = tempfile::tempdir().unwrap();
        let package_path = package_request(directory.path());
        let mut executor = BothInputRoutes {
            inner: FakeExecutor {
                cancel_in_callback: None,
                calls: 0,
            },
            retained: None,
            source: directory.path().join("unit.native"),
            preparations: 0,
        };
        let limits = super::super::limits::CommandLimits::generate();
        let package = generate_from_path(
            &package_path,
            None,
            &mut executor,
            &limits,
            RunLimits::default(),
            &Cancel::new(),
        )
        .unwrap();
        let mut source: Value = serde_json::from_str(PACKAGE_REQUEST).unwrap();
        source["request"].as_object_mut().unwrap().remove("package");
        source["request"]["program"] = json!({"source":{"file":"unit.native", "authority":"agent-ix",
            "identity":"test:requirements", "document":"Requirements", "formal_revision":1}});
        let generated = generate_bytes(
            directory.path(),
            &serde_json::to_vec(&source).unwrap(),
            &mut executor,
            &limits,
            RunLimits::default(),
            None,
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(generated.exit_code, 0);
        assert_eq!(executor.preparations, 2);
        assert_eq!(executor.inner.calls, 4);
        assert_eq!(generated.bytes, package.bytes);
        assert_eq!(generated.outcome.to_bytes().unwrap(), generated.bytes);
        assert!(!directory.path().join("unit.native").exists());
        assert!(!directory.path().join("item-000000").exists());
    }

    #[test]
    #[trace("FSpec-FR-834-AC-13")]
    fn cancellation_before_dispatch_retains_no_artifact_and_creates_no_output() {
        let directory = tempfile::tempdir().unwrap();
        let target = directory.path().join("artifacts");
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let mut executor = FakeExecutor {
            cancel_in_callback: None,
            calls: 0,
        };
        let result = run_fake(
            &mut executor,
            GenerateLimits::default(),
            Some(&target),
            &cancel,
        )
        .unwrap();
        assert_eq!(result.exit_code, 22);
        assert_eq!(executor.calls, 0);
        assert!(result
            .outcome
            .items()
            .iter()
            .all(|item| item["artifacts"].as_array().unwrap().is_empty()));
        assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 0);
    }

    #[test]
    #[trace("FSpec-FR-834-AC-4")]
    fn request_admission_retains_deep_shared_values_and_rejects_nested_duplicates() {
        let nested = format!("{}0{}", "[".repeat(1000), "]".repeat(1000));
        let bytes = PACKAGE_REQUEST.replace(
            "\"models\":[]",
            &format!("\"refinement_internals\":{nested}"),
        );
        let admitted = GenerateRequest::read(bytes.as_bytes()).unwrap();
        let shared = admitted.admission_document();
        assert!(shared["request"]["refinement_internals"].is_array());
        let duplicate = PACKAGE_REQUEST.replace(
            "\"models\":[]",
            "\"refinement_internals\":{\"x\":1,\"x\":2}",
        );
        assert!(GenerateRequest::read(duplicate.as_bytes()).is_err());
    }

    struct InspectingExecutor(FakeExecutor<'static>);
    impl GenerateExecutor for InspectingExecutor {
        type Prepared = FakePrepared;
        fn prepare(
            &mut self,
            inputs: &mut GenerateAdmittedInputs,
            items: &[GenerateRequestItem],
            cancel: &Cancel,
        ) -> GeneratePreparation<Self::Prepared> {
            let GenerateAdmittedInputs::Package(package) = inputs else {
                panic!("strict package fixture")
            };
            let kind = filament_checked::model::capability::Capability::TemporalSatisfaction;
            let row = package
                .requirement_rows()
                .row_index_for_claim("Unused", kind)
                .unwrap();
            let original = package.requirement_rows().claim_context("Unused").unwrap();
            let subject = package.subject().clone();
            for index in [7, 3] {
                let (requirements, evidence, parts) = package
                    .route_context(row, index, &subject, 1048576)
                    .unwrap();
                assert_eq!(requirements.kind(), kind);
                assert_eq!(evidence, None);
                assert_eq!(parts.index, fsl_foundation::RequestIndex::new(index));
                assert_eq!(parts.kind, kind);
                assert_eq!(&parts.occurrence, original.occurrence());
                assert!(parts.model_subject);
                assert!(parts.path_condition.is_empty());
            }
            self.0.prepare(inputs, items, cancel)
        }
        fn generate_item(
            &mut self,
            prepared: &mut Self::Prepared,
            index: usize,
            item: &GenerateRequestItem,
            backend: &str,
            claim: &GenerateClaimContext,
        ) -> GenerateExecution {
            self.0.generate_item(prepared, index, item, backend, claim)
        }
    }

    #[test]
    #[trace("FR-280-AC-12")]
    fn admitted_package_route_projection_retains_checked_occurrences_and_caller_indices() {
        let directory = tempfile::tempdir().unwrap();
        let request = package_request(directory.path());
        let mut executor = InspectingExecutor(FakeExecutor {
            cancel_in_callback: None,
            calls: 0,
        });
        let result = generate_from_path(
            &request,
            None,
            &mut executor,
            &super::super::limits::CommandLimits::generate(),
            RunLimits::default(),
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(result.exit_code, 0);
        assert_eq!(executor.0.calls, 2);
    }

    #[test]
    #[trace("FSpec-FR-834-AC-10", "FSpec-FR-834-AC-13")]
    fn exact_output_byte_budget_commits_and_one_byte_less_retains_only_completed_items() {
        let directory = tempfile::tempdir().unwrap();
        let stopped_output = directory.path().join("stopped");
        let mut executor = FakeExecutor {
            cancel_in_callback: None,
            calls: 0,
        };
        let complete = run_fake(
            &mut executor,
            GenerateLimits {
                work_units: 2,
                output_bytes: 30,
            },
            None,
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(complete.exit_code, 0);
        let stopped = run_fake(
            &mut executor,
            GenerateLimits {
                work_units: 2,
                output_bytes: 29,
            },
            Some(&stopped_output),
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(stopped.exit_code, 22);
        assert_eq!(
            stopped.outcome.items()[0]["artifacts"],
            complete.outcome.items()[0]["artifacts"]
        );
        assert!(stopped.outcome.items()[1]["artifacts"]
            .as_array()
            .unwrap()
            .is_empty());
        let details = &stopped.outcome.items()[1]["diagnostics"][0]["details"];
        assert_eq!(details["bound"], 29);
        assert_eq!(details["value"], 30);
        assert_eq!(details["setting"], "generate.output_bytes");
        assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 0);
    }
    struct LimitedPreparation {
        diagnostics: Vec<fsl_replay::outcome::OutcomeDiagnostic>,
    }
    impl GenerateExecutor for LimitedPreparation {
        type Prepared = FakePrepared;
        fn prepare(
            &mut self,
            _inputs: &mut GenerateAdmittedInputs,
            _items: &[GenerateRequestItem],
            cancel: &Cancel,
        ) -> GeneratePreparation<Self::Prepared> {
            let identity = fsl_foundation::SourceIdentity::new("agent-ix", "limited-preparation");
            let mut limits = fsl_replay::spine::SpineLimits::default().source;
            limits.tokens = 1;
            let failure = match fsl_replay::spine::parse_with_context(
                &fsl_replay::spine::ParseRequest {
                    source: &identity,
                    path: "limited.native",
                    bytes: UNIT.as_bytes(),
                },
                limits,
                cancel,
                &fsl_cst::ParserContext::new(),
            ) {
                Ok(_) => panic!("the real parser must exhaust its one-token budget"),
                Err(failure) => failure,
            };
            let failed = Err(failure);
            self.diagnostics = fsl_replay::outcome::OutcomeDocument::from_check(&failed)
                .diagnostics()
                .to_vec();
            let Err(failure) = failed else {
                unreachable!("the parser failed")
            };
            Err(
                GenerateSettlement::from_front_end_failure(fsl_replay::Operation::Check, failure)
                    .unwrap(),
            )
        }
        fn generate_item(
            &mut self,
            _prepared: &mut Self::Prepared,
            _index: usize,
            _item: &GenerateRequestItem,
            _backend: &str,
            _claim: &GenerateClaimContext,
        ) -> GenerateExecution {
            panic!("a preparation stop must not dispatch generation")
        }
    }

    #[test]
    #[trace("FSpec-FR-834-AC-9", "FR-286-AC-44")]
    fn public_preparation_stop_retains_the_real_parsers_shared_limit_payload() {
        let directory = tempfile::tempdir().unwrap();
        let request = package_request(directory.path());
        let mut executor = LimitedPreparation {
            diagnostics: Vec::new(),
        };
        let result = generate_from_path(
            &request,
            None,
            &mut executor,
            &super::super::limits::CommandLimits::generate(),
            RunLimits::default(),
            &Cancel::new(),
        )
        .expect("the real parser stop remains a strict typed generate outcome");
        assert_eq!(result.exit_code, 22);
        assert_eq!(
            result.outcome.items()[0]["diagnostics"],
            serde_json::to_value(executor.diagnostics).unwrap()
        );
        assert!(result
            .outcome
            .items()
            .iter()
            .all(|item| item["artifacts"].as_array().unwrap().is_empty()));
    }

    #[test]
    #[trace("FSpec-FR-834-AC-9")]
    fn public_dependent_file_budget_stop_dispatches_no_generator() {
        let directory = tempfile::tempdir().unwrap();
        let request = package_request(directory.path());
        let mut executor = FakeExecutor {
            cancel_in_callback: None,
            calls: 0,
        };
        let result = generate_from_path(
            &request,
            None,
            &mut executor,
            &super::super::limits::CommandLimits::generate(),
            RunLimits {
                dependent_bytes: 1,
                ..RunLimits::default()
            },
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(result.exit_code, 22);
        assert_eq!(executor.calls, 0);
        assert!(result
            .outcome
            .items()
            .iter()
            .all(|item| item["artifacts"].as_array().unwrap().is_empty()));
    }

    struct RecordedStop(Vec<fsl_replay::outcome::OutcomeDiagnostic>);
    impl GenerateExecutor for RecordedStop {
        type Prepared = FakePrepared;
        fn prepare(
            &mut self,
            _inputs: &mut GenerateAdmittedInputs,
            _items: &[GenerateRequestItem],
            _cancel: &Cancel,
        ) -> GeneratePreparation<Self::Prepared> {
            Err(
                GenerateSettlement::from_diagnostics(GenerateTerminal::Incomplete, self.0.clone())
                    .unwrap(),
            )
        }
        fn generate_item(
            &mut self,
            _prepared: &mut Self::Prepared,
            _index: usize,
            _item: &GenerateRequestItem,
            _backend: &str,
            _claim: &GenerateClaimContext,
        ) -> GenerateExecution {
            panic!("a recorded preparation stop must not dispatch generation")
        }
    }

    #[test]
    #[trace("FR-286-AC-44")]
    fn public_preparation_settlement_preserves_common_native_diagnostic_fields() {
        let directory = tempfile::tempdir().unwrap();
        let request = package_request(directory.path());
        // This is a codec conservation fixture, not an allocator acceptance
        // test: the existing owner supplies the typed native-stop record.
        let original = fsl_replay::outcome::OutcomeDocument::native_allocation(
            fsl_replay::Operation::Generate,
            64,
            None,
        );
        let expected = serde_json::to_value(original.diagnostics()).unwrap();
        let mut executor = RecordedStop(original.diagnostics().to_vec());
        let result = generate_from_path(
            &request,
            None,
            &mut executor,
            &super::super::limits::CommandLimits::generate(),
            RunLimits::default(),
            &Cancel::new(),
        )
        .expect("the common typed native-stop payload remains a strict generate outcome");
        assert_eq!(result.exit_code, 22);
        for item in result.outcome.items() {
            assert_eq!(item["diagnostics"], expected);
            assert!(item["artifacts"].as_array().unwrap().is_empty());
        }
    }
    struct SourceCallerLimits {
        seen: Option<u64>,
    }
    impl GenerateExecutor for SourceCallerLimits {
        type Prepared = FakePrepared;
        fn prepare(
            &mut self,
            inputs: &mut GenerateAdmittedInputs,
            _items: &[GenerateRequestItem],
            _cancel: &Cancel,
        ) -> GeneratePreparation<Self::Prepared> {
            let GenerateAdmittedInputs::Source(source) = inputs else {
                panic!("source fixture")
            };
            self.seen = Some(u64::try_from(source.spine_limits().source.tokens).unwrap());
            match source.take_parsed_program() {
                Some(Err(failure)) => Err(GenerateSettlement::from_front_end_failure(
                    fsl_replay::Operation::Check,
                    failure,
                )
                .unwrap()),
                _ => panic!("the caller's one-token bound must stop the original parse"),
            }
        }
        fn generate_item(
            &mut self,
            _: &mut Self::Prepared,
            _: usize,
            _: &GenerateRequestItem,
            _: &str,
            _: &GenerateClaimContext,
        ) -> GenerateExecution {
            panic!("admission stop")
        }
    }

    #[test]
    #[trace("FR-255-AC-16", "FR-280-AC-12")]
    fn review_common_caller_limits_reach_source_and_package_admission() {
        let directory = tempfile::tempdir().unwrap();
        let request = package_request(directory.path());
        let mut source: Value = serde_json::from_str(PACKAGE_REQUEST).unwrap();
        source["request"].as_object_mut().unwrap().remove("package");
        source["request"]["program"] = json!({"source":{"file":"unit.native","authority":"agent-ix","identity":"test:requirements","document":"Requirements","formal_revision":1}});
        let mut limits = super::super::CommandLimits::generate();
        limits
            .set(
                fsl_foundation::SettingName::Stage(fsl_foundation::Setting::S1Tokens),
                1,
            )
            .unwrap();
        let mut source_executor = SourceCallerLimits { seen: None };
        let result = generate_bytes(
            directory.path(),
            &serde_json::to_vec(&source).unwrap(),
            &mut source_executor,
            &limits,
            RunLimits::default(),
            None,
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(source_executor.seen, Some(1));
        assert_eq!(result.exit_code, 22);
        for setting in [
            fsl_foundation::Setting::I2WorkUnits,
            fsl_foundation::Setting::I2NativeJoinStorage,
        ] {
            let mut limits = super::super::CommandLimits::generate();
            limits
                .set(fsl_foundation::SettingName::Stage(setting), 1)
                .unwrap();
            let mut executor = FakeExecutor {
                cancel_in_callback: None,
                calls: 0,
            };
            let result = generate_from_path(
                &request,
                None,
                &mut executor,
                &limits,
                RunLimits::default(),
                &Cancel::new(),
            )
            .unwrap();
            assert_eq!(
                result.exit_code,
                22,
                "{setting}: {}",
                String::from_utf8_lossy(&result.bytes)
            );
            assert_eq!(executor.calls, 0);
            assert!(result
                .outcome
                .items()
                .iter()
                .all(|item| item["artifacts"].as_array().unwrap().is_empty()));
        }
    }

    struct MixedStops {
        inner: FakeExecutor<'static>,
        settled: Vec<Option<GenerateTerminal>>,
        callback_stop: Option<usize>,
        cancel_prepare: bool,
    }
    impl GenerateExecutor for MixedStops {
        type Prepared = FakePrepared;
        fn prepare(
            &mut self,
            inputs: &mut GenerateAdmittedInputs,
            items: &[GenerateRequestItem],
            cancel: &Cancel,
        ) -> GeneratePreparation<Self::Prepared> {
            let (prepared, mut plan, registry) = self.inner.prepare(inputs, items, cancel)?;
            for (selection, terminal) in plan.iter_mut().zip(&self.settled) {
                if let Some(terminal) = terminal {
                    let diagnostic = if *terminal == GenerateTerminal::Incomplete {
                        fsl_replay::outcome::OutcomeDiagnostic::new(
                            None,
                            "resource_exhausted",
                            None,
                            "fixture port stopped",
                        )
                    } else {
                        fsl_replay::outcome::OutcomeDiagnostic::new(
                            Some("unsupported-requested-capability"),
                            "unsupported_projection",
                            None,
                            "fixture port does not emit this target",
                        )
                    };
                    *selection = GenerateSelection::Settled(GenerateSettlement::from_diagnostic(
                        *terminal, diagnostic,
                    ));
                }
            }
            if self.cancel_prepare {
                cancel.cancel(CancelCause::Requested);
            }
            Ok((prepared, plan, registry))
        }
        fn generate_item(
            &mut self,
            prepared: &mut Self::Prepared,
            index: usize,
            item: &GenerateRequestItem,
            backend: &str,
            claim: &GenerateClaimContext,
        ) -> GenerateExecution {
            if self.callback_stop == Some(index) {
                self.inner.calls += 1;
                return GenerateExecution {
                    settlement: GenerateSettlement::from_diagnostic(
                        GenerateTerminal::Incomplete,
                        fsl_replay::outcome::OutcomeDiagnostic::new(
                            None,
                            "resource_exhausted",
                            None,
                            "fixture executor stopped",
                        ),
                    ),
                    artifacts: Vec::new(),
                };
            }
            self.inner
                .generate_item(prepared, index, item, backend, claim)
        }
    }

    #[test]
    #[trace("FR-280-AC-12", "FSpec-FR-834-AC-13", "FSpec-FR-834-AC-14")]
    fn review_ranked_unsupported_never_publishes_incomplete_siblings() {
        let directory = tempfile::tempdir().unwrap();
        package_request(directory.path());
        let mut request: Value = serde_json::from_str(PACKAGE_REQUEST).unwrap();
        let third = request["request"]["items"][1].clone();
        request["request"]["items"]
            .as_array_mut()
            .unwrap()
            .push(third);
        for mode in 0..5 {
            let output = directory.path().join(format!("output-{mode}"));
            let mut executor = MixedStops {
                inner: FakeExecutor {
                    cancel_in_callback: None,
                    calls: 0,
                },
                settled: vec![Some(GenerateTerminal::Unsupported), None, None],
                callback_stop: None,
                cancel_prepare: false,
            };
            let mut limits = super::super::CommandLimits::generate();
            match mode {
                0 => limits
                    .set(
                        fsl_foundation::SettingName::Stage(
                            fsl_foundation::Setting::GenerateWorkUnits,
                        ),
                        1,
                    )
                    .unwrap(),
                1 => limits
                    .set(
                        fsl_foundation::SettingName::Stage(
                            fsl_foundation::Setting::GenerateOutputBytes,
                        ),
                        15,
                    )
                    .unwrap(),
                2 => executor.settled[1] = Some(GenerateTerminal::Incomplete),
                3 => executor.callback_stop = Some(1),
                4 => executor.settled.fill(Some(GenerateTerminal::Unsupported)),
                _ => unreachable!(),
            }
            let result = generate_bytes(
                directory.path(),
                &serde_json::to_vec(&request).unwrap(),
                &mut executor,
                &limits,
                RunLimits::default(),
                Some(&output),
                &Cancel::new(),
            )
            .unwrap();
            assert_eq!(result.exit_code, 21);
            if mode == 4 {
                assert_eq!(std::fs::read_dir(&output).unwrap().count(), 0);
            } else {
                assert!(result
                    .outcome
                    .items()
                    .iter()
                    .any(|item| item["category"] == "incomplete"));
                assert!(
                    !output.exists(),
                    "mode {mode} published an incomplete request"
                );
            }
        }
    }

    #[test]
    #[trace("FR-280-AC-12")]
    fn review_all_settled_plan_observes_cancellation() {
        let directory = tempfile::tempdir().unwrap();
        let request = package_request(directory.path());
        let output = directory.path().join("output");
        let mut executor = MixedStops {
            inner: FakeExecutor {
                cancel_in_callback: None,
                calls: 0,
            },
            settled: vec![Some(GenerateTerminal::Unsupported); 2],
            callback_stop: None,
            cancel_prepare: true,
        };
        let result = generate_from_path(
            &request,
            Some(&output),
            &mut executor,
            &super::super::CommandLimits::generate(),
            RunLimits::default(),
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(result.exit_code, 22);
        assert_eq!(executor.inner.calls, 0);
        assert_eq!(
            result.outcome.items()[0]["diagnostics"][0]["code"],
            "cancelled"
        );
        assert!(!output.exists());
    }

    #[test]
    #[trace("FR-280-AC-12", "FSpec-FR-834-AC-13")]
    fn review_cancellation_at_real_staging_removes_files_and_empty_directory() {
        use std::sync::{
            atomic::{AtomicBool, Ordering},
            mpsc, Arc, Mutex,
        };
        for all_unsupported in [false, true] {
            let directory = tempfile::tempdir().unwrap();
            let request = package_request(directory.path());
            let output_parent = tempfile::tempdir().unwrap();
            let output = output_parent.path().join("output");
            let parent = output_parent.path().to_owned();
            let destination = output.clone();
            let (phase_tx, phase_rx) = mpsc::channel();
            let (ack_tx, ack_rx) = mpsc::channel();
            let ack_rx = Arc::new(Mutex::new(ack_rx));
            let triggered = AtomicBool::new(false);
            let cancel = Cancel::observing(move || {
                let stage = std::fs::read_dir(&parent)
                    .unwrap()
                    .filter_map(Result::ok)
                    .map(|entry| entry.path())
                    .find(|path| {
                        path != &destination
                            && path.is_dir()
                            && (all_unsupported
                                || std::fs::read(path.join("item-000000/artifact-000000"))
                                    .ok()
                                    .as_deref()
                                    == Some(b"generated bytes"))
                    });
                if let Some(stage) = stage {
                    if !triggered.swap(true, Ordering::SeqCst) {
                        phase_tx.send(stage).unwrap();
                        ack_rx
                            .lock()
                            .unwrap()
                            .recv_timeout(std::time::Duration::from_secs(10))
                            .unwrap();
                    }
                }
            });
            let cancellation = cancel.clone();
            let worker = std::thread::spawn(move || {
                let stage = phase_rx
                    .recv_timeout(std::time::Duration::from_secs(10))
                    .expect("the publisher must poll while its real stage exists");
                assert!(stage.is_dir());
                cancellation.cancel(CancelCause::Requested);
                ack_tx.send(()).unwrap();
            });
            let mut executor = MixedStops {
                inner: FakeExecutor {
                    cancel_in_callback: None,
                    calls: 0,
                },
                settled: vec![
                    if all_unsupported {
                        Some(GenerateTerminal::Unsupported)
                    } else {
                        None
                    };
                    2
                ],
                callback_stop: None,
                cancel_prepare: false,
            };
            let result = generate_from_path(
                &request,
                Some(&output),
                &mut executor,
                &super::super::CommandLimits::generate(),
                RunLimits::default(),
                &cancel,
            )
            .unwrap();
            worker.join().unwrap();
            assert_eq!(result.exit_code, if all_unsupported { 21 } else { 22 });
            assert_eq!(
                result.outcome.items()[1]["diagnostics"][0]["code"],
                "cancelled"
            );
            assert_eq!(std::fs::read_dir(output_parent.path()).unwrap().count(), 0);
            if !all_unsupported {
                assert_eq!(result.outcome.items()[0]["result"], "generated");
            }
        }
    }

    struct LedgerProjection {
        project: bool,
        work: u64,
        storage: u64,
        expected: Option<(u64, u128)>,
        hybrid_limit: Option<u64>,
    }
    impl GenerateExecutor for LedgerProjection {
        type Prepared = FakePrepared;
        fn prepare(
            &mut self,
            inputs: &mut GenerateAdmittedInputs,
            items: &[GenerateRequestItem],
            cancel: &Cancel,
        ) -> GeneratePreparation<Self::Prepared> {
            let GenerateAdmittedInputs::Package(package) = inputs else {
                panic!("package fixture")
            };
            self.work = package.native_join_budget().consumed().work;
            self.storage = package.native_join_budget().consumed().storage;
            if self.project {
                let row = package
                    .requirement_rows()
                    .row_index_for_claim(
                        "Unused",
                        filament_checked::model::capability::Capability::TemporalSatisfaction,
                    )
                    .unwrap();
                let claim = package.requirement_rows().claim_context("Unused").unwrap();
                let subject = package.subject().clone();
                if self.hybrid_limit.is_some() {
                    assert!(
                        package
                            .requirement_rows()
                            .requires_hybrid_read(row)
                            .unwrap(),
                        "the hybrid control must reach the actual hybrid owner"
                    );
                }
                let Err(error) = package.route_context(
                    row,
                    0,
                    &subject,
                    self.hybrid_limit.unwrap_or(package.limits().read.work),
                ) else {
                    panic!("the real retained allowance must stop projection");
                };
                if let Some(denied) = package.native_join_budget().first_unpaid() {
                    let budget = package.native_join_budget();
                    self.expected = Some(match denied.kind {
                        filament_contract_model::NativeJoinChargeKind::Work => (
                            budget.work_limit(),
                            u128::from(budget.consumed().work) + denied.amount,
                        ),
                        filament_contract_model::NativeJoinChargeKind::Storage => (
                            budget.storage_limit(),
                            u128::from(budget.consumed().storage) + denied.amount,
                        ),
                    });
                }
                return Err(error.settlement_for_item(0, &items[0], Some(&claim)));
            }
            FakeExecutor {
                cancel_in_callback: None,
                calls: 0,
            }
            .prepare(inputs, items, cancel)
        }
        fn generate_item(
            &mut self,
            prepared: &mut Self::Prepared,
            index: usize,
            item: &GenerateRequestItem,
            backend: &str,
            claim: &GenerateClaimContext,
        ) -> GenerateExecution {
            FakeExecutor {
                cancel_in_callback: None,
                calls: 0,
            }
            .generate_item(prepared, index, item, backend, claim)
        }
    }

    #[test]
    #[trace("FR-255-AC-19", "FR-280-AC-12")]
    fn review_postadmission_native_and_hybrid_denials_keep_owner_fields() {
        let directory = tempfile::tempdir().unwrap();
        let request = package_request(directory.path());
        let mut probe = LedgerProjection {
            project: false,
            work: 0,
            storage: 0,
            expected: None,
            hybrid_limit: None,
        };
        generate_from_path(
            &request,
            None,
            &mut probe,
            &super::super::CommandLimits::generate(),
            RunLimits::default(),
            &Cancel::new(),
        )
        .unwrap();
        for (setting, bound, kind) in [
            (
                fsl_foundation::Setting::I2WorkUnits,
                probe.work + 1,
                "work-budget-exceeded",
            ),
            (
                fsl_foundation::Setting::I2NativeJoinStorage,
                probe.storage + 1,
                "logical-storage-exceeded",
            ),
        ] {
            let mut caller = super::super::CommandLimits::generate();
            caller
                .set(fsl_foundation::SettingName::Stage(setting), bound)
                .unwrap();
            let mut executor = LedgerProjection {
                project: true,
                work: 0,
                storage: 0,
                expected: None,
                hybrid_limit: None,
            };
            let result = generate_from_path(
                &request,
                None,
                &mut executor,
                &caller,
                RunLimits::default(),
                &Cancel::new(),
            )
            .unwrap();
            assert_eq!(result.exit_code, 22);
            let (original_bound, original_actual) = executor
                .expected
                .expect("denial occurred after admission on the retained ledger");
            assert_eq!(original_bound, bound);
            let details = &result.outcome.items()[0]["diagnostics"][0]["details"];
            assert_eq!(
                result.outcome.items()[0]["diagnostics"][0]["code"],
                "stage_limit_exceeded"
            );
            assert_eq!(details["setting"], setting.name());
            assert_eq!(details["kind"], kind);
            assert_eq!(details["bound"], bound.to_string());
            assert_eq!(details["actual"], original_actual.to_string());
        }
        // Reuse the Braking model of FR-447's package-owner fixture.
        // A plain record temporal clause correctly performs no hybrid read.
        let hybrid_directory = tempfile::tempdir().unwrap();
        let hybrid_header = UNIT.replace("record Sample", "profile v = \"filament.value.complete/v1\";\nprofile p = \"filament.temporal.infinite-trace/v1\";\nrecord Sample");
        let hybrid_unit = format!(
            "{hybrid_header}\n{}",
            r#"
dimension Time;
unit s : Time = rational(1, 1);
hybrid Braking using p {
  mode Moving invariant { v >= 0 and v <= 20 and a >= 1 and a <= 2 }
    flow { v' = -a; a' = 0; t' = 1; }
    transition to Stopped when { v = 0 } reset { v = 0 };
  mode Stopped invariant { v = 0 }
    flow { v' = 0; a' = 0; t' = 1; }
}
"#
        );
        let hybrid_request = package_request_unit(hybrid_directory.path(), &hybrid_unit);
        let mut executor = LedgerProjection {
            project: true,
            work: 0,
            storage: 0,
            expected: None,
            hybrid_limit: Some(0),
        };
        let result = generate_from_path(
            &hybrid_request,
            None,
            &mut executor,
            &super::super::CommandLimits::generate(),
            RunLimits::default(),
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(result.exit_code, 22);
        let details = &result.outcome.items()[0]["diagnostics"][0]["details"];
        assert_eq!(details["setting"], "i2.work_units");
        assert_eq!(details["bound"], "0");
        assert_eq!(details["actual"], "1");
        let allocation = GeneratePackageItemError::CompositionAllocation(
            fsl_package::CompositionViewRefusal::Allocation,
        );
        let item = GenerateRequest::read(PACKAGE_REQUEST.as_bytes())
            .unwrap()
            .items
            .remove(0);
        let settlement = allocation.settlement_for_item(0, &item, None);
        assert_eq!(settlement.result(), GenerateItemResult::Incomplete);
        let diagnostic = serde_json::to_value(&settlement.diagnostics[0]).unwrap();
        assert_eq!(diagnostic["code"], "resource_exhausted");
        assert!(diagnostic["cause"].is_null());
        assert!(diagnostic["details"].is_null());
    }
}
