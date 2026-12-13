// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-290 "Replay context": the package-wide members of a plugin
//! counterexample's replay request, and the ordered refusals of building it.
//!
//! A plugin counterexample settles only through its S6a replay (FR-289 item
//! 4), and FR-098's `replay` decides the claim a function request's
//! occurrence key selects. [`PluginReplayContext::request`] builds a request
//! for a function-contract item (the `declaration` occurrence of a checked
//! `Boolean` function: the predicate claim) and for an application item (a
//! `value-validity` record owned by a function `replay` can select by name:
//! the application claim). Every other item is non-replayable and settles
//! `inconclusive` with cause `replay-refused` (ADR-029 PL-7).

use fsl_replay_spine::spine::lifecycle::CheckedUnitExt as _;
use fsl_replay_spine::spine::lifecycle::AdmittedModelsExt as _;
use filament_exact::NodeKey;
use std::collections::BTreeMap;
use std::num::NonZeroU64;
use std::sync::Arc;

use crate::settling::{settled_record, SettledEvidence};
use crate::TerminalRecord;
use fsl_replay_base::proof_result::{InconclusiveCause, TerminalValue};
use fsl_replay_engine::execute::{process_provider_obligation, BoundEntries};
use fsl_replay_base::identity::{DeclaredDomain, DefinitionSourceRef};
use fsl_replay_base::limits::spine_limits::is_replay_wire_stage_setting;
use fsl_replay_base::limits::CallerLimits;
use fsl_replay_base::outcome::OutcomeDiagnostic;
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
use fsl_replay_base::request::{DependencyEntryWire, StateEnvironment};
use fsl_replay_spine::spine::call_site::value_identity::IdentityEncodeError;
use fsl_replay_spine::spine::{AdmittedModels, CheckedUnit, EmittedUnit};
use fsl_replay_base::result::ReplaySource;
use fsl_replay_base::witness::CanonicalAssignment;
use filament_checked::model::capability::Capability;
use filament_exact::{Identifier, Origin, Role, ScalarLimits, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::value_path::ObservationIdentity;
use fsl_foundation::bound::ProofBound;
use fsl_foundation::source::{Source, SourceLabel};
use fsl_foundation::QualifiedName;
use fsl_foundation::{BackendId, Code, RequestIndex, SettingLimits};
use ix_trace_rs::implements;

/// Opaque process-unique identity for one replay-context run.
#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ReplayRunToken(NonZeroU64);

impl ReplayRunToken {
    /// Build a token from the allocator's checked, nonzero sequence value.
    #[implements("FR-404-AC-10", "FR-404-AC-11")]
    pub(crate) const fn from_issued(value: NonZeroU64) -> Self {
        Self(value)
    }
}

impl std::fmt::Debug for ReplayRunToken {
    #[implements("FR-404-AC-9")]
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("ReplayRunToken(..)")
    }
}

/// The occurrence role and ordinal of a function's declaration (ADR-013 O-09).
const DECLARATION_ROLE: &str = "declaration";

/// A checked function declaration the context can build a request for.
#[derive(Clone, Debug)]
struct FunctionDeclaration {
    /// `None` when the declared name is no identifier, which a checked
    /// package never holds; `request` then reports an internal fault.
    name: Option<Identifier>,
    /// Whether the declared result is `Boolean`: the function-contract
    /// subject (ADR-013 O-09).
    predicate: bool,
}

/// One resolved library selection of the checked package, with the source
/// `check` resolved for it, if it resolved one.
#[derive(Clone, Debug)]
struct DependencySelection {
    identity: fsl_semantics::library::LibraryName,
    source: Option<DefinitionSourceRef>,
}

/// The package-wide members of a plugin counterexample's replay request
/// (FR-290 "Replay context"). It copies what it needs from the units and
/// refuses nothing: a pair of units that do not match is caught by the
/// replay's own recompile (FR-098).
#[derive(Clone, Debug)]
pub struct PluginReplayContext {
    package: Vec<u8>,
    package_input_bytes: u64,
    dependencies: Vec<DependencySelection>,
    library_packages: Arc<BTreeMap<fsl_semantics::library::LibraryName, fsl_package_base::EmittedPackage>>,
    functions: BTreeMap<NodeKey, FunctionDeclaration>,
    /// Every requirement record of the package, with the function whose
    /// application claim it is when `replay` can select that function by
    /// name: a `value-validity` record owned by a callable function.
    requirements: BTreeMap<OccurrenceKey, Option<Identifier>>,
    byte_provision: Vec<(String, String, Vec<u8>)>,
    documents: Vec<Vec<u8>>,
    stage_limits: BTreeMap<String, u64>,
    accounting_limits: ScalarLimits,
    /// The invocation identity selected by the originating source; never
    /// reconstructed from a selected function.
    source_invocation: filament_semantic_value::value_path::InvocationDocumentRef,
    /// The invocation identity independently selected by the replay product.
    invocation: filament_semantic_value::value_path::InvocationDocumentRef,
    /// The independently selected observation used to root function parameter paths.
    observation: ObservationIdentity,
}

/// The selected invocation and its pre-snapshot source documents for replay.
pub struct PluginReplayInvocation {
    source_invocation: filament_semantic_value::value_path::InvocationDocumentRef,
    invocation: filament_semantic_value::value_path::InvocationDocumentRef,
    observation: ObservationIdentity,
    source_documents: Vec<Vec<u8>>,
}

impl PluginReplayInvocation {
    /// Build the invocation context selected by the source and replay product.
    pub fn new(
        source_invocation: filament_semantic_value::value_path::InvocationDocumentRef,
        invocation: filament_semantic_value::value_path::InvocationDocumentRef,
        observation: ObservationIdentity,
        source_documents: Vec<Vec<u8>>,
    ) -> Self {
        Self {
            source_invocation,
            invocation,
            observation,
            source_documents,
        }
    }
}

/// The reference a replay request names `source` by: its two FR-001 labels
/// and the SHA-256 of its bytes.
fn source_reference(source: &Source) -> DefinitionSourceRef {
    let identity = source.identity();
    DefinitionSourceRef::new(
        identity.label(SourceLabel::Authority).to_owned(),
        identity.label(SourceLabel::Identity).to_owned(),
    )
}

impl PluginReplayContext {
    /// The context of the package `checked` and `emitted`, compiled with
    /// `models` under `limits`: the `CheckedUnit` from `check`, the
    /// `EmittedUnit` that `package` emitted from it, the `AdmittedModels`
    /// from `select`, the run's `CallerLimits`, whose `spine` limits the
    /// compile ran under (FR-278), and the selected invocation and
    /// pre-snapshot source documents.
    #[implements("FR-290-AC-12", "FR-290-AC-15", "FR-071-AC-33")]
    pub fn new(
        checked: &CheckedUnit,
        emitted: &EmittedUnit,
        models: &AdmittedModels,
        limits: CallerLimits,
        invocation: PluginReplayInvocation,
    ) -> Self {
        let PluginReplayInvocation {
            source_invocation,
            invocation,
            observation,
            source_documents,
        } = invocation;
        let graph = checked.package().checker_record();
        let functions = (0..)
            .map_while(|index| graph.checked().functions().function_state(index))
            .filter_map(|state| {
                let callable = graph.checked().functions().callable(state.name())?;
                let name = Identifier::new(state.name()).ok();
                Some((
                    callable.identity().clone(),
                    FunctionDeclaration {
                        name,
                        predicate: *callable.result() == ValueType::Boolean,
                    },
                ))
            })
            .collect();
        let dependencies = checked
            .package()
            .dependency_selections()
            .keys()
            .map(|identity| DependencySelection {
                identity: identity.clone(),
                source: checked.library_source(identity).map(source_reference),
            })
            .collect();
        let sources = emitted.sources().iter().map(|source| {
            (
                (
                    source.reference().authority().to_owned(),
                    source.reference().identity().to_owned(),
                ),
                source.text().as_bytes().to_vec(),
            )
        });
        let mut documents: Vec<Vec<u8>> = models
            .packages()
            .values()
            .map(|document| document.to_json_bytes())
            .collect();
        documents.extend(source_documents);
        let byte_provision = sources
            .collect::<BTreeMap<_, _>>()
            .into_iter()
            .map(|((authority, identity), bytes)| (authority, identity, bytes))
            .collect();
        let stage_limits = limits
            .bounds()
            .into_iter()
            .filter(|(setting, _)| is_replay_wire_stage_setting(*setting))
            .map(|(setting, bound)| (setting.name().to_owned(), bound))
            .collect();
        Self {
            package: emitted.package().bytes().to_vec(),
            package_input_bytes: limits.replay.input_bytes,
            dependencies,
            library_packages: Arc::clone(checked.shared_library_packages()),
            functions,
            requirements: graph
                .requirements()
                .iter()
                .map(|(key, record)| {
                    let owner = record
                        .owner()
                        .filter(|_| record.requirements().kind() == Capability::ValueValidity)
                        .filter(|owner| graph.checked().functions().callable(owner).is_some())
                        .and_then(|owner| Identifier::new(owner).ok());
                    (key.clone(), owner)
                })
                .collect(),
            byte_provision,
            documents,
            stage_limits,
            accounting_limits: limits.accounting.0,
            source_invocation,
            invocation,
            observation,
        }
    }

    /// The `ReplayRequestWire` that replays one plugin counterexample: the
    /// routed item's `occurrence` and the substituted `proof_bounds` of its
    /// extent (which the driver wrote into the FR-331 request item), the
    /// `plugin`'s `BackendId` and the `assignments` that
    /// [`read_plugin_assignments`](fsl_replay_certificate_check::proof_result::plugin_read::read_plugin_assignments) returned.
    /// It does not decode or verify the request: `replay` reads it through
    /// `decode_replay_request` (FR-071).
    ///
    /// # Errors
    ///
    /// The first [`PluginReplayRefusal`], in this order: the occurrence is no
    /// function declaration and no requirement record of the package
    /// (`UnknownOccurrence`); the item is neither a function-contract item
    /// nor an application item of a function `replay` selects by name
    /// (`NotReplayable`); a dependency has no resolved source
    /// (`UnresolvedDependency`, defensive); two bounds name one domain key
    /// (`DuplicateBoundKey`).
    pub fn request(
        &self,
        occurrence: &OccurrenceKey,
        proof_bounds: &[ProofBound],
        plugin: &BackendId,
        assignments: Vec<CanonicalAssignment>,
    ) -> Result<ReplayRequestWire, PluginReplayRefusal> {
        let declaration = Origin::new(Role::new(DECLARATION_ROLE), 0);
        let function = (occurrence.origin() == &declaration)
            .then(|| self.functions.get(occurrence.node()))
            .flatten();
        let record = self.requirements.get(occurrence);
        if function.is_none() && record.is_none() {
            return Err(PluginReplayRefusal::UnknownOccurrence {
                key: occurrence.clone(),
            });
        }
        // The function the request selects: a predicate's own name for a
        // function-contract item, the record's owner for an application item.
        let name = match (function, record) {
            (Some(function), _) if function.predicate => function.name.clone(),
            (None, Some(Some(owner))) => Some(owner.clone()),
            _ => {
                return Err(PluginReplayRefusal::NotReplayable {
                    key: occurrence.clone(),
                })
            }
        };
        let dependencies = self
            .dependencies
            .iter()
            .map(|selection| {
                selection.source.as_ref().ok_or_else(|| {
                    PluginReplayRefusal::UnresolvedDependency {
                        identity: selection.identity.as_str().to_owned(),
                    }
                })?;
                let package = self
                    .library_packages
                    .get(&selection.identity)
                    .ok_or_else(|| {
                        PluginReplayRefusal::Fault(InternalFault::new(
                            "plugin-replay",
                            "selected-library-has-its-emitted-package",
                        ))
                    })?;
                let lock = dependency_lock(package.bytes())?;
                Ok(DependencyEntryWire {
                    identity: selection.identity.as_str().to_owned(),
                    sources: lock
                        .sources
                        .iter()
                        .map(|source| {
                            (
                                source.authority.as_ref().to_owned(),
                                source.identity.as_ref().to_owned(),
                            )
                        })
                        .collect(),
                    refinement_internals: lock.refinement_internals,
                })
            })
            .collect::<Result<Vec<_>, PluginReplayRefusal>>()?;
        let bounds = BoundEntries::new(proof_bounds.to_vec()).map_err(|error| match error {
            IdentityEncodeError::DuplicateKey { key } => {
                PluginReplayRefusal::DuplicateBoundKey { key }
            }
            // The preimage's other members are decimal strings and a `u32`,
            // so the encoder refuses nothing else.
            _ => PluginReplayRefusal::Fault(InternalFault::new(
                "plugin-replay",
                "obligation-identity-encodes",
            )),
        })?;
        let obligation =
            process_provider_obligation(occurrence.node(), occurrence.origin(), &bounds).map_err(
                |_| {
                    PluginReplayRefusal::Fault(InternalFault::new(
                        "plugin-replay",
                        "obligation-identity-encodes",
                    ))
                },
            )?;
        let fault = || {
            PluginReplayRefusal::Fault(InternalFault::new(
                "plugin-replay",
                "declared-function-name-is-an-identifier",
            ))
        };
        let name = name.ok_or_else(fault)?;
        let selected_function = QualifiedName::new(vec![name]).map_err(|_| fault())?;
        Ok(ReplayRequestWire {
            certificate: None,
            package: fsl_replay_base::request::package::ReplayPackage::read(&self.package, self.package_input_bytes)
                .map_err(PluginReplayRefusal::PackageRead)?,
            profile_selections: Vec::new(),
            dependencies,
            replay_target: fsl_replay_base::target::RequestTargetWire::function(
                selected_function,
                occurrence.clone(),
            ),
            source: ReplaySource::Input(assignments),
            invocation: Some(self.invocation.clone()),
            observation: Some(self.observation.clone()),
            source_invocation: Some(self.source_invocation.clone()),
            obligation_identity: obligation.clone(),
            backend: plugin.as_str().to_owned(),
            state_environment: StateEnvironment::new(Vec::new()),
            accounting_limits: self.accounting_limits,
            stage_limits: self.stage_limits.clone(),
            supplied_limits: None,
            object_environment: None,
            declared_domains: proof_bounds
                .iter()
                .cloned()
                .map(DeclaredDomain::new)
                .collect(),
            byte_provision: self.byte_provision.clone(),
            documents: self.documents.clone(),
        })
    }
}

// The producer owns this package's shape; this projects only its lock and does
// not admit it or infer an absent list from its semantic graph.
fn dependency_lock(
    bytes: &[u8],
) -> Result<filament_contract_model::CheckedPackageLockV2, PluginReplayRefusal> {
    let invalid = || {
        PluginReplayRefusal::Fault(InternalFault::new(
            "plugin-replay",
            "emitted-library-lock-has-its-owner-shape",
        ))
    };
    let fields: BTreeMap<&str, &serde_json::value::RawValue> =
        serde_json::from_slice(bytes).map_err(|_| invalid())?;
    let lock = fields.get("lock").ok_or_else(invalid)?;
    let lock: filament_contract_model::CheckedPackageLockV2 =
        serde_json::from_str(lock.get()).map_err(|_| invalid())?;
    Ok(lock)
}

/// A plugin counterexample [`PluginReplayContext::request`] could not build a
/// replay request for. [`Self::NotReplayable`] settles the item
/// `inconclusive`; every other refusal settles it `failed`.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum PluginReplayRefusal {
    /// The emitted package could not be retained under the caller's replay-input ceiling.
    #[error(transparent)]
    PackageRead(filament_canonical::ReadError),
    /// The occurrence key is neither the `declaration` occurrence of a
    /// checked function declaration nor the occurrence of a requirement
    /// record of the package.
    #[error("missing_declaration/missing-name: the package holds no function declaration or requirement record at {key}")]
    UnknownOccurrence {
        /// The occurrence key.
        key: OccurrenceKey,
    },
    /// The item is not a function-contract item: its counterexample cannot
    /// be replayed as a predicate (FR-098 decides only that a Boolean
    /// function returns `true`).
    #[error("unknown_required_feature/unsupported-feature: the item at {key} is not a function-contract item")]
    NotReplayable {
        /// The occurrence key.
        key: OccurrenceKey,
    },
    /// A resolved library selection has no library source that `check`
    /// resolved. A defensive check: consistent inputs never reach
    /// it.
    #[error(
        "missing_import/missing-selection: no source resolved for the dependency `{identity}`"
    )]
    UnresolvedDependency {
        /// The entry's library identity.
        identity: String,
    },
    /// Two proof bounds name the same domain key, which ADR-013 O-09
    /// forbids.
    #[error("invalid_runtime_input/duplicate-member: two proof bounds name the domain key {key}")]
    DuplicateBoundKey {
        /// The repeated key, in its display form.
        key: String,
    },
    /// The request index is no member of the run's call: a record of the
    /// package that belongs to another function, or an index past the
    /// package's records (FR-404).
    #[error("missing_declaration/missing-name: request index {} is no item of the call", request_index.get())]
    NotACallItem {
        /// The request index.
        request_index: RequestIndex,
    },
    /// The replay pairing key belongs to a different run.
    #[error("invalid-request: run token {received:?} does not match run token {run:?}")]
    ForeignRun {
        /// The run token received with the item.
        received: ReplayRunToken,
        /// The run token that produced this context.
        run: ReplayRunToken,
    },
    /// An invariant of the checked package failed: consistent inputs never
    /// reach it. The item settles `failed`.
    #[error("runtime_invariant: plugin replay request: {0:?}")]
    Fault(InternalFault),
}

impl PluginReplayRefusal {
    /// The outcome-document diagnostic for this refusal, from FSpec FR-272's
    /// closed table. `item_index` is the result item's index.
    pub fn diagnostic(&self, item_index: usize) -> OutcomeDiagnostic {
        let (code, cause) = match self {
            Self::PackageRead(filament_canonical::ReadError::Limit(_)) => {
                (Code::StageLimitExceeded, Some("replay.input_bytes"))
            }
            Self::PackageRead(filament_canonical::ReadError::Allocation { .. }) => {
                (Code::ResourceExhausted, Some("storage"))
            }
            Self::PackageRead(
                filament_canonical::ReadError::Malformed { .. }
                | filament_canonical::ReadError::NumberOutOfRange { .. },
            ) => (Code::RuntimeInvariant, Some("established-invariant-broken")),
            Self::PackageRead(_) => (Code::RuntimeInvariant, Some("established-invariant-broken")),
            Self::UnknownOccurrence { .. } => (Code::MissingDeclaration, Some("missing-name")),
            Self::NotReplayable { .. } => {
                (Code::UnknownRequiredFeature, Some("unsupported-feature"))
            }
            Self::UnresolvedDependency { .. } => (Code::MissingImport, Some("missing-selection")),
            Self::DuplicateBoundKey { .. } => (Code::InvalidRuntimeInput, Some("duplicate-member")),
            Self::NotACallItem { .. } => (Code::MissingDeclaration, Some("missing-name")),
            Self::ForeignRun { .. } => (Code::InvalidRequest, None),
            Self::Fault(_) => (Code::RuntimeInvariant, Some("established-invariant-broken")),
        };
        OutcomeDiagnostic::new(
            cause,
            code.as_str(),
            None,
            format!("result item {item_index}: {self}"),
        )
    }

    /// The item's terminal record, naming `plugin`. `NotReplayable` settles
    /// `inconclusive` with `replay-refused` and the code
    /// `unknown_required_feature`, with no replay result; every other
    /// refusal settles `failed`, its diagnostic going in the outcome
    /// document ([`Self::diagnostic`]).
    pub fn record(&self, request_index: RequestIndex, plugin: BackendId) -> TerminalRecord {
        match self {
            Self::NotReplayable { .. } => settled_record(
                request_index,
                plugin,
                TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(
                    Code::UnknownRequiredFeature,
                )),
                SettledEvidence::default(),
            ),
            Self::PackageRead(_)
            | Self::UnknownOccurrence { .. }
            | Self::UnresolvedDependency { .. }
            | Self::DuplicateBoundKey { .. }
            | Self::NotACallItem { .. }
            | Self::ForeignRun { .. }
            | Self::Fault(_) => TerminalRecord::failed(request_index, plugin),
        }
    }
}
