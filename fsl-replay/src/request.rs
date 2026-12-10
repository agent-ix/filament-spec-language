// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-071 (ADR-013 O-26): the typed replay request.
//!
//! The request carries the O-25 packet's package reference, selection,
//! replay-source members, and the independently selected function invocation
//! references, plus the FR-070 envelope's state environment, accounting
//! limits and S1-to-S4 stage limits (ADR-013 O-26's "Public type" row), and
//! nothing else. In particular it has no field, accessor or
//! constructor argument typed as a filesystem path, environment-variable
//! name or search location: every recompilation input is reachable only by
//! source lookup in [`ByteProvision`] (QC-1). This module performs no
//! recompilation and no package recomputation -- that is #243's E9.

use std::collections::BTreeMap;
use std::sync::Arc;

use filament_exact::ScalarLimits;

use crate::bounds::{BoundExceeded, ReplayLimits};
use crate::identity::{DeclaredDomain, DefinitionSourceRef, ProfileSelection, SourceRefWire};
use crate::object_environment::ObjectEnvironmentRef;
use crate::target::{
    ModelSubjectTarget, ReplayOverBinding, ReplayTarget, ReplayTargetConversionRefusal,
    RequestTargetWire, TargetMember, TargetSelectionRefusal,
};
use crate::witness::ReplaySource;
use filament_semantic_value::supplied_stop::SuppliedLimits;
use filament_semantic_value::value_path::InvocationDocumentRef;
use filament_semantic_value::value_path::ObservationIdentity;
use fsl_foundation::BackendId;
use fsl_foundation::Code;
use fsl_foundation::{AccountingSetting, Setting, SettingName};
use fsl_package::ObligationIdentity;
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;

mod package;
use filament_contract_model::CheckedRefinementInternal;
pub(crate) use package::FunctionRecord;
pub use package::{ReplayPackage, ReplayPackageAdmissionRefusal};

/// The `filament.value.accounting/v1` scalar environment a replay starts from
/// (FR-071's "state environment"). Opaque to #231: only the executor (#243)
/// interprets individual entries; this type only stores and round-trips
/// them.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct StateEnvironment(Vec<(String, String)>);

impl StateEnvironment {
    /// Wrap an already-read `filament.value.accounting/v1` entry list.
    pub fn new(entries: Vec<(String, String)>) -> Self {
        Self(entries)
    }

    /// The stored `(name, value)` entries, in their original order.
    pub fn entries(&self) -> &[(String, String)] {
        &self.0
    }
}

/// Whether a replay request's stage-limits wire can carry this setting
/// (FR-255 lifecycle caller-limit coverage).
#[implements("FR-255-AC-24", "FR-255-AC-60", "FR-263-AC-3", "FR-399-AC-5")]
pub(crate) const fn is_replay_wire_stage_setting(setting: Setting) -> bool {
    !matches!(
        setting,
        Setting::ReplayInputBytes
            | Setting::FormatOutputBytes
            | Setting::RenderOutputBytes
            | Setting::ExportOutputBytes
            | Setting::ExportNodes
            | Setting::ExportWorkUnits
            | Setting::ExportEvidenceMaxWallTime
            | Setting::ExportEvidenceMaxMemory
            | Setting::ExportEvidenceMaxOutput
            | Setting::ExportEvidenceMaxArtifact
            | Setting::ExploreStates
            | Setting::ExploreTransitions
            | Setting::InspectMaxViewEntries
            | Setting::PrepareCompileWorkUnits
            | Setting::PrepareCodeBytes
            | Setting::ProgressCoveredPositions
            | Setting::SimulationMaxSteps
            | Setting::ExpansionMaxCandidates
            | Setting::ModelCheckWitnessSamples
            | Setting::ModelCheckMaxWalkSteps
            | Setting::ModelCheckMaxWitnessSet
            | Setting::ModelCheckMaxRelationTuples
            | Setting::ModelCheckMaxLiveInstances
            | Setting::ModelCheckMaxStoreBuffer
            | Setting::ModelCheckMaxMessages
            | Setting::TemporalEvidenceFormulaNodes
            | Setting::TemporalEvidenceInstances
            | Setting::TemporalEvidencePositions
            | Setting::TemporalEvidenceValuations
            | Setting::TemporalEvidenceCaptures
            | Setting::TemporalEvidenceSupport
            | Setting::TemporalEvidenceHistorySpan
            | Setting::TemporalEvidenceEvaluationSteps
            | Setting::TemporalEvidenceLineage
            | Setting::TemporalEvidenceVisited
            | Setting::TemporalEvidenceRequestBytes
            | Setting::TemporalEvidenceResultBytes
            | Setting::TemporalEvidenceMemberBytes
            | Setting::MonitorMaxWindowValues
            | Setting::MonitorRetainedPositions
            | Setting::MonitorRetainedIdentities
            | Setting::MonitorMaxActivations
            | Setting::MonitorPreparationWorkUnits
            | Setting::MonitorPreparationStorage
            | Setting::GenerateOutputBytes
            | Setting::GenerateWorkUnits
    ) && !setting.is_item_engine_setting()
}

/// Test oracle for the settings the replay wire omits, independent of the
/// production eligibility predicate.
#[cfg(test)]
pub(crate) const REPLAY_WIRE_OMITTED_STAGE_LIMIT_NAMES: &[&str] = &[
    "replay.input_bytes",
    "format.output_bytes",
    "render.output_bytes",
    "export.output_bytes",
    "export.nodes",
    "export.work_units",
    "export_evidence.max_wall_time",
    "export_evidence.max_memory",
    "export_evidence.max_output",
    "export_evidence.max_artifact",
    "explore.states",
    "explore.transitions",
    "inspect.max_view_entries",
    "prepare.compile_work_units",
    "prepare.code_bytes",
    "progress.covered_positions",
    "simulation.max_steps",
    "expansion.max_candidates",
    "exact_prob.max_witness_paths",
    "exact_prob.max_clocks",
    "exact_prob.max_clock_scale",
    "exact_prob.max_clock_cap",
    "model_check.witness_samples",
    "model_check.max_walk_steps",
    "model_check.max_witness_set",
    "model_check.max_relation_tuples",
    "model_check.max_live_instances",
    "model_check.max_store_buffer",
    "model_check.max_messages",
    "temporal_evidence.formula_nodes",
    "temporal_evidence.instances",
    "temporal_evidence.positions",
    "temporal_evidence.valuations",
    "temporal_evidence.captures",
    "temporal_evidence.support",
    "temporal_evidence.history_span",
    "temporal_evidence.evaluation_steps",
    "temporal_evidence.lineage",
    "temporal_evidence.visited",
    "temporal_evidence.request_bytes",
    "temporal_evidence.result_bytes",
    "temporal_evidence.member_bytes",
    "monitor.max_window_values",
    "monitor.retained_positions",
    "monitor.retained_identities",
    "monitor.max_activations",
    "monitor.preparation_work_units",
    "monitor.preparation_storage",
    "generate.output_bytes",
    "generate.work_units",
    "exact_prob.max_states",
    "exact_prob.max_transitions",
    "exact_prob.max_automaton_states",
    "exact_prob.max_iterations",
    "exact_prob.precision_bits",
    "exact_prob.max_precision_bits",
    "exact_prob.max_rational_bits",
    "exact_prob.max_policy_iterations",
    "statistical.max_samples",
    "statistical.max_draws",
    "statistical.max_cycle_steps",
    "statistical.max_sample_steps",
    "zone_check.max_symbolic_states",
    "zone_check.max_symbolic_transitions",
    "zone_check.max_automaton_states",
    "zone_check.max_zone_bytes",
    "zone_check.max_check_work",
    "task_product.max_work",
    "analysis.retained_bytes",
    "certificate_check.max_certificate_edges",
    "certificate_check.max_certificate_bytes",
    "certificate_check.max_working_bytes",
    "certificate_check.max_rank",
    "schedule.max_demand_points",
    "hybrid.max_solver_steps",
    "hybrid.max_solver_time",
    "smt_encoding.max_constants",
    "smt_encoding.max_applications",
    "smt_encoding.max_monitor_atoms",
    "smt_encoding.max_monitor_states",
    "smt_encoding.max_candidates",
    "smt_encoding.max_script_bytes",
    "smt.max_solver_steps",
    "smt.max_solver_time",
    "plan_search.max_states",
    "plan_search.max_work",
    "plan_search.max_certificate_entries",
    "plan_search.max_check_work",
    "plan_search.max_state_key_bytes",
];

/// The proving run's stage limits (ADR-013 O-26, FR-263): a map from setting
/// name (FR-255) to the bound the proving run configured, so a request never
/// silently substitutes FSL's own compiled-in defaults for the proving run's
/// actual limits (TC-185). A setting with no entry runs at its published
/// default. Decode admits only settings replay can consume. An entry named for
/// an accounting counter replaces the request's accounting limit for that
/// counter (FR-255 Behavior 10).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct StageLimits {
    stages: BTreeMap<Setting, u64>,
    accounting: BTreeMap<AccountingSetting, u64>,
}

impl StageLimits {
    /// The stage entries as `(setting, bound)`, in setting order.
    pub fn iter(&self) -> impl Iterator<Item = (Setting, u64)> + '_ {
        self.stages
            .iter()
            .map(|(setting, bound)| (*setting, *bound))
    }

    /// The accounting-counter entries as `(setting, bound)`, in table order.
    pub fn accounting_entries(&self) -> impl Iterator<Item = (AccountingSetting, u64)> + '_ {
        self.accounting
            .iter()
            .map(|(setting, bound)| (*setting, *bound))
    }

    /// The bound the request gives the stage `setting`, if it carries an
    /// entry.
    pub fn bound(&self, setting: Setting) -> Option<u64> {
        self.stages.get(&setting).copied()
    }

    /// These limits with the stage or accounting limit named `name` (FR-255's
    /// dotted name, such as `s1.input_bytes`) set to `bound`, replacing an
    /// earlier entry of that name (FR-399). Refuses, returning no limits, a
    /// name that is no setting of FR-255's tables, and a setting a request
    /// does not carry: `replay.input_bytes`, which the reader takes as
    /// [`ReplayLimits`], and every setting replay does not consume (FR-255
    /// "Lifecycle caller-limit coverage"), such as `format.output_bytes`,
    /// the `monitor.*` settings and the analysis engines' settings.
    ///
    /// To compile a large source through `compile_admitted`, raise more than
    /// `s1.input_bytes`. An `s1.input_bytes` above `ReplayLimits.input_bytes`
    /// refuses as `AdmittedResource::AboveReader`, so raise
    /// `ReplayLimits::with_input_bytes` with it. A source of real
    /// declarations reaches the `s1.tokens` (100000) and `s1.nodes` (50000)
    /// defaults at a few hundred kilobytes, far below 1 MiB, so raise those
    /// two by name as well. A source whose package is longer than the
    /// `emit.output_bytes` default (16 MiB) raises that limit by name too.
    pub fn with_named(mut self, name: &str, bound: u64) -> Result<Self, StageLimitNameRefusal> {
        match SettingName::from_name(name) {
            Some(SettingName::Stage(setting)) if is_replay_wire_stage_setting(setting) => {
                self.stages.insert(setting, bound);
            }
            Some(SettingName::Accounting(setting)) => {
                self.accounting.insert(setting, bound);
            }
            _ => {
                return Err(StageLimitNameRefusal {
                    name: name.to_owned(),
                })
            }
        }
        Ok(self)
    }

    /// Reads wire entries, admitting the zone-certificate checker settings
    /// only for a ModelGraph request with a zone certificate.
    #[implements("FR-255-AC-49", "FSpec-FR-461-AC-16")]
    fn decode(
        entries: BTreeMap<String, u64>,
        model_graph_certificate: bool,
    ) -> Result<Self, ReplayRequestRefusal> {
        entries
            .into_iter()
            .try_fold(Self::default(), |limits, (name, bound)| {
                if model_graph_certificate
                    && matches!(
                        SettingName::from_name(&name),
                        Some(SettingName::Stage(
                            Setting::CertificateCheckMaxCertificateEdges
                                | Setting::CertificateCheckMaxCertificateBytes
                                | Setting::ZoneCheckMaxCheckWork
                        ))
                    )
                {
                    let setting = match SettingName::from_name(&name) {
                        Some(SettingName::Stage(setting)) => setting,
                        _ => return Err(ReplayRequestRefusal::StageLimitEntry { name }),
                    };
                    let mut limits = limits;
                    limits.stages.insert(setting, bound);
                    Ok(limits)
                } else {
                    limits.with_named(&name, bound).map_err(|refusal| {
                        ReplayRequestRefusal::StageLimitEntry { name: refusal.name }
                    })
                }
            })
    }

    /// The entries as wire `name -> bound`.
    fn to_wire(&self) -> BTreeMap<String, u64> {
        let stages = self
            .stages
            .iter()
            .map(|(setting, bound)| (setting.name().to_owned(), *bound));
        let accounting = self
            .accounting
            .iter()
            .map(|(setting, bound)| (setting.name().to_owned(), *bound));
        stages.chain(accounting).collect()
    }
}

/// FR-399: the name given to [`StageLimits::with_named`] is no limit a stage
/// takes.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("invalid_runtime_input/unknown-member: `{name}` is not a stage limit a request carries")]
pub struct StageLimitNameRefusal {
    /// The name as the caller wrote it.
    pub name: String,
}

impl FromIterator<(Setting, u64)> for StageLimits {
    fn from_iter<T: IntoIterator<Item = (Setting, u64)>>(entries: T) -> Self {
        Self {
            stages: entries.into_iter().collect(),
            accounting: BTreeMap::new(),
        }
    }
}

/// The request's byte provision: every recompilation input the package
/// reference names, keyed by the source's authority and identity. This type
/// defines no path-, environment-variable- or search-location-typed
/// accessor anywhere (FR-071-AC-2): [`Self::get`] is the only way to reach
/// an entry, and it takes a source reference.
#[derive(Clone, Default, Eq, PartialEq)]
pub struct ByteProvision {
    bytes: BTreeMap<(String, String), Arc<Vec<u8>>>,
    entries: Vec<(String, String, Arc<Vec<u8>>)>,
    documents: Vec<Arc<Vec<u8>>>,
}

/// FR-073-AC-2: never the entries' raw bytes -- only each entry's source and
/// byte length.
impl std::fmt::Debug for ByteProvision {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map()
            .entries(
                self.bytes
                    .iter()
                    .map(|(source, bytes)| (source, bytes.len())),
            )
            .finish()
    }
}

impl ByteProvision {
    /// Construct a source-keyed provision and require every named source.
    /// Names retain the caller's contextual location in a missing-input refusal.
    pub fn admit<'a>(
        entries: Vec<(String, String, Vec<u8>)>,
        documents: Vec<Vec<u8>>,
        named: impl IntoIterator<Item = (String, &'a DefinitionSourceRef)>,
    ) -> Result<Self, ReplayRequestRefusal> {
        let mut bytes = BTreeMap::new();
        let mut preserved = Vec::with_capacity(entries.len());
        for (authority, identity, content) in entries {
            let content = Arc::new(content);
            bytes.insert((authority.clone(), identity.clone()), Arc::clone(&content));
            preserved.push((authority, identity, content));
        }
        let provision = Self {
            bytes,
            entries: preserved,
            documents: documents.into_iter().map(Arc::new).collect(),
        };
        for (named_by, source) in named {
            if provision.get(source).is_none() {
                return Err(ReplayRequestRefusal::IncompleteByteProvision {
                    requested: format!("{} {}", source.authority(), source.identity()),
                    named_by,
                });
            }
        }
        Ok(provision)
    }

    /// Look up an entry by the source it is provided for. The only public
    /// accessor this type has; there is no path- or location-typed
    /// alternative.
    pub fn get(&self, source: &DefinitionSourceRef) -> Option<&[u8]> {
        self.bytes
            .get(&(source.authority().to_owned(), source.identity().to_owned()))
            .map(|bytes| bytes.as_slice())
    }

    /// Every named source occurrence, retaining duplicates until replay has
    /// resolved whether they bind the same selected observation artifact.
    pub(crate) fn entries(&self) -> impl Iterator<Item = (&str, &str, &[u8])> {
        self.entries.iter().map(|(authority, identity, bytes)| {
            (authority.as_str(), identity.as_str(), bytes.as_slice())
        })
    }

    /// The domain package and state documents the provision carries, each
    /// identified by what it declares (QC-1).
    pub(crate) fn documents(&self) -> impl Iterator<Item = &[u8]> {
        self.documents.iter().map(|bytes| bytes.as_slice())
    }

    /// The state documents among them, keyed by the reference each declares.
    pub(crate) fn snapshots(&self) -> fsl_semantics::model::observation::DocumentProvision {
        self.documents()
            .filter_map(|bytes| {
                fsl_semantics::model::observation::document_reference(bytes)
                    .map(|reference| (reference, bytes.to_vec()))
            })
            .collect()
    }

    /// The domain package documents among them: every document that is no
    /// state document.
    pub(crate) fn package_documents(&self) -> impl Iterator<Item = Arc<Vec<u8>>> + '_ {
        self.documents()
            .zip(&self.documents)
            .filter(|(bytes, _)| {
                fsl_semantics::model::observation::document_reference(bytes).is_none()
            })
            .map(|(_, bytes)| Arc::clone(bytes))
    }
}

/// One entry of the package reference's `dependencies` (FSpec FR-323,
/// ADR-015 D-4): a dependency of the proved package, with its own lock
/// `sources`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DependencyEntry {
    identity: LibraryName,
    sources: Vec<DefinitionSourceRef>,
    refinement_internals: Option<Vec<CheckedRefinementInternal>>,
}

impl DependencyEntry {
    /// The library identity.
    pub fn identity(&self) -> &LibraryName {
        &self.identity
    }
    /// The dependency's own lock `sources`.
    pub fn sources(&self) -> &[DefinitionSourceRef] {
        &self.sources
    }
    /// The optional internal-step lists supplied for this dependency.
    pub fn refinement_internals(&self) -> Option<&[CheckedRefinementInternal]> {
        self.refinement_internals.as_deref()
    }
}

/// A [`DependencyEntry`] in wire-packet shape: `identity`,
/// and its source references.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DependencyEntryWire {
    /// The library identity; non-empty.
    pub identity: String,
    /// The dependency's lock `sources`.
    pub sources: Vec<SourceRefWire>,
    /// The dependency lock's internal-step lists; omission supplies no list.
    pub refinement_internals: Option<Vec<CheckedRefinementInternal>>,
}

/// FR-071/ADR-013 O-26: the typed replay request. Every
/// recompilation input is reachable only through [`ByteProvision::get`].
#[derive(Clone, Debug)]
pub struct ReplayRequest {
    encoded_input_bytes: usize,
    package: ReplayPackage,
    package_name: String,
    sources: Vec<DefinitionSourceRef>,
    refinement_internals: Option<Vec<CheckedRefinementInternal>>,
    dependencies: Vec<DependencyEntry>,
    replay_target: Option<ReplayTarget>,
    model_subject_target: Option<ModelSubjectTarget>,
    over: Option<ReplayOverBinding>,
    source: ReplaySource,
    source_invocation: Option<InvocationDocumentRef>,
    invocation: Option<InvocationDocumentRef>,
    observation: Option<ObservationIdentity>,
    /// The `validated-witness` certificate supplied with a hybrid replay.
    hybrid_certificate: Option<serde_json::Value>,
    profile_selections: Vec<ProfileSelection>,
    obligation_identity: ObligationIdentity,
    backend: BackendId,
    state_environment: StateEnvironment,
    accounting_limits: ScalarLimits,
    stage_limits: StageLimits,
    supplied_limits: SuppliedLimits,
    object_environment: Option<ObjectEnvironmentRef>,
    declared_domains: Vec<DeclaredDomain>,
    byte_provision: ByteProvision,
    replay_limits: ReplayLimits,
}

impl ReplayRequest {
    /// Extend the original FR-071 measurement by the unique external package
    /// artifacts consumed after decode. Callers supply no root length here.
    pub(crate) fn check_external_package_bytes(
        &self,
        lengths: impl IntoIterator<Item = usize>,
    ) -> Result<(), ReplayRequestRefusal> {
        let actual = lengths
            .into_iter()
            .fold(self.encoded_input_bytes as u128, |total, length| {
                total.saturating_add(length as u128)
            });
        if actual > u128::from(self.replay_limits.input_bytes) {
            return Err(BoundExceeded {
                bound: self.replay_limits.input_bytes,
                actual,
            }
            .into());
        }
        Ok(())
    }

    /// The `replay.input_bytes` allowance a recompile charges each library
    /// package against as the package is emitted, so the bound refuses before
    /// the closure's later libraries and the root unit are compiled.
    pub(crate) fn external_package_allowance(&self) -> crate::spine::ExternalPackageBytes {
        crate::spine::ExternalPackageBytes {
            spent: self.encoded_input_bytes as u128,
            bound: self.replay_limits.input_bytes,
        }
    }

    /// The complete raw package retained for native admission before evaluation.
    pub fn package(&self) -> &ReplayPackage {
        &self.package
    }

    /// The request's input-size limit, retained from decode for every later
    /// recompilation of this request.
    pub fn limits(&self) -> ReplayLimits {
        self.replay_limits
    }

    /// The proved package lock's supplied internal-step lists.
    pub fn refinement_internals(&self) -> Option<&[CheckedRefinementInternal]> {
        self.refinement_internals.as_deref()
    }
    /// The package manifest's top-level name this request replays.
    pub fn package_name(&self) -> &str {
        &self.package_name
    }
    /// The package's declared source references.
    pub fn sources(&self) -> &[DefinitionSourceRef] {
        &self.sources
    }
    /// The package reference's `dependencies`, in request order (FSpec
    /// FR-323, ADR-015 D-4).
    pub fn dependencies(&self) -> &[DependencyEntry] {
        &self.dependencies
    }
    /// The replay target (FSpec FR-323), when this source selects through
    /// one. A model-graph request selects its claim from the evidence
    /// envelope identity. A present target is held as typed names only. No
    /// constructor or decoder on this type ever accepts a bare `&str` or
    /// `String` in a target position (FR-071-AC-3), and no `impl
    /// From<&str>`/`impl From<String>` exists that could satisfy one
    /// implicitly.
    pub fn replay_target(&self) -> Option<&ReplayTarget> {
        self.replay_target.as_ref()
    }

    /// The typed internal model selector, absent for external FR-323 replay.
    pub(crate) fn model_subject_target(&self) -> Option<&ModelSubjectTarget> {
        self.model_subject_target.as_ref()
    }
    /// The object selected for a temporal clause's `over` parameter, when
    /// this is an observed temporal replay request (FR-331).
    pub fn over(&self) -> Option<&ReplayOverBinding> {
        self.over.as_ref()
    }
    /// The replay source: a witness transcript, canonical inputs, or a typed
    /// observed-temporal or hybrid counterexample (FR-331).
    pub fn source(&self) -> &ReplaySource {
        &self.source
    }
    /// The certificate supplied with a hybrid replay, as the request wrote it.
    pub fn hybrid_certificate(&self) -> Option<&serde_json::Value> {
        self.hybrid_certificate.as_ref()
    }
    /// The semantic profile selections in effect for the proving run
    /// (ADR-013 O-25/QC-8: one of the #231 envelope members O-26 carries
    /// into the request). Each was validated against the closed known set
    /// at decode time.
    pub fn profile_selections(&self) -> &[ProfileSelection] {
        &self.profile_selections
    }
    /// The obligation this request replays: the ADR-013 O-09 obligation
    /// digest, as on the frame and state-clause paths (ADR-013 O-26).
    pub fn obligation_identity(&self) -> ObligationIdentity {
        self.obligation_identity.clone()
    }
    /// The backend that produced the originating counterexample.
    pub fn backend(&self) -> &BackendId {
        &self.backend
    }
    /// The scalar environment the replay starts from.
    pub fn state_environment(&self) -> &StateEnvironment {
        &self.state_environment
    }
    /// The accounting limits the replay run itself is charged against: the
    /// wire's `accounting_limits` with each counter its `stage_limits` names
    /// replaced by the entry (FR-255 Behavior 10).
    pub fn accounting_limits(&self) -> ScalarLimits {
        self.accounting_limits
    }
    /// The stage limits copied from the proving run, by setting.
    pub fn stage_limits(&self) -> &StageLimits {
        &self.stage_limits
    }

    /// The effective supplied-value helper ceilings (FSpec FR-323
    /// `limits.supplied`): the request's own, or each published default when
    /// the caller stated none. A defaulted request and one that states the
    /// defaults are the same request.
    pub fn supplied_limits(&self) -> SuppliedLimits {
        self.supplied_limits
    }
    /// The snapshot document that supplies the call's object environment
    /// (FR-071, FR-098), when the request names one. The request never
    /// reads it: the executor admits it by FR-106.
    pub fn object_environment(&self) -> Option<&ObjectEnvironmentRef> {
        self.object_environment.as_ref()
    }
    /// The declared domains of the proving run: the caller-substituted
    /// ADR-014 B-4 bounds the obligation was proved over (FR-071).
    pub fn declared_domains(&self) -> &[DeclaredDomain] {
        &self.declared_domains
    }
    /// The invocation reference selected by the replay source. This remains
    /// separate from the product request's selected invocation so source
    /// metadata survives minimization and request round trips.
    pub fn source_invocation(&self) -> Option<&InvocationDocumentRef> {
        self.source_invocation.as_ref()
    }
    /// The exact function invocation document selected by the product replay
    /// request. Decode requires it to equal the source-selected reference.
    pub fn invocation(&self) -> Option<&InvocationDocumentRef> {
        self.invocation.as_ref()
    }
    /// The independently selected observation identity for function parameter paths (FSpec FR-207).
    pub fn observation(&self) -> Option<&ObservationIdentity> {
        self.observation.as_ref()
    }
    /// The source-keyed byte provision. The only way to reach a
    /// recompilation input's bytes (FR-071-AC-2).
    pub fn byte_provision(&self) -> &ByteProvision {
        &self.byte_provision
    }
}

impl ReplayRequestWire {
    /// The checked package's identity and document-type contract version.
    #[implements("FR-404-AC-2", "FR-404-AC-5")]
    pub fn package_id(&self) -> Result<crate::PackageId, ReplayRequestRefusal> {
        self.package.package_id()
    }

    /// The accounting limits the replay runs under and any identity binds
    /// (FR-255 Behavior 10): `accounting_limits` with each counter a
    /// `stage_limits` entry names replaced by the entry's bound. Computed
    /// here once; [`ReplayRequest::accounting_limits`] returns it, so the
    /// split between the two members never reaches a claim.
    pub fn effective_accounting_limits(&self) -> ScalarLimits {
        crate::limits::AccountingLimits::with_entries(
            self.accounting_limits,
            self.stage_limits.iter().filter_map(|(name, bound)| {
                match SettingName::from_name(name) {
                    Some(SettingName::Accounting(setting)) => Some((setting, *bound)),
                    _ => None,
                }
            }),
        )
    }
}

/// The in-process shape [`ReplayRequest::decode`] reads: the FR-323
/// members (`package`, `selection`, `state_environment`, `limits`,
/// `replay`) plus the QC-1 byte provision. It is never read from bytes, so
/// its complete raw package retains its own contract version. Decoding this
/// input descriptor does not grant native package authority.
#[derive(Clone)]
pub struct ReplayRequestWire {
    /// The complete raw checked-package document, admitted natively before replay.
    pub package: ReplayPackage,
    /// The semantic profile selections; each must name a known profile.
    pub profile_selections: Vec<ProfileSelection>,
    /// The package reference's `dependencies`, one per entry of the proved
    /// package's `dependency_selections`.
    pub dependencies: Vec<DependencyEntryWire>,
    /// The replay target: the FSpec FR-323 target members, exactly one of
    /// which a decodable request carries.
    pub replay_target: RequestTargetWire,
    /// The replay source: a witness transcript, canonical inputs, or a typed
    /// observed-temporal or hybrid counterexample (FR-331).
    pub source: ReplaySource,
    /// The exact function invocation document selected by the replay request
    /// (FSpec FR-323). It is required for every function target, including
    /// ClaimFree, and forbidden for other target kinds.
    pub invocation: Option<InvocationDocumentRef>,
    /// The caller-selected observation identity for a function replay target (FSpec FR-207).
    pub observation: Option<ObservationIdentity>,
    /// The independently selected invocation identity carried by a
    /// Witness/Input source; it must equal `invocation`. ClaimFree has no
    /// source invocation member.
    pub source_invocation: Option<InvocationDocumentRef>,
    /// The `validated-witness` certificate accompanying a hybrid replay (FSpec
    /// FR-652); a request of another source refuses it at `/replay/certificate`.
    pub certificate: Option<serde_json::Value>,
    /// The obligation this request replays.
    pub obligation_identity: ObligationIdentity,
    /// The provider identity of the backend that produced the originating
    /// counterexample (ADR-013 O-19: the identity string alone).
    pub backend: String,
    /// The scalar environment the replay starts from.
    pub state_environment: StateEnvironment,
    /// The accounting limits the replay run itself is charged against.
    pub accounting_limits: ScalarLimits,
    /// The stage limits copied from the proving run: setting name (FR-255)
    /// to bound. Decode refuses a name that is no setting of either table,
    /// and `replay.input_bytes` or `format.output_bytes`. A name that is an accounting counter
    /// replaces that counter of `accounting_limits`.
    pub stage_limits: BTreeMap<String, u64>,
    /// The supplied-value helper ceilings (FSpec FR-323 `limits.supplied`),
    /// not a stage setting. `None` is a caller who stated none: each ceiling
    /// resolves to its published default before the request is read, so the
    /// request is the same one a caller stating those defaults makes. A
    /// wire object that names only one ceiling, an unknown member or a
    /// value past `u64` never reaches here: see [`crate::read_supplied_limits`].
    pub supplied_limits: Option<SuppliedLimits>,
    /// The snapshot document that supplies the call's object environment
    /// (FR-071), or `None` for a request that supplies none.
    pub object_environment: Option<ObjectEnvironmentRef>,
    /// The declared domains of the proving run: the caller-substituted
    /// ADR-014 B-4 bounds the obligation was proved over.
    pub declared_domains: Vec<DeclaredDomain>,
    /// `(authority, identity, raw bytes)` per source entry.
    pub byte_provision: Vec<(String, String, Vec<u8>)>,
    /// The domain package and state documents, each identified by what it
    /// declares.
    pub documents: Vec<Vec<u8>>,
}

const KNOWN_SEMANTIC_PROFILES: &[&str] = &["filament.profile.v1"];
/// The role a semantic-profile selection fills in a replay request.
const SEMANTIC_PROFILE_ROLE: &str = "replay.semantic_profile_selections";

/// [`ReplayRequest::decode`]'s structured refusal.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ReplayRequestRefusal {
    /// A field needed to construct the raw package input descriptor is absent
    /// or has the wrong JSON shape. This is not whole-package admission.
    #[error("invalid_package/{cause} at {pointer}: malformed replay package descriptor")]
    PackageMember {
        /// Request-relative RFC 6901 pointer of the descriptor member.
        pointer: String,
        /// The structural input condition.
        cause: PackageMemberCause,
    },
    /// A profile selection names a semantic profile outside the closed
    /// known set: catalog `unknown_profile`/`unsupported-selection`. It
    /// retains the supplied selection and the role it was supplied for, as
    /// that catalog row requires.
    #[error(
        "unknown_profile/unsupported-selection: semantic profile {:?} (value {:?}) is outside the closed set for role {required_role}",
        selection.profile(),
        selection.value()
    )]
    UnknownSemanticProfile {
        /// The supplied selection.
        selection: ProfileSelection,
        /// The role the selection was supplied for.
        required_role: &'static str,
    },
    /// The package reference names a source with no matching
    /// byte-provision entry (`missing_import`/`missing-selection`).
    #[error("missing_import/missing-selection: {named_by} names {requested} with no matching byte-provision entry")]
    IncompleteByteProvision {
        /// The requested source: its authority and identity.
        requested: String,
        /// Where the package reference names it.
        named_by: String,
    },
    /// The `backend` member is empty (`invalid_identifier`, ADR-013 O-19).
    #[error("invalid_identifier: the backend identity is empty")]
    EmptyBackendIdentity,
    /// A `dependencies` entry has an empty identity
    /// (`invalid_identifier`, FR-071-AC-9).
    #[error("invalid_identifier: dependencies entry {index} has an empty identity")]
    EmptyDependencySelection {
        /// The entry's position in `dependencies`.
        index: usize,
    },
    /// A `stage_limits` entry names no setting of FR-255's table, or names
    /// `replay.input_bytes` or `format.output_bytes`, which a request does not carry
    /// (`invalid_runtime_input`/`unknown-member`, FR-263 B2).
    #[error("invalid_runtime_input/unknown-member: stage_limits entry `{name}` is not a setting a request carries")]
    StageLimitEntry {
        /// The entry's name as the request wrote it.
        name: String,
    },
    /// FSpec FR-323 decode rule 1: the request carries none of the three
    /// replay target members
    /// (`invalid_runtime_input`/`missing-member` at `/replay`).
    #[error(
        "invalid_runtime_input/missing-member at /replay: the request carries no replay target"
    )]
    MissingReplayTarget,
    /// FSpec FR-323 decode rule 1: the request carries more than one replay
    /// target member, named in FR-323's order
    /// (`invalid_runtime_input`/`invalid-value` at the last one's pointer).
    #[error("invalid_runtime_input/invalid-value at {}: the request carries more than one replay target ({})", .members.last().map_or("/replay", |member| member.pointer()), join_members(.members))]
    ConflictingReplayTarget {
        /// The members present, in FR-323's order.
        members: Vec<TargetMember>,
    },
    /// FSpec FR-323 decode rule 1: a frame or state-clause request carries
    /// `arguments` (`invalid_runtime_input`/`unknown-member` at
    /// `/replay/arguments`).
    #[error("invalid_runtime_input/unknown-member at /replay/arguments: a {target} request carries no arguments")]
    UnexpectedArguments {
        /// The request's target member.
        target: TargetMember,
    },
    /// FSpec FR-323 decode rule 1: a `function` request carries no
    /// `occurrence_key` (`invalid_runtime_input`/`missing-member` at
    /// `/replay/occurrence_key`).
    #[error("invalid_runtime_input/missing-member at /replay/occurrence_key: a function request carries no occurrence key")]
    MissingOccurrenceKey,
    /// FSpec FR-323 decode rule 1: a frame or state-clause request carries
    /// an occurrence key (`invalid_runtime_input`/`unknown-member` at
    /// `/replay/occurrence_key`).
    #[error("invalid_runtime_input/unknown-member at /replay/occurrence_key: a {target} request carries no occurrence key")]
    UnexpectedOccurrenceKey {
        /// The request's target member.
        target: TargetMember,
    },
    /// A request carries `function_owner` without `function`
    /// (`invalid_runtime_input`/`unknown-member` at
    /// `/replay/function_owner`).
    #[error("invalid_runtime_input/unknown-member at /replay/function_owner: a function_owner names the owner of a `function` and the request carries none")]
    FunctionOwnerWithoutFunction,
    /// The request supplies an observed `over` binding for a function or
    /// frame target, which has no temporal clause binding.
    #[error("invalid_runtime_input/unknown-member at /replay/over: only a state-clause target accepts over")]
    UnexpectedOverBinding,
    /// A replay request supplies a certificate for a non-hybrid source.
    #[error("invalid_runtime_input/unknown-member at /replay/certificate: only a hybrid request carries a certificate")]
    UnexpectedCertificate,
    /// A hybrid replay request's certificate names a form other than
    /// `validated-witness`.
    #[error("invalid_runtime_input/invalid-value at /replay/certificate/type: hybrid replay accepts only a validated-witness certificate")]
    InvalidCertificateType,
    /// A model-graph request carries a generic target instead of selecting
    /// its claim from the evidence envelope identity.
    #[error("invalid_runtime_input/unknown-member at {pointer}: model-graph replay selects its claim from the evidence envelope", pointer = .member.map_or("/replay", TargetMember::pointer))]
    UnexpectedModelGraphTarget {
        /// The supplied target member, when present.
        member: Option<TargetMember>,
    },
    /// Function replay must carry matching, well-formed source and request
    /// invocation document identities; other targets carry neither.
    #[error("invalid_runtime_input/{cause} at {pointer}: function replay invocation identity is refused", cause = .cause.as_str())]
    InvocationIdentity {
        /// The exact member whose presence or value is refused.
        pointer: &'static str,
        /// The request member refusal category.
        cause: InvocationIdentityCause,
    },
    /// A function request must carry an observation identity selected by its
    /// source metadata; this wire source currently exposes no such metadata.
    /// Other target kinds cannot carry one (FSpec FR-207).
    #[error(
        "invalid_runtime_input/{cause_name} at {pointer}: function observation cannot be bound to source metadata",
        cause_name = .cause.as_str()
    )]
    ObservationIdentity {
        /// The exact member whose presence or value is refused.
        pointer: &'static str,
        /// The request member refusal category.
        cause: InvocationIdentityCause,
    },
    /// The source-selected invocation or snapshot identity is provisioned
    /// more than once with different raw bytes.
    #[error("identity_content_conflict/invalid-value at /replay/observation: selected source artifact has conflicting bytes")]
    IdentityContentConflict,
    /// The encoded request exceeds the configured reader bound.
    #[error(transparent)]
    BoundExceeded(#[from] BoundExceeded),
}

/// Why a function invocation or observation identity member is refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InvocationIdentityCause {
    /// A required invocation reference is absent.
    Missing,
    /// A reference is malformed or conflicts with the other selection.
    Invalid,
    /// A non-function target carries an invocation reference.
    Unknown,
    /// The source does not expose an independently selected observation.
    SourceUnavailable,
}

impl InvocationIdentityCause {
    /// The stable catalog cause.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Missing => "missing-member",
            Self::Invalid => "invalid-value",
            Self::Unknown => "unknown-member",
            Self::SourceUnavailable => "invalid-value",
        }
    }
}

/// A structural field condition in a raw replay package descriptor.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum PackageMemberCause {
    /// The required member is absent.
    #[error("missing-member")]
    Missing,
    /// The member has the wrong JSON kind.
    #[error("wrong-value-kind")]
    WrongKind,
    /// A function node records a `check_mode` other than the one its
    /// recompile gives (FR-098-AC-34).
    #[error("check-mode-mismatch")]
    CheckModeMismatch,
}

impl PackageMemberCause {
    /// The stable structural-input cause spelling.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Missing => "missing-member",
            Self::WrongKind => "wrong-value-kind",
            Self::CheckModeMismatch => "check-mode-mismatch",
        }
    }

    /// Every structural-input cause in catalog order.
    #[must_use]
    pub fn all() -> &'static [Self] {
        &[Self::Missing, Self::WrongKind, Self::CheckModeMismatch]
    }

    /// Resolve only a catalogued spelling.
    #[must_use]
    pub fn from_code(code: &str) -> Option<Self> {
        Self::all()
            .iter()
            .copied()
            .find(|cause| cause.as_str() == code)
    }
}

fn join_members(members: &[TargetMember]) -> String {
    members
        .iter()
        .map(|member| member.name())
        .collect::<Vec<_>>()
        .join(", ")
}

/// FSpec FR-323 decode rule 1 over a request's target: exactly one target
/// member, and `arguments` or an occurrence key only on a function request.
fn decode_target(wire: RequestTargetWire) -> Result<ReplayTarget, ReplayRequestRefusal> {
    let RequestTargetWire {
        members,
        arguments,
        occurrence_key,
        over: _,
    } = wire;
    let target = members.select().map_err(|refusal| match refusal {
        TargetSelectionRefusal::Missing => ReplayRequestRefusal::MissingReplayTarget,
        TargetSelectionRefusal::Conflicting { members } => {
            ReplayRequestRefusal::ConflictingReplayTarget { members }
        }
        TargetSelectionRefusal::OwnerWithoutFunction => {
            ReplayRequestRefusal::FunctionOwnerWithoutFunction
        }
    })?;
    let member = target
        .member()
        .map_err(|_| ReplayRequestRefusal::MissingReplayTarget)?;
    if member == TargetMember::Function {
        let Some(key) = occurrence_key else {
            return Err(ReplayRequestRefusal::MissingOccurrenceKey);
        };
        return Ok(match target {
            ReplayTarget::Declaration {
                kind, name, owner, ..
            } => ReplayTarget::Declaration {
                kind,
                name,
                owner,
                occurrence_key: Some(key),
            },
            other @ (ReplayTarget::FrameOperation(_) | ReplayTarget::ModelSubject(_)) => other,
        });
    }
    if arguments {
        return Err(ReplayRequestRefusal::UnexpectedArguments { target: member });
    }
    if occurrence_key.is_some() {
        return Err(ReplayRequestRefusal::UnexpectedOccurrenceKey { target: member });
    }
    Ok(target)
}

impl ReplayRequestRefusal {
    /// The catalog code of this refusal.
    pub fn code(&self) -> Code {
        match self {
            Self::PackageMember { .. } => Code::InvalidPackage,
            Self::UnknownSemanticProfile { .. } => Code::UnknownProfile,
            Self::IncompleteByteProvision { .. } => Code::MissingImport,
            Self::EmptyDependencySelection { .. } | Self::EmptyBackendIdentity => {
                Code::InvalidIdentifier
            }
            Self::StageLimitEntry { .. }
            | Self::MissingReplayTarget
            | Self::MissingOccurrenceKey
            | Self::FunctionOwnerWithoutFunction
            | Self::ConflictingReplayTarget { .. }
            | Self::UnexpectedArguments { .. }
            | Self::UnexpectedOccurrenceKey { .. }
            | Self::UnexpectedOverBinding
            | Self::UnexpectedCertificate
            | Self::InvalidCertificateType
            | Self::UnexpectedModelGraphTarget { .. } => Code::InvalidRuntimeInput,
            Self::IdentityContentConflict => Code::IdentityContentConflict,
            Self::InvocationIdentity { .. } | Self::ObservationIdentity { .. } => {
                Code::InvalidRuntimeInput
            }
            Self::BoundExceeded(_) => Code::StageLimitExceeded,
        }
    }

    /// The catalog cause tag of a replay-target refusal (FSpec FR-323 decode
    /// rule 1); `None` for every other refusal, whose text names its own.
    pub fn cause(&self) -> Option<&'static str> {
        match self {
            Self::PackageMember { cause, .. } => Some(cause.as_str()),
            Self::MissingReplayTarget | Self::MissingOccurrenceKey => Some("missing-member"),
            Self::ConflictingReplayTarget { .. } => Some("invalid-value"),
            Self::UnexpectedArguments { .. }
            | Self::UnexpectedOccurrenceKey { .. }
            | Self::FunctionOwnerWithoutFunction
            | Self::UnexpectedOverBinding
            | Self::UnexpectedCertificate
            | Self::UnexpectedModelGraphTarget { .. } => Some("unknown-member"),
            Self::InvalidCertificateType => Some("invalid-value"),
            Self::IncompleteByteProvision { .. } => Some("missing-selection"),
            Self::InvocationIdentity { cause, .. } => Some(cause.as_str()),
            Self::ObservationIdentity { cause, .. } => Some(cause.as_str()),
            Self::IdentityContentConflict => Some("invalid-value"),
            _ => None,
        }
    }

    /// The RFC 6901 pointer of a replay-target refusal; `None` for every
    /// other refusal.
    pub fn pointer(&self) -> Option<&str> {
        match self {
            Self::PackageMember { pointer, .. } => Some(pointer),
            Self::MissingReplayTarget => Some("/replay"),
            Self::MissingOccurrenceKey => Some("/replay/occurrence_key"),
            Self::ConflictingReplayTarget { members } => {
                Some(members.last().map_or("/replay", |member| member.pointer()))
            }
            Self::UnexpectedArguments { .. } => Some("/replay/arguments"),
            Self::FunctionOwnerWithoutFunction => Some(crate::target::FUNCTION_OWNER_POINTER),
            Self::UnexpectedOccurrenceKey { .. } => Some("/replay/occurrence_key"),
            Self::UnexpectedOverBinding => Some("/replay/over"),
            Self::UnexpectedCertificate => Some("/replay/certificate"),
            Self::InvalidCertificateType => Some("/replay/certificate/type"),
            Self::UnexpectedModelGraphTarget { member } => {
                Some(member.map_or("/replay", TargetMember::pointer))
            }
            Self::InvocationIdentity { pointer, .. } => Some(pointer),
            Self::ObservationIdentity { pointer, .. } => Some(pointer),
            Self::IdentityContentConflict => Some("/replay/observation"),
            _ => None,
        }
    }
}

/// The reader's own measurement of `wire`'s encoded size (FR-071-AC-7): the
/// sum of every variable-length member's own byte length -- the
/// byte-provision entries' actual raw bytes among them -- never a
/// caller-declared number a request could understate to launder an
/// oversized byte provision past the bound (B3).
#[implements("FR-071-AC-7")]
fn measured_encoded_bytes(wire: &ReplayRequestWire) -> usize {
    let mut bytes = 0usize;
    let mut add = |length| bytes = bytes.saturating_add(length);
    add(wire.package.bytes().len());
    if let Some(certificate) = &wire.certificate {
        add(certificate.to_string().len());
    }
    for selection in &wire.profile_selections {
        add(selection.profile().len());
        add(selection.value().len());
    }
    for name in wire.stage_limits.keys() {
        add(name.len());
        add(std::mem::size_of::<u64>());
    }
    for entry in &wire.dependencies {
        add(entry.identity.len());
        for source in &entry.sources {
            add(DefinitionSourceRef::wire_len(source));
        }
        if let Some(rows) = &entry.refinement_internals {
            for row in rows {
                // Typed sequence slots also bound empty names and entries;
                // no serialization or retained clone is needed to count them.
                add(std::mem::size_of::<CheckedRefinementInternal>());
                add(row.refinement.len());
                for internal in &row.internal {
                    add(std::mem::size_of::<Box<str>>());
                    add(internal.len());
                }
            }
        }
    }
    add(wire.replay_target.members.measured_bytes());
    if let Some(over) = &wire.replay_target.over {
        add(over.population.as_str().len());
        add(over.key.len());
    }
    add(wire.backend.len());
    for (name, value) in wire.state_environment.entries() {
        add(name.len());
        add(value.len());
    }
    for (authority, identity, value) in &wire.byte_provision {
        add(authority.len());
        add(identity.len());
        add(value.len());
    }
    for declared in &wire.declared_domains {
        add(crate::witness::finite_bound_bytes(declared.bound()));
    }
    for reference in [&wire.source_invocation, &wire.invocation]
        .into_iter()
        .flatten()
    {
        add(reference.authority.len());
        add(reference.identity.len());
        add(reference.revision_namespace.len());
        add(reference.revision.len());
    }
    if let Some(observation) = &wire.observation {
        add(observation.authority.len());
        add(observation.identity.len());
    }
    add(wire.source.measured_bytes());
    if let Some(environment) = &wire.object_environment {
        let labels = environment.identity();
        add(labels.authority.len());
        add(labels.identity.len());
    }
    bytes
}

/// Which sources a decoded request's byte provision must cover.
#[derive(Clone, Copy)]
enum Provision {
    /// Every source the package and its dependencies name (FR-071-AC-5).
    Sources,
    /// None: the replay reads the package bytes alone (FR-850).
    Documents,
}

impl ReplayRequest {
    /// Decode a request from `wire`. The size-bound and semantic-profile
    /// checks happen before the byte provision or package reference is read
    /// at all: no package lookup or byte-provision access is observed
    /// before either refusal.
    pub fn decode(
        wire: ReplayRequestWire,
        limits: ReplayLimits,
    ) -> Result<Self, ReplayRequestRefusal> {
        Self::decode_with(wire, limits, Provision::Sources)
    }

    /// FR-850, FR-940: [`Self::decode`] for a replay over checked package
    /// bytes. The request's documents supply package inputs; source entries do
    /// not resolve or compile package sources, but remain available for the
    /// function-source observation admission selected by FR-197.
    pub fn decode_package_route(
        wire: ReplayRequestWire,
        limits: ReplayLimits,
    ) -> Result<Self, ReplayRequestRefusal> {
        Self::decode_with(wire, limits, Provision::Documents)
    }

    /// Decode the shared request members for an internal typed model replay.
    /// This path is constructed in process and never decodes FR-323 JSON.
    #[implements("FR-071-AC-34")]
    pub(crate) fn decode_model_subject(
        wire: ReplayRequestWire,
        target: ModelSubjectTarget,
        limits: ReplayLimits,
        package_route: bool,
    ) -> Result<Self, ReplayRequestRefusal> {
        let expected_model =
            fsl_package::ModelIdentity::new(target.model_root().package().to_owned());
        if wire.obligation_identity.node() != target.model_root()
            || wire.obligation_identity.model() != Some(&expected_model)
            || wire.obligation_identity.ordinal() != 0
        {
            return Err(ReplayRequestRefusal::MissingReplayTarget);
        }
        Self::decode_with_target(
            wire,
            limits,
            if package_route {
                Provision::Documents
            } else {
                Provision::Sources
            },
            Some(target),
        )
    }

    #[ix_trace_rs::string_edge]
    #[implements("FR-071-AC-33")]
    fn decode_with(
        wire: ReplayRequestWire,
        limits: ReplayLimits,
        provision: Provision,
    ) -> Result<Self, ReplayRequestRefusal> {
        Self::decode_with_target(wire, limits, provision, None)
    }

    #[implements("FR-071-AC-33", "FR-071-AC-34")]
    #[implements("FR-255-AC-49", "FSpec-FR-461-AC-16")]
    fn decode_with_target(
        mut wire: ReplayRequestWire,
        limits: ReplayLimits,
        provision: Provision,
        model_subject_target: Option<ModelSubjectTarget>,
    ) -> Result<Self, ReplayRequestRefusal> {
        let encoded_input_bytes = measured_encoded_bytes(&wire);
        BoundExceeded::check(encoded_input_bytes, limits)?;
        if let Some(certificate) = &wire.certificate {
            if !matches!(&wire.source, ReplaySource::Hybrid(_))
                || wire.replay_target.members.state_clause.is_none()
            {
                return Err(ReplayRequestRefusal::UnexpectedCertificate);
            }
            if certificate.get("type").and_then(serde_json::Value::as_str)
                != Some("validated-witness")
            {
                return Err(ReplayRequestRefusal::InvalidCertificateType);
            }
        }
        // FSpec FR-323 decode rule 1: before any byte-provision rule.
        let (replay_target, over) = if model_subject_target.is_some() {
            if wire.replay_target != RequestTargetWire::default()
                || wire.invocation.is_some()
                || wire.observation.is_some()
                || wire.source_invocation.is_some()
                || !matches!(&wire.source, ReplaySource::ModelTrace)
            {
                return Err(ReplayRequestRefusal::MissingReplayTarget);
            }
            (None, None)
        } else if matches!(&wire.source, ReplaySource::ModelTrace) {
            return Err(ReplayRequestRefusal::MissingReplayTarget);
        } else if matches!(
            wire.source,
            ReplaySource::ModelGraph(_) | ReplaySource::ProtocolAnalysis(_)
        ) {
            let target = std::mem::take(&mut wire.replay_target);
            let member = if target.members.function.is_some() {
                Some(TargetMember::Function)
            } else if target.members.frame_operation.is_some() {
                Some(TargetMember::FrameOperation)
            } else if target.members.state_clause.is_some() {
                Some(TargetMember::StateClause)
            } else {
                None
            };
            if member.is_some()
                || target.arguments
                || target.occurrence_key.is_some()
                || target.over.is_some()
            {
                return Err(ReplayRequestRefusal::UnexpectedModelGraphTarget { member });
            }
            (None, None)
        } else {
            let over = wire.replay_target.over.clone();
            let replay_target = decode_target(std::mem::take(&mut wire.replay_target))?;
            if matches!(wire.source, ReplaySource::Hybrid(_))
                && (replay_target.member() != Ok(TargetMember::StateClause)
                    || replay_target.occurrence_key().is_some()
                    || over.is_some())
            {
                return Err(ReplayRequestRefusal::UnexpectedModelGraphTarget {
                    member: replay_target.member().ok(),
                });
            }
            if over.is_some() && replay_target.member() != Ok(TargetMember::StateClause) {
                return Err(ReplayRequestRefusal::UnexpectedOverBinding);
            }
            (Some(replay_target), over)
        };
        let function_target = replay_target
            .as_ref()
            .is_some_and(|target| target.member() == Ok(TargetMember::Function));
        if function_target {
            let Some(observation) = wire.observation.as_ref() else {
                return Err(ReplayRequestRefusal::ObservationIdentity {
                    pointer: "/replay/observation",
                    cause: InvocationIdentityCause::Missing,
                });
            };
            if observation.authority.is_empty() || observation.identity.is_empty() {
                return Err(ReplayRequestRefusal::ObservationIdentity {
                    pointer: "/replay/observation",
                    cause: InvocationIdentityCause::Invalid,
                });
            }
        } else if wire.observation.is_some() {
            return Err(ReplayRequestRefusal::ObservationIdentity {
                pointer: "/replay/observation",
                cause: InvocationIdentityCause::Unknown,
            });
        }
        let source_selects_invocation = matches!(
            &wire.source,
            ReplaySource::Witness(_) | ReplaySource::Input(_)
        );
        if function_target {
            if source_selects_invocation {
                let Some(source) = wire.source_invocation.as_ref() else {
                    return Err(ReplayRequestRefusal::InvocationIdentity {
                        pointer: "/replay/source/invocation",
                        cause: InvocationIdentityCause::Missing,
                    });
                };
                if !source.is_named() {
                    return Err(ReplayRequestRefusal::InvocationIdentity {
                        pointer: "/replay/source/invocation",
                        cause: InvocationIdentityCause::Invalid,
                    });
                }
                let Some(request) = wire.invocation.as_ref() else {
                    return Err(ReplayRequestRefusal::InvocationIdentity {
                        pointer: "/replay/invocation",
                        cause: InvocationIdentityCause::Missing,
                    });
                };
                if !request.is_named() || request != source {
                    return Err(ReplayRequestRefusal::InvocationIdentity {
                        pointer: "/replay/invocation",
                        cause: InvocationIdentityCause::Invalid,
                    });
                }
            } else {
                if wire.source_invocation.is_some() {
                    return Err(ReplayRequestRefusal::InvocationIdentity {
                        pointer: "/replay/source/invocation",
                        cause: InvocationIdentityCause::Unknown,
                    });
                }
                let Some(request) = wire.invocation.as_ref() else {
                    return Err(ReplayRequestRefusal::InvocationIdentity {
                        pointer: "/replay/invocation",
                        cause: InvocationIdentityCause::Missing,
                    });
                };
                if !request.is_named() {
                    return Err(ReplayRequestRefusal::InvocationIdentity {
                        pointer: "/replay/invocation",
                        cause: InvocationIdentityCause::Invalid,
                    });
                }
            }
        } else if wire.source_invocation.is_some() {
            return Err(ReplayRequestRefusal::InvocationIdentity {
                pointer: "/replay/source/invocation",
                cause: InvocationIdentityCause::Unknown,
            });
        } else if wire.invocation.is_some() {
            return Err(ReplayRequestRefusal::InvocationIdentity {
                pointer: "/replay/invocation",
                cause: InvocationIdentityCause::Unknown,
            });
        }
        for selection in &wire.profile_selections {
            if !KNOWN_SEMANTIC_PROFILES.contains(&selection.profile()) {
                return Err(ReplayRequestRefusal::UnknownSemanticProfile {
                    selection: selection.clone(),
                    required_role: SEMANTIC_PROFILE_ROLE,
                });
            }
        }

        if wire.backend.is_empty() {
            return Err(ReplayRequestRefusal::EmptyBackendIdentity);
        }
        // Once, before the wire is taken apart: this is the value the call
        // runs under and any claim binds (FR-255 Behavior 10).
        let accounting_limits = wire.effective_accounting_limits();
        let model_graph_certificate = match &wire.source {
            ReplaySource::ModelGraph(envelope) => envelope.zone_certificate().is_some(),
            _ => false,
        };
        let stage_limits = StageLimits::decode(wire.stage_limits, model_graph_certificate)?;
        let supplied_limits = wire.supplied_limits.unwrap_or_default();

        // Only past this point does decoding touch the package reference or
        // the byte provision.
        let package::Descriptor {
            name: package_name,
            sources,
            refinement_internals,
        } = wire.package.descriptor()?;
        let sources = sources
            .into_iter()
            .map(DefinitionSourceRef::from_wire)
            .collect::<Vec<_>>();

        let dependencies = wire
            .dependencies
            .into_iter()
            .enumerate()
            .map(|(index, entry)| {
                let identity = LibraryName::new(entry.identity)
                    .map_err(|_| ReplayRequestRefusal::EmptyDependencySelection { index })?;
                let sources = entry
                    .sources
                    .into_iter()
                    .map(DefinitionSourceRef::from_wire)
                    .collect::<Vec<_>>();
                Ok::<_, ReplayRequestRefusal>(DependencyEntry {
                    identity,
                    sources,
                    refinement_internals: entry.refinement_internals,
                })
            })
            .collect::<Result<Vec<_>, _>>()?;

        // Completeness: every named source, the proved package's and each
        // dependency's, must have a matching entry (FR-071-AC-5, AC-9).
        let named = sources
            .iter()
            .enumerate()
            .map(|(index, source)| (format!("sources[{index}]"), source))
            .chain(dependencies.iter().enumerate().flat_map(|(index, entry)| {
                entry.sources.iter().map(move |source| {
                    (
                        format!("dependencies[{index}] ({})", entry.identity.as_str()),
                        source,
                    )
                })
            }));
        let byte_provision = match provision {
            Provision::Sources => ByteProvision::admit(wire.byte_provision, wire.documents, named)?,
            Provision::Documents => {
                ByteProvision::admit(wire.byte_provision, wire.documents, std::iter::empty())?
            }
        };

        Ok(Self {
            encoded_input_bytes,
            package: wire.package,
            package_name,
            sources,
            refinement_internals,
            dependencies,
            replay_target,
            model_subject_target,
            over,
            source: wire.source,
            source_invocation: wire.source_invocation,
            invocation: wire.invocation,
            observation: wire.observation,
            hybrid_certificate: wire.certificate,
            profile_selections: wire.profile_selections,
            obligation_identity: wire.obligation_identity.clone(),
            backend: BackendId::new(wire.backend),
            state_environment: wire.state_environment,
            accounting_limits,
            stage_limits,
            supplied_limits,
            object_environment: wire.object_environment,
            declared_domains: wire.declared_domains,
            byte_provision,
            replay_limits: limits,
        })
    }

    /// This request's members, in wire-packet shape, for round-tripping
    /// through [`Self::decode`] (FR-071-AC-1's construct -> serialize ->
    /// read round trip).
    ///
    /// # Errors
    ///
    /// Returns [`ReplayTargetConversionRefusal::ModelSubject`] for an
    /// internal typed model request, which has no FR-323 wire target.
    #[implements("FR-071-AC-1", "FR-071-AC-34")]
    pub fn to_wire(&self) -> Result<ReplayRequestWire, ReplayTargetConversionRefusal> {
        if self.model_subject_target.is_some() {
            return Err(ReplayTargetConversionRefusal::ModelSubject);
        }
        let mut replay_target = match self.replay_target.clone() {
            Some(target) => RequestTargetWire::try_from(target)?,
            None => RequestTargetWire::default(),
        };
        replay_target.over = self.over.clone();
        Ok(ReplayRequestWire {
            package: self.package.clone(),
            profile_selections: self.profile_selections.clone(),
            dependencies: self
                .dependencies
                .iter()
                .map(|entry| DependencyEntryWire {
                    identity: entry.identity.as_str().to_owned(),
                    sources: entry
                        .sources
                        .iter()
                        .map(DefinitionSourceRef::to_wire)
                        .collect(),
                    refinement_internals: entry.refinement_internals.clone(),
                })
                .collect(),
            replay_target,
            source: self.source.clone(),
            invocation: self.invocation.clone(),
            observation: self.observation.clone(),
            source_invocation: self.source_invocation.clone(),
            certificate: self.hybrid_certificate.clone(),
            obligation_identity: self.obligation_identity.clone(),
            backend: self.backend.as_str().to_owned(),
            state_environment: self.state_environment.clone(),
            accounting_limits: self.accounting_limits,
            stage_limits: self.stage_limits.to_wire(),
            supplied_limits: Some(self.supplied_limits),
            object_environment: self.object_environment.clone(),
            declared_domains: self.declared_domains.clone(),
            documents: self
                .byte_provision
                .documents
                .iter()
                .map(|bytes| bytes.as_ref().clone())
                .collect(),
            byte_provision: self
                .byte_provision
                .entries
                .iter()
                .map(|(authority, identity, bytes)| {
                    (authority.clone(), identity.clone(), bytes.as_ref().clone())
                })
                .collect(),
        })
    }
}

/// Deliberately mutate an unadmitted input document for decoder/admission controls.
#[cfg(test)]
pub(crate) fn mutate_raw_package(
    package: &ReplayPackage,
    mutate: impl FnOnce(&mut serde_json::Value),
) -> ReplayPackage {
    let mut value: serde_json::Value = serde_json::from_slice(package.bytes()).unwrap();
    mutate(&mut value);
    let bytes = serde_json::to_vec(&value).unwrap();
    let document = filament_canonical::read(&bytes, u64::MAX).unwrap();
    let bytes =
        filament_canonical::to_vec(&document.root(), filament_canonical::Limits::new(u64::MAX))
            .unwrap();
    ReplayPackage::read(&bytes, u64::MAX).unwrap()
}

/// Partial JSON descriptor for decoder and claim-receipt tests only; never native authority.
#[cfg(test)]
pub(crate) fn raw_package_descriptor(name: &str, sources: &[SourceRefWire]) -> ReplayPackage {
    let sources = sources.iter().map(|(authority, identity)| serde_json::json!({"authority": authority, "identity": identity})).collect::<Vec<_>>();
    let bytes =
        serde_json::to_vec(&serde_json::json!({"name": name, "lock": {"sources": sources}}))
            .unwrap();
    ReplayPackage::read(&bytes, u64::MAX).unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bounds::DEFAULT_INPUT_BYTES;
    use crate::target::ReplayTargetMembers;
    use filament_exact::Identifier;
    use filament_semantic_value::provenance::OccurrenceKey as OccurrenceKeyForTest;
    use fsl_foundation::QualifiedName;
    use ix_trace_rs::trace;

    fn scalar_limits(seed: u64) -> ScalarLimits {
        ScalarLimits {
            integer_bits: seed,
            decimal_digits: seed,
            scale_expansion: seed,
            text_input_bytes: seed,
            text_scalars: seed,
            normalized_scalars: seed,
            unit_edges: seed,
            value_occurrences: seed,
            work_units: seed,
            result_units: seed,
            projection_bytes: seed,
        }
    }

    fn stage_limits(seed: u64) -> BTreeMap<String, u64> {
        BTreeMap::from([
            ("s1.tokens".to_owned(), seed),
            ("s3.nodes".to_owned(), seed),
        ])
    }

    fn source_bytes(fill: u8, len: usize) -> Vec<u8> {
        vec![fill; len]
    }

    #[trace("NFR-141-AC-5")]
    #[test]
    fn package_documents_share_byte_provision_storage() {
        let provision = ByteProvision::admit(
            Vec::new(),
            vec![b"{}".to_vec()],
            std::iter::empty::<(String, &DefinitionSourceRef)>(),
        )
        .expect("a provision with no required source entries admits");

        let package = provision
            .package_documents()
            .next()
            .expect("a non-state document is a package document");
        assert!(Arc::ptr_eq(&package, &provision.documents[0]));
    }

    fn wire(stage_seed: u64) -> ReplayRequestWire {
        let source_bytes = source_bytes(0xAB, 64);
        let invocation = crate::test_invocation_ref();
        let observation = ObservationIdentity {
            authority: "test".to_owned(),
            identity: "request-test-observation".to_owned(),
        };
        let documents = crate::test_support::function_source_documents(&invocation, &observation);
        ReplayRequestWire {
            certificate: None,
            package: raw_package_descriptor(
                "fixture",
                &[("registry".to_owned(), "pkg-a".to_owned())],
            ),
            profile_selections: vec![ProfileSelection::new(
                "filament.profile.v1".to_owned(),
                "finite-state".to_owned(),
            )],
            dependencies: Vec::new(),
            replay_target: RequestTargetWire::function(
                QualifiedName::new(vec![
                    Identifier::new("module").unwrap(),
                    Identifier::new("f").unwrap(),
                ])
                .unwrap(),
                crate::target::test_key(),
            ),
            source: ReplaySource::Input(vec![crate::witness::CanonicalAssignment {
                parameter: filament_exact::NodeKey::new(
                    "fixture",
                    vec![filament_exact::PathSegment::Text("node".into())],
                    9,
                )
                .expect("a fixture key"),
                value: crate::witness::WitnessValue::Integer(42),
            }]),
            invocation: Some(invocation.clone()),
            observation: Some(observation),
            source_invocation: Some(invocation),
            obligation_identity: crate::ObligationIdentity::new(crate::fixture_node(1), None, 0),
            backend: "kani-backend-1".to_owned(),
            state_environment: StateEnvironment::new(vec![("x".to_owned(), "1".to_owned())]),
            accounting_limits: scalar_limits(128),
            stage_limits: stage_limits(stage_seed),
            supplied_limits: None,
            object_environment: None,
            declared_domains: Vec::new(),
            byte_provision: vec![("registry".to_owned(), "pkg-a".to_owned(), source_bytes)],
            documents,
        }
    }

    #[trace("FR-071-AC-7")]
    #[test]
    fn measured_request_size_counts_both_observation_labels() {
        let mut without_observation = wire(1);
        without_observation.observation = None;
        let base = measured_encoded_bytes(&without_observation);

        let authority = "observation-authority".to_owned();
        let identity = "observation-identity".to_owned();
        let mut with_observation = without_observation;
        with_observation.observation = Some(ObservationIdentity {
            authority: authority.clone(),
            identity: identity.clone(),
        });

        let measured = measured_encoded_bytes(&with_observation);
        assert_eq!(
            measured,
            base.saturating_add(authority.len())
                .saturating_add(identity.len())
        );

        let bound = u64::try_from(measured - 1).expect("fixture size fits the configured bound");
        let actual = u128::try_from(measured).expect("fixture size fits the measured count");
        let Err(ReplayRequestRefusal::BoundExceeded(refusal)) = ReplayRequest::decode(
            with_observation,
            ReplayLimits::default().with_input_bytes(bound),
        ) else {
            panic!("both observation labels put the request over its input-byte bound");
        };
        assert_eq!(refusal.bound, bound);
        assert_eq!(refusal.actual, actual);
    }

    #[trace("FR-071-AC-33", "FSpec-FR-323-AC-50")]
    #[test]
    fn function_source_and_request_invocation_references_must_match() {
        let valid = ReplayRequest::decode(wire(1), crate::ReplayLimits::default())
            .expect("a function request with the source-selected invocation identity decodes");
        assert_eq!(valid.invocation(), Some(&crate::test_invocation_ref()));
        assert_eq!(
            valid.source_invocation(),
            Some(&crate::test_invocation_ref())
        );
        let round_trip = valid.to_wire().expect("external request target converts");
        assert_eq!(round_trip.invocation, Some(crate::test_invocation_ref()));
        assert_eq!(
            round_trip.source_invocation,
            Some(crate::test_invocation_ref())
        );

        let mut missing_source = wire(1);
        missing_source.source_invocation = None;
        assert!(matches!(
            ReplayRequest::decode(missing_source, crate::ReplayLimits::default()),
            Err(ReplayRequestRefusal::InvocationIdentity {
                pointer: "/replay/source/invocation",
                cause: InvocationIdentityCause::Missing,
            })
        ));

        let mut missing_request = wire(1);
        missing_request.invocation = None;
        assert!(matches!(
            ReplayRequest::decode(missing_request, crate::ReplayLimits::default()),
            Err(ReplayRequestRefusal::InvocationIdentity {
                pointer: "/replay/invocation",
                cause: InvocationIdentityCause::Missing,
            })
        ));

        let mut malformed = wire(1);
        malformed
            .invocation
            .as_mut()
            .expect("function identity")
            .revision_namespace
            .clear();
        assert!(matches!(
            ReplayRequest::decode(malformed, crate::ReplayLimits::default()),
            Err(ReplayRequestRefusal::InvocationIdentity {
                pointer: "/replay/invocation",
                cause: InvocationIdentityCause::Invalid,
            })
        ));

        let mut malformed_source = wire(1);
        malformed_source
            .source_invocation
            .as_mut()
            .expect("source identity")
            .revision_namespace
            .clear();
        assert!(matches!(
            ReplayRequest::decode(malformed_source, crate::ReplayLimits::default()),
            Err(ReplayRequestRefusal::InvocationIdentity {
                pointer: "/replay/source/invocation",
                cause: InvocationIdentityCause::Invalid,
            })
        ));

        let mut substituted = wire(1);
        substituted.invocation.as_mut().unwrap().revision = "other".to_owned();
        assert!(matches!(
            ReplayRequest::decode(substituted, crate::ReplayLimits::default()),
            Err(ReplayRequestRefusal::InvocationIdentity {
                pointer: "/replay/invocation",
                cause: InvocationIdentityCause::Invalid,
            })
        ));

        let mut non_function = wire(1);
        non_function.replay_target = RequestTargetWire::frame_operation(frame_target());
        non_function.invocation = None;
        non_function.source_invocation = None;
        non_function.observation = None;
        assert!(
            ReplayRequest::decode(non_function.clone(), crate::ReplayLimits::default()).is_ok()
        );

        let mut non_function_product_invocation = wire(1);
        non_function_product_invocation.replay_target =
            RequestTargetWire::frame_operation(frame_target());
        non_function_product_invocation.source_invocation = None;
        non_function_product_invocation.invocation = Some(crate::test_invocation_ref());
        non_function_product_invocation.observation = None;
        assert!(matches!(
            ReplayRequest::decode(
                non_function_product_invocation,
                crate::ReplayLimits::default()
            ),
            Err(ReplayRequestRefusal::InvocationIdentity {
                pointer: "/replay/invocation",
                cause: InvocationIdentityCause::Unknown,
            })
        ));

        non_function.invocation = Some(crate::test_invocation_ref());
        non_function.source_invocation = Some(crate::test_invocation_ref());
        assert!(matches!(
            ReplayRequest::decode(non_function, crate::ReplayLimits::default()),
            Err(ReplayRequestRefusal::InvocationIdentity {
                pointer: "/replay/source/invocation",
                cause: InvocationIdentityCause::Unknown,
            })
        ));
    }

    /// FR-071-AC-1 (TC-185): the request round trip preserves the semantic
    /// profile selections B1 restored -- `to_wire` used to emit an empty
    /// `Vec` regardless of what `decode` read, silently discarding the
    /// validated selections -- and the S1-to-S4 stage limits from the
    /// proving run (never FSL's own defaults).
    #[trace("TC-185", "FR-071-AC-1")]
    #[test]
    fn tc_185_carries_exactly_o26_members_and_round_trips() {
        let request = ReplayRequest::decode(wire(999), crate::ReplayLimits::default()).unwrap();
        assert_eq!(request.stage_limits().bound(Setting::S1Tokens), Some(999));
        assert_eq!(
            request.profile_selections(),
            &[ProfileSelection::new(
                "filament.profile.v1".to_owned(),
                "finite-state".to_owned(),
            )]
        );

        let round_tripped = ReplayRequest::decode(
            request.to_wire().expect("external request target converts"),
            crate::ReplayLimits::default(),
        )
        .unwrap();
        assert!(request.package() == round_tripped.package());
        assert!(request.package_name() == round_tripped.package_name());
        assert!(request.sources() == round_tripped.sources());
        assert!(request.refinement_internals() == round_tripped.refinement_internals());
        assert!(request.dependencies() == round_tripped.dependencies());
        assert!(request.replay_target() == round_tripped.replay_target());
        assert!(request.over() == round_tripped.over());
        assert!(request.source_invocation() == round_tripped.source_invocation());
        assert!(request.invocation() == round_tripped.invocation());
        assert!(request.hybrid_certificate() == round_tripped.hybrid_certificate());
        assert_eq!(
            round_tripped.profile_selections(),
            request.profile_selections()
        );
        assert!(request.obligation_identity() == round_tripped.obligation_identity());
        assert!(request.backend() == round_tripped.backend());
        assert!(request.state_environment() == round_tripped.state_environment());
        assert!(request.accounting_limits() == round_tripped.accounting_limits());
        assert!(request.stage_limits() == round_tripped.stage_limits());
        assert!(request.supplied_limits() == round_tripped.supplied_limits());
        assert!(request.object_environment() == round_tripped.object_environment());
        assert!(request.declared_domains() == round_tripped.declared_domains());
        assert!(request.byte_provision == round_tripped.byte_provision);
        assert!(request.limits() == round_tripped.limits());
        match (request.source(), round_tripped.source()) {
            (ReplaySource::Input(left), ReplaySource::Input(right)) => {
                assert_eq!(left.len(), right.len());
                assert!(left[0].parameter == right[0].parameter);
                match (&left[0].value, &right[0].value) {
                    (
                        crate::witness::WitnessValue::Integer(left),
                        crate::witness::WitnessValue::Integer(right),
                    ) => {
                        assert_eq!(left, right);
                    }
                    _ => panic!("the round trip preserves the input witness value variant"),
                }
            }
            _ => panic!("the round trip preserves the input source variant"),
        }

        let other = ReplayRequest::decode(wire(1000), crate::ReplayLimits::default()).unwrap();
        assert_ne!(
            request.stage_limits().bound(Setting::S1Tokens),
            other.stage_limits().bound(Setting::S1Tokens)
        );
    }

    /// Trace: TC-721, FR-255-AC-4
    #[trace("TC-721", "FR-255-AC-4", "FR-255-AC-24", "FR-255-AC-60")]
    #[test]
    fn replay_wire_refuses_every_setting_for_an_operation_it_does_not_run() {
        for name in REPLAY_WIRE_OMITTED_STAGE_LIMIT_NAMES {
            let mut request = wire(999);
            request.stage_limits.insert((*name).to_owned(), 7);
            let refusal = ReplayRequest::decode(request, ReplayLimits::default())
                .expect_err("a replay request cannot carry a setting for another operation");
            assert_eq!(
                refusal,
                ReplayRequestRefusal::StageLimitEntry {
                    name: (*name).to_owned()
                },
                "{name}"
            );
        }
    }

    #[trace("TC-1250", "FR-255-AC-14")]
    #[test]
    fn a_replay_request_smt_encoding_entry_refuses_at_decode() {
        ReplayRequest::decode(wire(999), ReplayLimits::default())
            .expect("the request decodes without the entry");
        let mut request = wire(999);
        request
            .stage_limits
            .insert("smt_encoding.max_constants".to_owned(), 8);
        let refusal = ReplayRequest::decode(request, ReplayLimits::default())
            .expect_err("a replay encodes no SMT query");
        assert_eq!(
            refusal,
            ReplayRequestRefusal::StageLimitEntry {
                name: "smt_encoding.max_constants".to_owned()
            }
        );
    }

    #[trace("TC-721", "FR-255-AC-4", "FR-255-AC-24")]
    #[test]
    fn stage_limits_admit_only_settings_the_replay_wire_carries() {
        for setting in Setting::ALL {
            let expected = !REPLAY_WIRE_OMITTED_STAGE_LIMIT_NAMES.contains(&setting.name());
            assert_eq!(
                StageLimits::default().with_named(setting.name(), 1).is_ok(),
                expected,
                "{}",
                setting.name()
            );
            assert_eq!(
                is_replay_wire_stage_setting(*setting),
                expected,
                "{}",
                setting.name()
            );
        }
    }

    /// A `dependencies` entry over one `fill`-byte source under `identity`.
    fn dependency(identity: &str, fill: u8) -> (DependencyEntryWire, Vec<u8>) {
        let bytes = source_bytes(fill, 32);
        (
            DependencyEntryWire {
                identity: identity.to_owned(),
                sources: vec![("registry".to_owned(), format!("lib-{fill}"))],
                refinement_internals: None,
            },
            bytes,
        )
    }

    /// `wire(1)` with `entries` as its `dependencies`, each entry's source
    /// in the byte provision.
    fn with_dependencies(entries: Vec<(DependencyEntryWire, Vec<u8>)>) -> ReplayRequestWire {
        let mut wire = wire(1);
        for (entry, bytes) in entries {
            let (authority, identity) = (entry.sources[0].0.clone(), entry.sources[0].1.clone());
            wire.byte_provision.push((authority, identity, bytes));
            wire.dependencies.push(entry);
        }
        wire
    }

    /// FR-071-AC-9 (TC-186): two `dependencies` entries round-trip exactly,
    /// in order. An entry's source with no byte-provision entry refuses at
    /// construction, and an empty identity refuses at decode.
    #[trace("TC-186", "FR-071-AC-9")]
    #[test]
    fn tc_186_dependencies_round_trip_and_refuse_at_decode() {
        let entries = vec![dependency("test/b", 0x0B), dependency("test/a", 0x0A)];
        let request = ReplayRequest::decode(
            with_dependencies(entries.clone()),
            crate::ReplayLimits::default(),
        )
        .unwrap();
        let identities: Vec<&str> = request
            .dependencies()
            .iter()
            .map(|entry| entry.identity().as_str())
            .collect();
        assert_eq!(identities, ["test/b", "test/a"]);
        let wire = request.to_wire().expect("external request target converts");
        assert_eq!(
            wire.dependencies,
            entries
                .iter()
                .map(|(entry, _)| entry.clone())
                .collect::<Vec<_>>()
        );
        let round_tripped = ReplayRequest::decode(wire, crate::ReplayLimits::default()).unwrap();
        assert!(round_tripped.dependencies() == request.dependencies());

        // An entry's source absent from the byte provision.
        let mut incomplete = with_dependencies(vec![dependency("test/a", 0x0A)]);
        incomplete.byte_provision.pop();
        let refused =
            ReplayRequest::decode(incomplete, crate::ReplayLimits::default()).unwrap_err();
        assert_eq!(refused.code(), Code::MissingImport);
        assert_eq!(
            refused,
            ReplayRequestRefusal::IncompleteByteProvision {
                requested: "registry lib-10".to_owned(),
                named_by: "dependencies[0] (test/a)".to_owned(),
            }
        );
        assert!(refused
            .to_string()
            .starts_with("missing_import/missing-selection:"));

        // An empty identity.
        let refused = ReplayRequest::decode(
            with_dependencies(vec![dependency("", 0x0A)]),
            crate::ReplayLimits::default(),
        )
        .unwrap_err();
        assert_eq!(
            refused,
            ReplayRequestRefusal::EmptyDependencySelection { index: 0 }
        );
        assert_eq!(refused.code(), Code::InvalidIdentifier);
    }

    /// FR-865-AC-21, FR-286-AC-40: the refusal of a package reference with no
    /// byte-provision entry is `missing_import`/`missing-selection` and its
    /// diagnostic carries the `byte-provision` kind and that row's hint.
    #[trace("TC-3199", "FR-865-AC-21", "FR-865-AC-24", "FR-286-AC-40")]
    #[test]
    fn incomplete_byte_provision_diagnostic_carries_its_selection() {
        let mut incomplete = wire(1);
        incomplete.byte_provision.clear();
        let refused =
            ReplayRequest::decode(incomplete, crate::ReplayLimits::default()).unwrap_err();
        let document =
            crate::OutcomeDocument::from_replay_refusal(&crate::ReplayRefusal::Request(refused));
        let diagnostic = document.diagnostics().first().expect("one diagnostic");
        let wire = crate::outcome::assert_diagnostic_valid(diagnostic);
        let diagnostic = &wire;
        assert_eq!(diagnostic["code"], "missing_import", "{wire}");
        assert_eq!(diagnostic["cause"], "missing-selection", "{wire}");
        assert_eq!(diagnostic["selection"], "byte-provision", "{wire}");
        assert_eq!(
            diagnostic["hint"],
            "Add a byte_provision entry for the named source to the replay request.",
            "{wire}"
        );
    }

    /// FR-071-AC-2, FR-071-AC-5, FR-071-AC-7 (TC-186): no path-typed member
    /// exists (structural: `ReplayRequest`'s only byte accessor is the
    /// source-keyed `ByteProvision::get`); an incomplete byte provision
    /// refuses; an oversized encoding refuses.
    #[trace("TC-186", "FR-071-AC-2", "FR-071-AC-5", "FR-071-AC-7")]
    #[test]
    fn tc_186_byte_provision_is_source_keyed_complete_and_bounded() {
        // Well-formed request: lookup succeeds by the source alone.
        let request = ReplayRequest::decode(wire(1), crate::ReplayLimits::default()).unwrap();
        assert!(request
            .byte_provision()
            .get(&request.sources()[0])
            .is_some());

        // QC-1: a domain package document enters by what it declares.
        let mut domain_package = wire(1);
        domain_package
            .documents
            .push(br#"{"b": 1, "a": [true]}"#.to_vec());
        let admitted =
            ReplayRequest::decode(domain_package, crate::ReplayLimits::default()).unwrap();
        assert_eq!(admitted.byte_provision().package_documents().count(), 1);

        // Incomplete byte provision: omit the one entry.
        let mut incomplete = wire(1);
        incomplete.byte_provision.clear();
        let refused =
            ReplayRequest::decode(incomplete, crate::ReplayLimits::default()).unwrap_err();
        assert_eq!(refused.code(), Code::MissingImport);
        assert_eq!(
            refused,
            ReplayRequestRefusal::IncompleteByteProvision {
                requested: "registry pkg-a".to_owned(),
                named_by: "sources[0]".to_owned(),
            }
        );
        assert!(refused
            .to_string()
            .starts_with("missing_import/missing-selection:"));

        // Oversized encoding. B3: the bound check measures the wire value's
        // own content -- there is no `encoded_bytes` field a caller could
        // understate -- so an oversized request has to actually carry
        // oversized content.
        let mut oversized = wire(1);
        oversized.state_environment =
            StateEnvironment::new(vec![("x".repeat(DEFAULT_INPUT_BYTES + 1), String::new())]);
        assert!(matches!(
            ReplayRequest::decode(oversized, crate::ReplayLimits::default()),
            Err(ReplayRequestRefusal::BoundExceeded(_))
        ));
        // The bound measures the `dependencies` entries too.
        let (mut entry, bytes) = dependency("test/a", 0x0A);
        entry.identity = "x".repeat(DEFAULT_INPUT_BYTES + 1);
        assert!(matches!(
            ReplayRequest::decode(
                with_dependencies(vec![(entry, bytes)]),
                crate::ReplayLimits::default()
            ),
            Err(ReplayRequestRefusal::BoundExceeded(_))
        ));
    }

    #[trace("TC-186", "FR-071-AC-7")]
    #[test]
    fn dependency_internal_strings_are_bounded_before_request_retention() {
        let source = b"language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction f using v(): Boolean pure { true }\n";
        let located = crate::call_site(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("registry", "pkg-a"),
            crate::CallSiteUnit::new("fixture", "unit.native", source),
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &crate::DependencyInput::default(),
            &crate::RequestClocks::default(),
            &QualifiedName::new(vec![Identifier::new("f").unwrap()]).unwrap(),
        )
        .expect("the complete package comes from genuine source compilation");
        let mut absent = wire(1);
        absent.package = ReplayPackage::read(&located.package, u64::MAX).unwrap();
        absent.profile_selections.clear();
        absent.stage_limits.clear();
        absent.state_environment = StateEnvironment::default();
        absent.backend = "bound-test".to_owned();
        absent.source = ReplaySource::Input(Vec::new());
        absent.replay_target = RequestTargetWire::function(
            QualifiedName::new(vec![Identifier::new("f").unwrap()]).unwrap(),
            located.site.declaration.clone(),
        );
        absent.obligation_identity = located.site.obligation_identity().clone();
        absent.byte_provision[0].2 = source.to_vec();
        let (entry, _) = dependency("test/a", 1);
        let dependency_bytes = source.to_vec();
        absent.byte_provision.push((
            entry.sources[0].0.clone(),
            entry.sources[0].1.clone(),
            dependency_bytes,
        ));
        absent.dependencies.push(entry);
        let baseline = measured_encoded_bytes(&absent);
        let rows = vec![
            CheckedRefinementInternal {
                refinement: "r".repeat(DEFAULT_INPUT_BYTES + 1).into_boxed_str(),
                internal: vec!["first-step".into(), "second-step".into()],
            },
            CheckedRefinementInternal {
                refinement: "another-refinement".into(),
                internal: vec!["last-step".into()],
            },
        ];
        // This delta comes from the authored typed strings, independently of
        // the size probe under test. The absent-list control fixes the rest.
        let added = DEFAULT_INPUT_BYTES
            + 1
            + "first-step".len()
            + "second-step".len()
            + "another-refinement".len()
            + "last-step".len()
            + 2 * std::mem::size_of::<CheckedRefinementInternal>()
            + 3 * std::mem::size_of::<Box<str>>();
        let exact = u64::try_from(baseline + added).unwrap();
        let mut oversized = absent.clone();
        oversized.dependencies[0].refinement_internals = Some(rows.clone());
        let expected = |bound| {
            ReplayRequestRefusal::BoundExceeded(BoundExceeded {
                bound,
                actual: u128::from(exact),
            })
        };
        assert_eq!(
            match ReplayRequest::decode(oversized.clone(), ReplayLimits::default()) {
                Err(refusal) => refusal,
                Ok(_) => panic!("oversized dependency internals bypassed the reader bound"),
            },
            expected(ReplayLimits::default().input_bytes)
        );
        assert_eq!(
            match ReplayRequest::decode(
                oversized.clone(),
                ReplayLimits::default().with_input_bytes(exact - 1)
            ) {
                Err(refusal) => refusal,
                Ok(_) => panic!("one below the complete size must refuse"),
            },
            expected(exact - 1)
        );
        let admitted =
            ReplayRequest::decode(oversized, ReplayLimits::default().with_input_bytes(exact))
                .expect("the exact complete size fits");
        assert_eq!(
            admitted.dependencies()[0].refinement_internals(),
            Some(rows.as_slice())
        );
        let absent = ReplayRequest::decode(
            absent,
            ReplayLimits::default().with_input_bytes(u64::try_from(baseline).unwrap()),
        )
        .expect("an absent list uses only the original members");
        assert_eq!(absent.dependencies()[0].refinement_internals(), None);
    }

    /// ADR-013 O-19: an empty `backend` member refuses, and a non-empty one
    /// is kept verbatim.
    #[test]
    fn an_empty_backend_member_refuses_and_any_other_is_kept_verbatim() {
        let mut empty = wire(1);
        empty.backend = String::new();
        assert!(matches!(
            ReplayRequest::decode(empty, crate::ReplayLimits::default()),
            Err(ReplayRequestRefusal::EmptyBackendIdentity)
        ));
        assert_eq!(
            ReplayRequestRefusal::EmptyBackendIdentity.code(),
            Code::InvalidIdentifier
        );

        let mut spaced = wire(1);
        spaced.backend = " kani ".to_owned();
        let request = ReplayRequest::decode(spaced, crate::ReplayLimits::default()).unwrap();
        assert_eq!(request.backend().as_str(), " kani ");
    }

    /// FR-071-AC-3 (TC-187): the replay target holds typed names only; a
    /// multi-segment function name round-trips its full segment sequence.
    /// (The "fails to compile" half of TC-187 -- no `&str`/`String` entry
    /// point exists at all -- is a structural fact about this module's
    /// public API, checked by inspection: `decode` and
    /// `ReplayRequestWire::replay_target` are the only two entry points that
    /// set this member, and both are typed.)
    ///
    /// N1: no `#[trace]` tag -- this test cannot fail on TC-187/FR-071-AC-3's
    /// full claim (that no bare-string entry point exists at all), only on
    /// the positive round-trip half.
    #[test]
    fn tc_187_selection_is_always_a_typed_qualified_name() {
        let request = ReplayRequest::decode(wire(1), crate::ReplayLimits::default()).unwrap();
        let Some(function) = request.replay_target().and_then(ReplayTarget::as_function) else {
            panic!("the wire's target is a function");
        };
        assert_eq!(function.segments().len(), 2);
        let round_tripped = ReplayRequest::decode(
            request.to_wire().expect("external request target converts"),
            crate::ReplayLimits::default(),
        )
        .unwrap();
        assert_eq!(round_tripped.replay_target(), request.replay_target());
    }

    /// FR-071, FR-098-AC-32: a `function` target round-trips its
    /// `function_owner`, an owner-less one decodes owner-less, and an owner
    /// without a `function` refuses at `/replay/function_owner`.
    #[trace("FR-098-AC-32", "TC-444")]
    #[trace("FSpec-TC-1484", "FSpec-FR-323-AC-36", "FSpec-FR-323-AC-37")]
    #[test]
    fn a_function_target_round_trips_its_owner() {
        let function = QualifiedName::new(vec![Identifier::new("f").unwrap()]).unwrap();
        let owner = LibraryName::new("test/units".to_owned()).unwrap();
        let key = crate::target::test_key();
        let mut owned = wire(1);
        owned.replay_target =
            RequestTargetWire::imported_function(owner.clone(), function.clone(), key.clone());
        let request = ReplayRequest::decode(owned, crate::ReplayLimits::default()).unwrap();
        let target = request.replay_target().unwrap();
        assert_eq!(target.function_owner(), Some(&owner));
        assert_eq!(target.as_function(), Some(&function));
        let again = ReplayRequest::decode(
            request.to_wire().expect("external request target converts"),
            crate::ReplayLimits::default(),
        )
        .unwrap();
        assert_eq!(again.replay_target(), request.replay_target());
        assert_eq!(
            again.replay_target().and_then(ReplayTarget::function_owner),
            Some(&owner)
        );

        let mut plain = wire(1);
        plain.replay_target = RequestTargetWire::function(function.clone(), key.clone());
        let plain = ReplayRequest::decode(plain, crate::ReplayLimits::default()).unwrap();
        assert_eq!(
            plain.replay_target().and_then(ReplayTarget::function_owner),
            None
        );
        assert_ne!(plain.replay_target(), request.replay_target());
        // The unit-only entries refuse an owner-carrying target, and accept
        // the owner-less one.
        for entry in [
            crate::ReplayEntry::ReplayValueParity,
            crate::ReplayEntry::ReplayOperatorParity,
            crate::ReplayEntry::ReplayCompositeParity,
        ] {
            assert!(matches!(
                crate::execute::function_target(&request, entry),
                Err(crate::ReplayRefusal::ImportedFunctionTarget { .. })
            ));
            assert_eq!(
                crate::execute::function_target(&plain, entry).unwrap(),
                &function
            );
        }

        let mut orphan = wire(1);
        orphan.replay_target = RequestTargetWire {
            members: ReplayTargetMembers {
                function_owner: Some(owner),
                ..ReplayTargetMembers::default()
            },
            ..RequestTargetWire::default()
        };
        let refusal = ReplayRequest::decode(orphan, crate::ReplayLimits::default()).unwrap_err();
        assert_eq!(refusal, ReplayRequestRefusal::FunctionOwnerWithoutFunction);
        assert_eq!(refusal.pointer(), Some("/replay/function_owner"));
        assert_eq!(refusal.cause(), Some("unknown-member"));
    }

    /// FR-620-AC-22 refuses observation identities on non-function targets;
    /// FR-331-AC-6 round-trips a temporal clause's `over` binding without one.
    #[trace("TC-841", "FR-331-AC-6", "FR-620-AC-22")]
    #[test]
    fn an_unobserved_temporal_request_round_trips_its_over_binding() {
        let binding = ReplayOverBinding {
            population: fsl_semantics::model::key::PopulationKey::decode("Counters".to_owned()),
            key: "c1".to_owned(),
        };
        assert!(serde_json::to_string(&binding.population)
            .is_ok_and(|serialized| serialized == "\"Counters\""));
        let mut wire = wire(1);
        wire.replay_target = RequestTargetWire::state_clause_over(clause_name(), binding.clone());
        wire.invocation = None;
        wire.source_invocation = None;
        let refusal =
            ReplayRequest::decode(wire.clone(), crate::ReplayLimits::default()).unwrap_err();
        assert_eq!(
            refusal,
            ReplayRequestRefusal::ObservationIdentity {
                pointer: "/replay/observation",
                cause: InvocationIdentityCause::Unknown,
            }
        );

        wire.observation = None;
        let request = ReplayRequest::decode(wire, crate::ReplayLimits::default()).unwrap();
        assert_eq!(request.over(), Some(&binding));

        let round_tripped = ReplayRequest::decode(
            request.to_wire().expect("external request target converts"),
            crate::ReplayLimits::default(),
        )
        .unwrap();
        assert_eq!(round_tripped.over(), Some(&binding));
    }

    fn frame_target() -> crate::witness::FrameOperation {
        crate::witness::FrameOperation {
            object: QualifiedName::new(vec![
                Identifier::new("Config").unwrap(),
                Identifier::new("ConfigVersion").unwrap(),
            ])
            .unwrap(),
            operation: Identifier::new("attemptUpdate").unwrap(),
        }
    }

    fn clause_name() -> QualifiedName {
        QualifiedName::new(vec![Identifier::new("VersionUnchanged").unwrap()]).unwrap()
    }

    fn model_graph_source() -> ReplaySource {
        ReplaySource::ModelGraph(Box::new(crate::GraphEvidenceEnvelope::new(
            ObligationIdentity::new(crate::fixture_node(2), None, 0),
            fsl_route::deadlock::ItemObligation {
                subject: crate::SubjectIdentity::default(),
                kind: fsl_route::deadlock::ObligationKind::StateGraphAuthored(
                    crate::target::test_key(),
                ),
                reductions: Default::default(),
            },
            crate::target::test_key(),
            filament_exact::NodeKey::new(
                "fixture",
                vec![filament_exact::PathSegment::Text("node".into())],
                3,
            )
            .expect("a fixture key"),
            Vec::new(),
            wire(1).accounting_limits,
            Vec::new(),
            fsl_foundation::BackendId::new("test-backend".to_owned()),
            Vec::new(),
        )))
    }

    fn refusal_of(wire: ReplayRequestWire) -> ReplayRequestRefusal {
        ReplayRequest::decode(wire, crate::ReplayLimits::default()).unwrap_err()
    }

    /// FR-071-AC-14 (TC-185 step 6): a function, a frame-operation and a
    /// state-clause request each round-trip with that one target.
    #[trace("TC-185", "FR-071-AC-14")]
    #[test]
    fn tc_185_each_replay_target_round_trips() {
        let targets = [
            ReplayTarget::function(
                QualifiedName::new(vec![Identifier::new("f").unwrap()]).unwrap(),
                Some(crate::target::test_key()),
            ),
            ReplayTarget::FrameOperation(frame_target()),
            ReplayTarget::state_clause(clause_name()),
        ];
        for target in targets {
            let mut wire = wire(1);
            if target.member() != Ok(TargetMember::Function) {
                wire.invocation = None;
                wire.source_invocation = None;
                wire.observation = None;
            }
            wire.replay_target = target
                .clone()
                .try_into()
                .expect("the fixture replay target is external");
            let request = ReplayRequest::decode(wire, crate::ReplayLimits::default()).unwrap();
            assert_eq!(request.replay_target(), Some(&target));
            let again = ReplayRequest::decode(
                request.to_wire().expect("external request target converts"),
                crate::ReplayLimits::default(),
            )
            .unwrap();
            assert_eq!(again.replay_target(), Some(&target));
        }
    }

    /// FR-071-AC-15 (TC-185 step 7): a `function` request round-trips its
    /// `declaration` occurrence key and an `expression` key at ordinal 1.
    #[trace("TC-185", "FR-071-AC-15")]
    #[test]
    fn tc_185_a_function_request_round_trips_its_occurrence_key() {
        let function = QualifiedName::new(vec![Identifier::new("f").unwrap()]).unwrap();
        let node = filament_exact::NodeKey::new(
            "fixture",
            vec![filament_exact::PathSegment::Text("node".into())],
            5,
        )
        .expect("a fixture key");
        for key in [
            OccurrenceKeyForTest::new(
                node.clone(),
                filament_exact::Origin::new("declaration".into(), 0),
            ),
            OccurrenceKeyForTest::new(node, filament_exact::Origin::new("expression".into(), 1)),
        ] {
            let mut wire = wire(1);
            wire.replay_target = RequestTargetWire::function(function.clone(), key.clone());
            let request = ReplayRequest::decode(wire, crate::ReplayLimits::default()).unwrap();
            assert_eq!(
                request
                    .replay_target()
                    .and_then(ReplayTarget::occurrence_key),
                Some(&key)
            );
            let again = ReplayRequest::decode(
                request.to_wire().expect("external request target converts"),
                crate::ReplayLimits::default(),
            )
            .unwrap();
            assert_eq!(
                again.replay_target().and_then(ReplayTarget::occurrence_key),
                Some(&key)
            );
        }
    }

    /// FR-071-AC-16 (TC-595): only ModelGraph requests omit a generic target.
    #[trace("TC-595", "FR-071-AC-16")]
    #[test]
    fn model_graph_request_uses_envelope_identity_without_a_target() {
        let mut request_wire = wire(1);
        request_wire.replay_target = RequestTargetWire::default();
        request_wire.source = model_graph_source();
        request_wire.invocation = None;
        request_wire.source_invocation = None;
        request_wire.observation = None;
        let request = ReplayRequest::decode(request_wire, crate::ReplayLimits::default()).unwrap();
        assert_eq!(request.replay_target(), None);
        assert!(matches!(request.source(), ReplaySource::ModelGraph(_)));

        let mut with_target = wire(1);
        with_target.source = model_graph_source();
        with_target.observation = None;
        assert!(matches!(
            ReplayRequest::decode(with_target, crate::ReplayLimits::default()),
            Err(ReplayRequestRefusal::UnexpectedModelGraphTarget {
                member: Some(TargetMember::Function)
            })
        ));

        let mut ordinary_without_target = wire(1);
        ordinary_without_target.replay_target = RequestTargetWire::default();
        ordinary_without_target.invocation = None;
        ordinary_without_target.source_invocation = None;
        ordinary_without_target.observation = None;
        assert_eq!(
            ReplayRequest::decode(ordinary_without_target, crate::ReplayLimits::default())
                .unwrap_err(),
            ReplayRequestRefusal::MissingReplayTarget
        );
    }

    /// FR-071-AC-14 (TC-185 step 6): the reader refuses none, two and a
    /// frame or state-clause request carrying `arguments` or an occurrence
    /// key, with FR-323's codes and pointers, and a removed byte-provision
    /// entry changes none of them.
    #[trace("TC-185", "FR-071-AC-14")]
    #[test]
    fn tc_185_replay_target_refusals_precede_the_byte_provision_rule() {
        let function = QualifiedName::new(vec![Identifier::new("f").unwrap()]).unwrap();
        let cases: [(RequestTargetWire, ReplayRequestRefusal, &str, &str); 9] = [
            (
                RequestTargetWire {
                    occurrence_key: None,
                    ..RequestTargetWire::function(function.clone(), crate::target::test_key())
                },
                ReplayRequestRefusal::MissingOccurrenceKey,
                "missing-member",
                "/replay/occurrence_key",
            ),
            (
                RequestTargetWire::default(),
                ReplayRequestRefusal::MissingReplayTarget,
                "missing-member",
                "/replay",
            ),
            (
                ReplayTargetMembers {
                    function: Some(function.clone()),
                    function_owner: None,
                    frame_operation: Some(frame_target()),
                    state_clause: None,
                }
                .into(),
                ReplayRequestRefusal::ConflictingReplayTarget {
                    members: vec![TargetMember::Function, TargetMember::FrameOperation],
                },
                "invalid-value",
                "/replay/frame_operation",
            ),
            (
                ReplayTargetMembers {
                    function: Some(function.clone()),
                    function_owner: None,
                    frame_operation: None,
                    state_clause: Some(clause_name()),
                }
                .into(),
                ReplayRequestRefusal::ConflictingReplayTarget {
                    members: vec![TargetMember::Function, TargetMember::StateClause],
                },
                "invalid-value",
                "/replay/state_clause",
            ),
            (
                RequestTargetWire {
                    arguments: true,
                    ..RequestTargetWire::frame_operation(frame_target())
                },
                ReplayRequestRefusal::UnexpectedArguments {
                    target: TargetMember::FrameOperation,
                },
                "unknown-member",
                "/replay/arguments",
            ),
            (
                RequestTargetWire {
                    occurrence_key: Some(crate::target::test_key()),
                    ..RequestTargetWire::state_clause(clause_name())
                },
                ReplayRequestRefusal::UnexpectedOccurrenceKey {
                    target: TargetMember::StateClause,
                },
                "unknown-member",
                "/replay/occurrence_key",
            ),
            (
                ReplayTargetMembers {
                    function: None,
                    function_owner: None,
                    frame_operation: Some(frame_target()),
                    state_clause: Some(clause_name()),
                }
                .into(),
                ReplayRequestRefusal::ConflictingReplayTarget {
                    members: vec![TargetMember::FrameOperation, TargetMember::StateClause],
                },
                "invalid-value",
                "/replay/state_clause",
            ),
            (
                ReplayTargetMembers {
                    function: Some(function.clone()),
                    function_owner: None,
                    frame_operation: Some(frame_target()),
                    state_clause: Some(clause_name()),
                }
                .into(),
                ReplayRequestRefusal::ConflictingReplayTarget {
                    members: vec![
                        TargetMember::Function,
                        TargetMember::FrameOperation,
                        TargetMember::StateClause,
                    ],
                },
                "invalid-value",
                "/replay/state_clause",
            ),
            (
                RequestTargetWire {
                    arguments: true,
                    occurrence_key: Some(crate::target::test_key()),
                    ..RequestTargetWire::frame_operation(frame_target())
                },
                ReplayRequestRefusal::UnexpectedArguments {
                    target: TargetMember::FrameOperation,
                },
                "unknown-member",
                "/replay/arguments",
            ),
        ];
        for (target, expected, cause, pointer) in cases {
            for strip_provision in [false, true] {
                let mut wire = wire(1);
                wire.replay_target = target.clone();
                if strip_provision {
                    wire.byte_provision.clear();
                }
                let refusal = refusal_of(wire);
                assert_eq!(refusal, expected);
                assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
                assert_eq!(refusal.cause(), Some(cause));
                assert_eq!(refusal.pointer(), Some(pointer));
            }
        }
    }

    /// A semantic-profile identifier outside the closed set refuses at
    /// decode with the catalog's profile-selection refusal, before the byte
    /// provision is read (FR-071-AC-10, TC-186 step 8).
    #[trace("TC-186", "FR-071-AC-10")]
    #[test]
    fn refuses_an_unknown_semantic_profile_before_the_byte_provision() {
        let mut bad_profile = wire(1);
        bad_profile.profile_selections = vec![ProfileSelection::new(
            "filament.profile.unknown/v1".to_owned(),
            "x".to_owned(),
        )];
        bad_profile.byte_provision[0].2 = source_bytes(0xFF, 4);
        // The refusal reports the catalog's profile-selection code and
        // cause, and retains the supplied selection and its required role.
        let refused = ReplayRequest::decode(bad_profile, crate::ReplayLimits::default())
            .map(|_| ())
            .unwrap_err();
        let ReplayRequestRefusal::UnknownSemanticProfile {
            selection,
            required_role,
        } = &refused
        else {
            panic!("expected UnknownSemanticProfile, got {refused:?}");
        };
        assert_eq!(selection.profile(), "filament.profile.unknown/v1");
        assert_eq!(selection.value(), "x");
        assert_eq!(*required_role, "replay.semantic_profile_selections");
        assert_eq!(refused.code(), Code::UnknownProfile);
        assert_eq!(
            refused.to_string(),
            "unknown_profile/unsupported-selection: semantic profile \"filament.profile.unknown/v1\" (value \"x\") is outside the closed set for role replay.semantic_profile_selections"
        );
    }

    /// FR-073-AC-2 (TC-210): neither `Debug` nor `Display` of a constructed
    /// request reproduces a byte-provision entry's raw bytes, or a
    /// concrete-argument value from an `Input`-arm [`ReplaySource`] (B2: the
    /// leak `derive(Debug)` used to reproduce through
    /// `ReplaySource::Input(Vec<CanonicalAssignment>)`).
    #[trace("TC-210", "FR-073-AC-2")]
    #[test]
    fn tc_210_debug_never_reproduces_byte_provision_raw_bytes() {
        let mut request_wire = wire(1);
        let distinctive: Vec<u8> = (0..4096u32).map(|i| (i % 251) as u8).collect();
        request_wire.byte_provision = vec![(
            "registry".to_owned(),
            "pkg-a".to_owned(),
            distinctive.clone(),
        )];
        // B2's second half: a distinctive concrete-argument value on the
        // `Input` arm.
        let distinctive_value: i128 = 918_273_645;
        request_wire.source = ReplaySource::Input(vec![crate::witness::CanonicalAssignment {
            parameter: filament_exact::NodeKey::new(
                "fixture",
                vec![filament_exact::PathSegment::Text("node".into())],
                42,
            )
            .expect("a fixture key"),
            value: crate::witness::WitnessValue::Integer(distinctive_value),
        }]);
        let request = ReplayRequest::decode(request_wire, crate::ReplayLimits::default()).unwrap();

        let debug = format!("{request:?}");
        // A long contiguous run of the raw bytes, rendered as decimal
        // digits, would be far longer than the whole rest of the debug
        // output; assert no such run appears by checking total length
        // instead of scanning for byte sequences (the raw `Vec<u8>` would
        // never appear as an ASCII substring anyway -- the real risk this
        // guards is a `Debug`/`Display` impl whose length scales with the
        // entry).
        assert!(debug.len() < distinctive.len());
        // The planted concrete argument value does not appear either.
        assert!(!debug.contains(&distinctive_value.to_string()));

        // The typed accessors still return the full content.
        let looked_up = request.byte_provision().get(&request.sources()[0]).unwrap();
        assert_eq!(looked_up, distinctive.as_slice());
        match request.source() {
            ReplaySource::Input(assignments) => {
                assert_eq!(
                    assignments[0].value,
                    crate::witness::WitnessValue::Integer(distinctive_value)
                );
            }
            ReplaySource::ClaimFree => panic!("expected the Input arm"),
            ReplaySource::Witness(_) => panic!("expected the Input arm"),
            ReplaySource::ObservedTemporal(_) => panic!("expected the Input arm"),
            ReplaySource::ModelGraph(_) => panic!("expected the Input arm"),
            ReplaySource::ProtocolAnalysis(_) => panic!("expected the Input arm"),
            ReplaySource::Hybrid(_) => panic!("expected the Input arm"),
            ReplaySource::ModelTrace => panic!("expected the Input arm"),
        }
    }

    /// FSpec TC-523's direct typed route preserves the actual model-owned
    /// obligation and occurrence; the external decoder still requires FR-323.
    #[trace("FSpec-TC-523", "FR-071-AC-34", "FR-128-AC-19")]
    #[test]
    fn typed_model_subject_preserves_identity_and_rejects_wire_targets() {
        let root = filament_exact::NodeKey::new(
            "test/counter",
            vec![
                filament_exact::PathSegment::Text("model".to_owned()),
                filament_exact::PathSegment::Text("model_root".to_owned()),
            ],
            0,
        )
        .expect("a model root");
        let occurrence = OccurrenceKeyForTest::new(
            root.clone(),
            filament_exact::Origin::new(filament_exact::Role::new("generated"), 0),
        );
        let target = ModelSubjectTarget::from_occurrence(&occurrence)
            .expect("generated model root occurrence selects a model subject");
        let identity = ObligationIdentity::new(
            root.clone(),
            Some(fsl_package::ModelIdentity::new("test/counter")),
            0,
        );
        let mut request_wire = wire(1);
        request_wire.replay_target = RequestTargetWire::default();
        request_wire.source = ReplaySource::ModelTrace;
        request_wire.invocation = None;
        request_wire.source_invocation = None;
        request_wire.observation = None;
        request_wire.obligation_identity = identity.clone();

        assert!(
            matches!(
                ReplayRequest::decode(request_wire.clone(), crate::ReplayLimits::default()),
                Err(ReplayRequestRefusal::MissingReplayTarget)
            ),
            "external FR-323 decoding must not accept the internal source"
        );
        let request = ReplayRequest::decode_model_subject(
            request_wire,
            target.clone(),
            crate::ReplayLimits::default(),
            false,
        )
        .expect("the typed internal request accepts no FR-323 target");
        assert_eq!(request.model_subject_target(), Some(&target));
        assert_eq!(request.obligation_identity(), identity);
        assert!(matches!(
            request.to_wire(),
            Err(ReplayTargetConversionRefusal::ModelSubject)
        ));

        let mut packet = crate::WitnessPacket::<crate::NoPayload>::default();
        packet.obligation_identity = Some(identity.clone());
        packet.occurrence_key = Some(occurrence.clone());
        packet.clause_node = Some(root);
        packet.profile_selections = Some(Vec::new());
        packet.source = Some(crate::EnvelopeSource::ModelTrace);
        packet.trace_position = Some(None);
        packet.backend = Some("en-1".to_owned());
        packet.run_limits = Some(ScalarLimits {
            integer_bits: 0,
            decimal_digits: 0,
            scale_expansion: 0,
            text_input_bytes: 0,
            text_scalars: 0,
            normalized_scalars: 0,
            unit_edges: 0,
            value_occurrences: 0,
            work_units: 0,
            result_units: 0,
            projection_bytes: 0,
        });
        packet.declared_domains = Some(Vec::new());
        packet.family_payload = Some(crate::NoPayload);
        let envelope = crate::WitnessEnvelope::reconstruct_model_subject(
            packet,
            crate::ReplayLimits::default(),
            target.clone(),
        )
        .expect("the typed model envelope has no FR-323 target");
        assert_eq!(envelope.obligation_identity(), identity);
        assert_eq!(envelope.occurrence_key(), &occurrence);
        assert_eq!(envelope.model_subject_target(), Some(&target));
        assert!(matches!(
            envelope.replay_target(),
            ReplayTarget::ModelSubject(actual) if actual == &target
        ));
        let (packet, packet_target) = envelope
            .to_model_subject_packet()
            .expect("typed model packet retains its selector");
        assert_eq!(packet_target, target);
        let round_trip = crate::WitnessEnvelope::reconstruct_model_subject(
            packet,
            crate::ReplayLimits::default(),
            packet_target,
        )
        .expect("the typed packet round-trips with its selector");
        assert_eq!(round_trip.obligation_identity(), identity);
        assert_eq!(round_trip.occurrence_key(), &occurrence);
        assert_eq!(round_trip.model_subject_target(), Some(&target));
    }
}
