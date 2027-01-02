// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-620 and FR-621 (FSpec FR-520): the items of a `native-analyze/1`
//! request document and the `analyze` result document.
//!
//! A document item names its claim by declared name and never carries the
//! members FSL computes (`request_index`, `extent`, `candidates`, the
//! resolved `temporal.fairness`). [`resolve_items`] resolves each item
//! against the checked package into the [`ClaimItem`] `analyze` takes, or
//! settles it on its own (`unknown-claim`, `absent-kind`). The caller
//! negotiates the resolved items ([`Negotiate`]); [`analyze_document`] then
//! runs them and writes the FR-621 document, each item echoing its admitted
//! FR-331 request item ([`ClaimItem::request_item_wire`]) so it can be
//! requested again exactly.

use fsl_semantics::check::{
    capability_applies_to_declaration, capability_from_wire, capability_wire, ALL_CAPABILITIES,
};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::num::{NonZeroU32, NonZeroU64};
use std::ops::{Deref, DerefMut};

use crate::protocol_analysis::recording_workflow_bindings::RecordingWorkflowBindings;
use filament_checked::key::DeclarationKey;
use filament_checked::model::capability::Capability;
use filament_exact::{Cancel, NodeKey, Stop};
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded, Category};
use filament_semantic_value::provenance::OccurrenceKey;
pub use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::CapacityBinding;
use fsl_eval::simulation::protocol::{capacity_value, CapacityRefusal};
use fsl_foundation::ident::PopulationName;
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::{BackendId, RequestIndex, WorkflowInstanceKey};
use fsl_package::CheckedPackage;
use fsl_package_base::wire_id::WireGraph;
use fsl_replay::{
    settle::TerminalRecordCrossCheck, CrossCheckRefusal, CrossCheckRun, InconclusiveCause,
    OutcomeAxes, SmtCrossCheckTool, TerminalRecord, TerminalValue,
};
use fsl_route::request::{ExtentClassification, ItemKind};
use fsl_route::routing::RouteDisposition;
use fsl_route::{CandidateOutcome, EvidenceKind, ItemEvidence, Registry};
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};

pub use crate::protocol_analysis::recording_request::{
    ActivatedRoleMember, ActivatedRolePopulation,
};
pub use fsl_replay_base::document_selection::DocumentSelection;

use super::request::ProtocolAnalysisSelection;
use super::{
    AnalyzeLimits, ClaimItem, DispositionDiagnostic, Engines, ItemForm, ItemOptions,
    NegotiatedItem, Payload, SourceProvision, SubjectBinding, TemporalItem,
};
pub use crate::model_check::smt::{SolverStatus, TemporalSmtOutcomeEvidence};

mod admitted;
mod prove_inventory;
pub use prove_inventory::ProveMember;
pub(crate) mod induction;
#[doc(hidden)]
pub mod prove_recovery;
mod resolve_item;
use self::resolve_item::{
    resolve_one_at_occurrence, resolve_one_at_occurrence_with_protocol_ordinals,
};
pub mod effect_decision;
pub use admitted::{
    AdmittedAnalyze, AnalyzeSelection, CompositionSettlementRefusal, ObserveAnalyze,
};

/// The request document format FR-620 reads.
pub const REQUEST_FORMAT: &str = fsl_foundation::wire_format::WireFormat::AnalyzeRequest.as_str();

/// FSpec FR-520's model subject `{initial_states, universes, proof_bounds}`:
/// the snapshots the subject starts from and the snapshots whose complete
/// populations are its universes.
#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct SubjectSelection {
    /// The initial-state snapshots, in request order.
    #[serde(default)]
    pub initial_states: Vec<DocumentSelection>,
    /// The snapshots whose complete populations are the universes.
    #[serde(default)]
    pub universes: Vec<DocumentSelection>,
    /// The substituted proof bounds; FSL reads none yet from a document.
    #[serde(default)]
    pub proof_bounds: Vec<Value>,
    /// FSL FR-1033: the protocol the subject binds, when the claim is decided
    /// over a protocol subject rather than the model subject.
    #[serde(default)]
    pub protocol: Option<ProtocolSelection>,
    /// The request's `memory` member (FR-1033, FR-219), carried with the
    /// subject because it resolves the memory model of the protocol subject's
    /// outermost `parallel`s; never read from a subject document.
    #[serde(skip)]
    pub memory: Vec<fsl_eval::simulation::protocol::MemorySelection>,
}

#[cfg(test)]
fn unique_source_population(
    population: &str,
    declarations: impl IntoIterator<Item = DeclarationKey>,
) -> Result<Option<DeclarationKey>, AmbiguousSourcePopulation> {
    fsl_replay::unique_source_population(population, declarations).map_err(|refusal| {
        let (population, declarations) =
            fsl_replay::AmbiguousUniversePopulation::into_parts(refusal);
        AmbiguousSourcePopulation {
            population: PopulationName::decode(population),
            declarations,
        }
    })
}

/// FSL FR-1033: an `over` binding, FSpec FR-433's `{reference}` spelling.
#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct OverSelection {
    /// The object reference.
    pub reference: ReferenceSelection,
}

/// The population identity and key an `over` binding names.
#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct ReferenceSelection {
    /// The population identity.
    pub population: PopulationKey,
    /// The object key.
    pub key: String,
}

/// A role's `{type, selection}` binding.
#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct RoleSelection {
    /// The binding's type, `model-binding`.
    #[serde(rename = "type")]
    pub kind: String,
    /// The domain package identity bound to the role.
    pub selection: String,
    /// The caller's expected external RoleSpec, independent of the assignment.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expected_role_spec: Option<QuireIdentity>,
    /// The caller's selected organizational unit/team, independent of the assignment.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub selected_scope: Option<QuireIdentity>,
    /// The optional, already-classified Quire RoleAssignment used as input
    /// provenance for this protocol role. FSL never resolves or classifies it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub quire_assignment: Option<QuireRoleAssignmentSelection>,
}

/// A typed identity reference supplied by a Quire consumer.
#[derive(Clone, Debug, Deserialize, Serialize, Eq, Ord, PartialEq, PartialOrd)]
#[serde(deny_unknown_fields)]
pub struct QuireIdentity {
    /// The reference authority.
    pub authority: String,
    /// The reference identity.
    pub identity: String,
}

/// PLAT-1864's result for an already-resolved RoleAssignment.
#[derive(Clone, Copy, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum AssignmentClassification {
    /// The event time precedes the supplied assignment interval.
    NotYetEffective,
    /// The supplied PLAT-1864 result is effective.
    Effective,
    /// The event time follows the supplied assignment interval.
    Expired,
    /// The event scope is outside the supplied assignment scopes.
    OutOfScope,
}

/// Resolved Quire declarations and PLAT-1864's classification, supplied as
/// typed protocol-binding provenance. FSL does not interpret validity or scope.
#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct QuireRoleAssignmentSelection {
    /// RoleAssignment declaration identity.
    pub declaration: QuireIdentity,
    /// Principal declaration identity resolved by `assigned_principal`.
    pub principal: QuireIdentity,
    /// External RoleSpec identity resolved by `assigned_role`.
    pub role_spec: QuireIdentity,
    /// RoleAssignment's `assigned_principal` reference.
    pub assigned_principal: QuireIdentity,
    /// RoleAssignment's `assigned_role` reference.
    pub assigned_role: QuireIdentity,
    /// RoleAssignment object identity.
    pub assignment: QuireIdentity,
    /// Resolved organizational unit/team references from `applies_to_scope`.
    pub applies_to_scope: Vec<QuireIdentity>,
    /// The classification already returned by PLAT-1864.
    pub classification: AssignmentClassification,
}

/// FSL FR-1033: the `protocol` member of a subject.
#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct ProtocolSelection {
    /// The protocol clause's qualified name.
    pub protocol: String,
    /// The `over` binding; the item settles `declined` when absent.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub over: Option<OverSelection>,
    /// Each static role's binding.
    #[serde(default)]
    pub roles: BTreeMap<String, RoleSelection>,
    /// Each symbolic capacity's decimal value.
    #[serde(default)]
    pub capacities: BTreeMap<String, String>,
}

/// The existing member diagnostic or a typed refusal of a capacity entry.
pub(super) enum ProtocolBindingRefusal {
    /// Preserve an established binding-member diagnostic.
    Member(&'static str),
    /// Preserve the original capacity entry and its typed cause.
    Capacity(CapacityRefusal),
}

impl ProtocolBindingRefusal {
    /// Keep binding admission outside exploration and name its capacity entry.
    #[implements("FR-1048-AC-6", "FSpec-FR-785-AC-3")]
    pub(super) fn settled(self, index: RequestIndex, claim: &str) -> ResolvedItem {
        let refusal = match self {
            Self::Member(member) => return invalid_value(index, claim, member),
            Self::Capacity(refusal) => refusal,
        };
        let mut detail = Map::new();
        detail.insert("member".to_owned(), json!("capacities"));
        let capacity = match &refusal {
            CapacityRefusal::UnknownName { name }
            | CapacityRefusal::InvalidValue { name, .. }
            | CapacityRefusal::Duplicate { name }
            | CapacityRefusal::Missing { name } => name,
        };
        detail.insert("capacity".to_owned(), json!(capacity));
        if let CapacityRefusal::InvalidValue { value, .. } = &refusal {
            detail.insert("value".to_owned(), json!(value));
        }
        ResolvedItem::Settled {
            claim_name: Some(claim.to_owned()),
            scoped: false,
            record: Box::new(
                TerminalRecord::disposition_declined(
                    index,
                    fsl_replay::ProofRefusalCause::InvalidInput,
                    fsl_replay::DeclineCode::Fsl(refusal.code()),
                    CatalogCode::new(refusal.code().as_str(), refusal.cause()),
                )
                .with_diagnostic_detail(detail),
            ),
        }
    }
}

impl ProtocolSelection {
    /// Parse the protocol subject's capacity entries through their shared
    /// canonical decimal validator, retaining the offending name and text.
    #[implements("FR-1048-AC-6", "FSpec-FR-785-AC-3")]
    pub(super) fn capacity_bindings(&self) -> Result<Vec<CapacityBinding>, CapacityRefusal> {
        self.capacities
            .iter()
            .map(|(name, text)| {
                capacity_value(name, text).map(|value| CapacityBinding {
                    name: name.clone(),
                    value,
                })
            })
            .collect()
    }

    /// Checks that every supplied Quire identity is present and unambiguous.
    /// Classification semantics stay with PLAT-1864 and are not recomputed.
    #[implements("FR-1050-AC-9")]
    pub fn validate_quire_assignments(&self) -> Result<(), QuireAssignmentError> {
        let mut declarations = BTreeSet::new();
        let mut assignments = BTreeSet::new();
        for role in self.roles.values() {
            let Some(input) = &role.quire_assignment else {
                if role.expected_role_spec.is_some() || role.selected_scope.is_some() {
                    return Err(QuireAssignmentError::WithoutAssignment);
                }
                continue;
            };
            let (Some(expected_role_spec), Some(selected_scope)) =
                (&role.expected_role_spec, &role.selected_scope)
            else {
                return Err(QuireAssignmentError::WithoutIndependentIdentities);
            };
            let identities = [
                expected_role_spec,
                selected_scope,
                &input.declaration,
                &input.principal,
                &input.role_spec,
                &input.assigned_principal,
                &input.assigned_role,
                &input.assignment,
            ];
            if identities
                .iter()
                .any(|reference| reference.authority.is_empty() || reference.identity.is_empty())
            {
                return Err(QuireAssignmentError::EmptyIdentity);
            }
            if input.assigned_principal != input.principal {
                return Err(QuireAssignmentError::PrincipalUnresolved);
            }
            if input.assigned_role != input.role_spec {
                return Err(QuireAssignmentError::RoleUnresolved);
            }
            if input.role_spec != *expected_role_spec {
                return Err(QuireAssignmentError::RoleSpecMismatch);
            }
            if input.applies_to_scope.is_empty()
                || input.applies_to_scope.iter().any(|reference| {
                    reference.authority.is_empty() || reference.identity.is_empty()
                })
            {
                return Err(QuireAssignmentError::UnresolvedScope);
            }
            let scopes: BTreeSet<_> = input.applies_to_scope.iter().collect();
            if scopes.len() != input.applies_to_scope.len() {
                return Err(QuireAssignmentError::DuplicateScope);
            }
            if !input.applies_to_scope.contains(selected_scope) {
                return Err(QuireAssignmentError::ScopeNotIncluded);
            }
            if !declarations.insert((
                input.declaration.authority.as_str(),
                input.declaration.identity.as_str(),
            )) {
                return Err(QuireAssignmentError::DuplicateDeclaration);
            }
            if !assignments.insert((
                input.assignment.authority.as_str(),
                input.assignment.identity.as_str(),
            )) {
                return Err(QuireAssignmentError::DuplicateReference);
            }
        }
        Ok(())
    }

    /// The binding this selection states, over the request's `memory`.
    ///
    /// # Errors
    /// Retains capacity-entry refusals and established member diagnostics.
    #[implements("FR-1050-AC-8", "FR-1048-AC-6", "FSpec-FR-785-AC-3")]
    pub(super) fn binding(
        &self,
        package: &CheckedPackage,
        memory: &[fsl_eval::simulation::protocol::MemorySelection],
    ) -> Result<super::request::ProtocolBinding, ProtocolBindingRefusal> {
        self.validate_quire_assignments()
            .map_err(|_| ProtocolBindingRefusal::Member("capacities"))?;
        // The selections naming this protocol's `parallel`s; another protocol's
        // change nothing here (FR-1033 "Reading `memory`").
        let memory: Vec<_> = memory
            .iter()
            .filter(|entry| entry.parallel.split("::").next() == Some(self.protocol.as_str()))
            .cloned()
            .collect();
        let memory = memory.as_slice();
        let capacities = self
            .capacity_bindings()
            .map_err(ProtocolBindingRefusal::Capacity)?;
        let effective = package
            .checked()
            .protocol(&self.protocol)
            .and_then(|checked| {
                fsl_eval::simulation::protocol::ResolvedMemory::resolve(checked, memory).ok()
            })
            .map(|resolved| {
                resolved
                    .parallels()
                    .iter()
                    .map(|parallel| (parallel.parallel.clone(), parallel.model))
                    .collect()
            })
            .unwrap_or_default();
        Ok(super::request::ProtocolBinding {
            protocol: self.protocol.clone(),
            over: self.over.as_ref().map(|over| {
                (
                    over.reference.population.to_string(),
                    over.reference.key.clone(),
                )
            }),
            roles: self
                .roles
                .iter()
                .filter(|(_, selection)| {
                    selection
                        .quire_assignment
                        .as_ref()
                        .is_none_or(|assignment| {
                            assignment.classification == AssignmentClassification::Effective
                        })
                })
                .map(|(role, binding)| fsl_eval::model_subject::RoleBinding {
                    role: role.clone(),
                    model: binding.selection.clone(),
                })
                .collect(),
            quire_assignments: self
                .roles
                .iter()
                .filter_map(|(role, selection)| {
                    Some(super::request::QuireRoleAssignmentBinding {
                        role: role.clone(),
                        expected_role_spec: selection.expected_role_spec.clone()?,
                        selected_scope: selection.selected_scope.clone()?,
                        assignment: selection.quire_assignment.clone()?,
                    })
                })
                .collect(),
            capacities,
            memory: memory.to_vec(),
            effective,
        })
    }

    #[implements("FR-1050-AC-7")]
    fn wire(&self) -> Value {
        let mut member = Map::new();
        member.insert("protocol".to_owned(), json!(self.protocol));
        if let Some(over) = &self.over {
            member.insert(
                "over".to_owned(),
                json!({"reference": {"population": over.reference.population,
                    "key": over.reference.key}}),
            );
        }
        member.insert(
            "roles".to_owned(),
            Value::Object(
                self.roles
                    .iter()
                    .map(|(role, binding)| {
                        let mut value =
                            json!({"type": binding.kind, "selection": binding.selection});
                        if let Some(assignment) = &binding.quire_assignment {
                            value["quire_assignment"] = json!(assignment);
                        }
                        if let Some(expected_role_spec) = &binding.expected_role_spec {
                            value["expected_role_spec"] = json!(expected_role_spec);
                        }
                        if let Some(selected_scope) = &binding.selected_scope {
                            value["selected_scope"] = json!(selected_scope);
                        }
                        (role.clone(), value)
                    })
                    .collect(),
            ),
        );
        member.insert("capacities".to_owned(), json!(self.capacities));
        Value::Object(member)
    }
}

impl SubjectSelection {
    /// FR-620's default subject: every provisioned `initialization`
    /// snapshot, in ascending `{authority, identity}` order, as both the
    /// initial states and the universes, with no proof bound.
    pub fn default_over(documents: &DocumentProvision) -> Self {
        let initial: Vec<DocumentSelection> = documents
            .iter()
            .filter(|(_, bytes)| snapshot(bytes).is_some_and(|read| read.initialization()))
            .map(|(reference, _)| DocumentSelection::of(reference))
            .collect();
        Self {
            universes: initial.clone(),
            initial_states: initial,
            proof_bounds: Vec::new(),
            protocol: None,
            memory: Vec::new(),
        }
    }

    /// FR-620: every `universes` entry names a provisioned snapshot, and
    /// every population those snapshots hold is complete, because a universe
    /// is a complete population (FSpec FR-331).
    ///
    /// # Errors
    ///
    /// [`UniverseRefusal::Unprovisioned`] naming the first entry no
    /// provisioned snapshot answers, and [`UniverseRefusal::Incomplete`]
    /// naming the first population a referenced snapshot marks incomplete.
    #[implements("FR-620-AC-10", "FR-1030-AC-13")]
    pub fn check_universes(&self, documents: &DocumentProvision) -> Result<(), UniverseRefusal> {
        use fsl_replay::{check_universes, SubjectDocuments, UniverseSelectionRefusal};
        check_universes(
            self.universes.iter().map(DocumentSelection::reference),
            SubjectDocuments::from_provision(documents),
        )
        .map_err(|refusal| match refusal {
            UniverseSelectionRefusal::Unprovisioned { position, entry } => {
                UniverseRefusal::Unprovisioned {
                    position,
                    entry: DocumentSelection::of(&entry),
                }
            }
            UniverseSelectionRefusal::Incomplete { population } => UniverseRefusal::Incomplete {
                population: PopulationKey::decode(population),
            },
        })
    }

    /// The binding `analyze` takes over this subject: the initial states,
    /// and one universe per complete population the universe snapshots
    /// declare, its keys the union of their objects' keys in reference order.
    /// An explicit subject's references were checked with
    /// [`Self::check_universes`]; the default subject leaves an incomplete
    /// population out (FR-620).
    #[ix_trace_rs::string_edge]
    pub fn binding<'a>(
        &self,
        packages: &'a fsl_semantics::model::intake::ModelPackageInput,
        documents: &'a DocumentProvision,
    ) -> SubjectBinding<'a> {
        self.binding_with_source_packages(packages, documents, &[])
            .expect("an empty source package list has no ambiguous populations")
    }

    /// Build this subject's binding while resolving scheme-less population
    /// names against the checked package's source declarations (FR-569).
    ///
    /// # Errors
    ///
    /// Returns [`AmbiguousSourcePopulation`] when more than one checked
    /// source declaration has the scheme-less population name.
    #[implements("FR-569-AC-9", "FR-480-AC-2", "FR-1030-AC-13")]
    #[ix_trace_rs::string_edge]
    pub fn binding_with_source_packages<'a>(
        &self,
        packages: &'a fsl_semantics::model::intake::ModelPackageInput,
        documents: &'a DocumentProvision,
        source_packages: &[fsl_semantics::model::domain_package::DomainPackage],
    ) -> Result<SubjectBinding<'a>, AmbiguousSourcePopulation> {
        let universes = fsl_replay::bind_universes(
            self.universes.iter().map(DocumentSelection::reference),
            fsl_replay::SubjectDocuments::from_provision(documents),
            source_packages,
        )
        .map_err(|refusal| {
            let (population, declarations) =
                fsl_replay::AmbiguousUniversePopulation::into_parts(refusal);
            AmbiguousSourcePopulation {
                population: PopulationName::decode(population),
                declarations,
            }
        })?;
        Ok(SubjectBinding {
            universe_selectors: self
                .universes
                .iter()
                .map(DocumentSelection::reference)
                .collect(),
            packages,
            snapshots: documents,
            initial: self
                .initial_states
                .iter()
                .map(DocumentSelection::reference)
                .collect(),
            universes,
        })
    }

    /// Encode this admitted subject selection using the same projection as request items.
    ///
    /// # Errors
    /// Returns the canonical encoder's refusal or the caller's byte limit.
    #[implements("FR-620-AC-19")]
    pub fn canonical_subject(&self, max_bytes: u64) -> Result<Vec<u8>, filament_canonical::Error> {
        filament_canonical::to_vec(&self.wire(), filament_canonical::Limits::new(max_bytes))
    }

    fn wire(&self) -> Value {
        let mut subject = json!({
            "initial_states": self.initial_states.iter().map(DocumentSelection::wire).collect::<Vec<_>>(),
            "universes": self.universes.iter().map(DocumentSelection::wire).collect::<Vec<_>>(),
            "proof_bounds": self.proof_bounds,
        });
        if let (Some(protocol), Some(members)) = (&self.protocol, subject.as_object_mut()) {
            members.insert("protocol".to_owned(), protocol.wire());
        }
        subject
    }

    /// This subject with the model parts it leaves out (FSL FR-1033: a
    /// subject may state only its `protocol`) taken from `base`, the request's
    /// subject.
    #[must_use]
    pub fn completed_by(mut self, base: &Self) -> Self {
        self.memory.clone_from(&base.memory);
        if self.initial_states.is_empty()
            && self.universes.is_empty()
            && self.proof_bounds.is_empty()
        {
            self.initial_states.clone_from(&base.initial_states);
            self.universes.clone_from(&base.universes);
            self.proof_bounds.clone_from(&base.proof_bounds);
        }
        self
    }

    /// Whether both subjects have the same model parts, whatever protocol
    /// either binds.
    fn same_model(&self, other: &Self) -> bool {
        self.initial_states == other.initial_states
            && self.universes == other.universes
            && self.proof_bounds == other.proof_bounds
    }
}

/// A scheme-less population name matched multiple source declarations.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("source population `{population}` is ambiguous among {declarations:?}")]
pub struct AmbiguousSourcePopulation {
    /// The population name from the snapshot.
    pub population: PopulationName,
    /// The declarations and source identities that share that name.
    pub declarations: Vec<DeclarationKey>,
}

impl AmbiguousSourcePopulation {
    /// The existing FR-480 catalog refusal for a duplicate declaration name.
    #[must_use]
    #[implements("FR-480-AC-2")]
    pub fn admission_record(&self) -> fsl_semantics::model::observation::AdmissionRecord {
        let declarations = self
            .declarations
            .iter()
            .map(|declaration| format!("{} ({})", declaration.node, declaration.package))
            .collect::<Vec<_>>()
            .join(", ");
        fsl_semantics::model::observation::AdmissionRecord {
            catalog: CatalogCode::new("ambiguous_declaration", "ambiguous-name"),
            fields: BTreeMap::from([
                ("population", self.population.to_string()),
                ("declarations", declarations),
            ])
            .into(),
            path: Vec::new(),
            kernel: None,
        }
    }
}

#[cfg(test)]
mod source_population_resolution_tests {
    use super::unique_source_population;
    use filament_checked::key::DeclarationKey;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-480-AC-2")]
    fn a_scheme_less_population_name_refuses_multiple_source_declarations() {
        let declarations = vec![
            DeclarationKey {
                package: "unit-a".to_owned(),
                node: "ix://unit-a/lamps".to_owned(),
            },
            DeclarationKey {
                package: "unit-b".to_owned(),
                node: "ix://unit-b/lamps".to_owned(),
            },
        ];
        let refusal = unique_source_population("lamps", declarations.clone())
            .expect_err("multiple source declarations must not be resolved by order");

        assert_eq!(refusal.population.as_str(), "lamps");
        assert_eq!(refusal.population.to_string(), "lamps");
        assert_eq!(refusal.declarations, declarations);
        let rendered = refusal.to_string();
        assert!(rendered.contains("unit-a"), "{rendered}");
        assert!(rendered.contains("unit-b"), "{rendered}");
    }
}

/// Why a request's `subject.universes` cannot form the subject's universes
/// (FR-620).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum UniverseRefusal {
    /// The entry at `position` names no provisioned snapshot document
    /// (`invalid-request`).
    #[error("subject.universes[{position}] {{{}, {}}} names no provisioned snapshot", entry.authority, entry.identity)]
    Unprovisioned {
        /// The entry's position in `subject.universes`.
        position: usize,
        /// The entry.
        entry: DocumentSelection,
    },
    /// A referenced snapshot marks `population` incomplete
    /// (`incomplete_population`).
    #[error("population {population} of a universe snapshot is incomplete")]
    Incomplete {
        /// The population's declaration identity.
        population: PopulationKey,
    },
}

/// The members of a snapshot the default subject reads; the snapshot itself
/// is admitted by the engine's binding.
#[derive(Deserialize)]
struct SnapshotRead {
    #[serde(rename = "model")]
    _model: SnapshotModel,
    anchor: SnapshotAnchor,
    #[serde(default, rename = "populations")]
    _populations: Vec<SnapshotPopulation>,
}

impl SnapshotRead {
    #[ix_trace_rs::string_edge]
    fn initialization(&self) -> bool {
        self.anchor.kind == "initialization"
    }
}

#[derive(Deserialize)]
struct SnapshotModel {
    #[serde(rename = "identity")]
    _identity: String,
}

#[derive(Deserialize)]
struct SnapshotAnchor {
    kind: String,
}

#[derive(Deserialize)]
struct SnapshotPopulation {
    #[serde(rename = "population")]
    _population: PopulationKey,
    #[serde(rename = "complete")]
    _complete: bool,
    #[serde(default, rename = "objects")]
    _objects: Vec<SnapshotObject>,
}

#[derive(Deserialize)]
struct SnapshotObject {
    #[serde(rename = "key")]
    _key: String,
}

fn snapshot(bytes: &[u8]) -> Option<SnapshotRead> {
    serde_json::from_slice(bytes).ok()
}

/// FSpec FR-368's `item_kind` spellings.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "kebab-case")]
pub enum ItemKindSelection {
    /// An authored clause.
    Formula,
    /// The derived deadlock-freedom item.
    DeadlockFreedom,
    /// The derived time-lock-freedom item.
    TimeLockFreedom,
    /// The derived race-freedom item.
    RaceFreedom,
    /// A refinement item.
    Refinement,
    /// A repeat's invariant obligation (FR-730).
    LoopInvariant,
    /// A repeat's termination obligation (FR-730).
    LoopTermination,
}

impl ItemKindSelection {
    const fn kind(self) -> ItemKind {
        match self {
            Self::Formula => ItemKind::Formula,
            Self::DeadlockFreedom => ItemKind::DeadlockFreedom,
            Self::TimeLockFreedom => ItemKind::TimeLockFreedom,
            Self::RaceFreedom => ItemKind::RaceFreedom,
            Self::Refinement => ItemKind::Refinement,
            Self::LoopInvariant => ItemKind::LoopInvariant,
            Self::LoopTermination => ItemKind::LoopTermination,
        }
    }
}

/// The largest count a request member carries: every JSON reader holds it
/// exactly (FSpec FR-520), and it fits the `usize` an explicit-state engine
/// counts in on every supported target.
const MAX_COUNT: u64 = 9_007_199_254_740_991;

/// Read one count member named `member`: a JSON integer from `minimum` to
/// 2^53 - 1 that fits `usize`. A larger value refuses the whole request
/// naming the member, never a silently dropped bound (FR-620).
fn count<'de, D: serde::Deserializer<'de>>(
    decoder: D,
    member: &str,
    minimum: u64,
) -> Result<u64, D::Error> {
    let value = u64::deserialize(decoder)?;
    if value < minimum || value > MAX_COUNT || usize::try_from(value).is_err() {
        return Err(serde::de::Error::custom(format!(
            "{member} {value} is not a count from {minimum} to {MAX_COUNT}"
        )));
    }
    Ok(value)
}

/// Generate the `deserialize_with` reader of each named count member.
macro_rules! count_members {
    ($($reader:ident => $member:literal),+ $(,)?) => {
        $(
            fn $reader<'de, D: serde::Deserializer<'de>>(
                decoder: D,
            ) -> Result<Option<NonZeroU64>, D::Error> {
                count(decoder, $member, 1).map(NonZeroU64::new)
            }
        )+
    };
}

count_members! {
    read_max_states => "temporal.limits.max_states",
    read_max_transitions => "temporal.limits.max_transitions",
    read_max_automaton_states => "temporal.limits.max_automaton_states",
    read_max_walk_steps => "temporal.limits.max_walk_steps",
    read_max_witness_set => "temporal.limits.max_witness_set",
    read_max_relation_tuples => "temporal.limits.max_relation_tuples",
    read_max_candidates => "temporal.limits.max_candidates",
    read_max_clocks => "temporal.limits.max_clocks",
    read_max_check_work => "temporal.limits.max_check_work",
    read_max_store_buffer => "temporal.limits.max_store_buffer",
    read_max_messages => "temporal.limits.max_messages",
    read_max_live_instances => "temporal.limits.max_live_instances",
    read_max_solver_steps => "temporal.limits.max_solver_steps",
    read_max_solver_time => "temporal.limits.max_solver_time",
}

#[implements("FR-636-AC-12")]
fn compensation_count<'de, D: serde::Deserializer<'de>>(
    decoder: D,
    member: &str,
    maximum: u64,
) -> Result<Option<NonZeroU64>, D::Error> {
    let value = count(decoder, member, 1)?;
    if value > maximum {
        return Err(serde::de::Error::custom(format!(
            "{member} {value} exceeds its published maximum {maximum}"
        )));
    }
    Ok(NonZeroU64::new(value))
}

fn read_max_compensation_definitions<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<NonZeroU64>, D::Error> {
    compensation_count(
        decoder,
        "temporal.limits.max_compensation_definitions",
        10_000,
    )
}

fn read_max_compensation_registrations<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<NonZeroU64>, D::Error> {
    compensation_count(
        decoder,
        "temporal.limits.max_compensation_registrations",
        10_000,
    )
}

fn read_max_compensation_order_nodes<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<NonZeroU64>, D::Error> {
    compensation_count(
        decoder,
        "temporal.limits.max_compensation_order_nodes",
        40_000,
    )
}

fn read_max_compensation_order_edges<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<NonZeroU64>, D::Error> {
    compensation_count(
        decoder,
        "temporal.limits.max_compensation_order_edges",
        100_000,
    )
}

fn read_max_compensation_attempts<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<NonZeroU64>, D::Error> {
    compensation_count(decoder, "temporal.limits.max_compensation_attempts", 10_000)
}

fn read_max_compensation_identity_bytes<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<NonZeroU64>, D::Error> {
    compensation_count(
        decoder,
        "temporal.limits.max_compensation_identity_bytes",
        65_536,
    )
}

/// An integer request bound, retaining out-of-range integer tokens until the
/// item kind determines whether they are a request error or an item refusal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RequestCount {
    /// The in-range integer, or `None` when the integer is out of range.
    value: Option<u64>,
}

impl RequestCount {
    #[ix_trace_rs::string_edge]
    fn read<'de, D: serde::Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        let raw = Box::<serde_json::value::RawValue>::deserialize(decoder)?;
        let token = raw.get();
        let digits = token.strip_prefix('-').unwrap_or(token);
        if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
            return Err(serde::de::Error::custom("the bound must be a JSON integer"));
        }
        let value = if token == "-0" {
            Some(0)
        } else {
            token
                .parse::<u64>()
                .ok()
                .filter(|value| *value <= MAX_COUNT)
        };
        Ok(Self { value })
    }

    fn value(self) -> Option<u64> {
        self.value
    }

    /// The request count as a platform-sized value when it is in range.
    #[must_use]
    #[implements("FSpec-FR-520-AC-22")]
    pub fn as_usize(self) -> Option<usize> {
        self.value.and_then(|value| usize::try_from(value).ok())
    }
}

impl<'de> Deserialize<'de> for RequestCount {
    fn deserialize<D: serde::Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        Self::read(decoder)
    }
}

/// FSpec FR-331's `temporal.limits`, each member a positive count.
#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct TemporalLimitsSelection {
    /// `max_states`.
    #[serde(default, deserialize_with = "read_max_states")]
    pub max_states: Option<NonZeroU64>,
    /// `max_transitions`.
    #[serde(default, deserialize_with = "read_max_transitions")]
    pub max_transitions: Option<NonZeroU64>,
    /// `max_automaton_states`.
    #[serde(default, deserialize_with = "read_max_automaton_states")]
    pub max_automaton_states: Option<NonZeroU64>,
    /// `max_walk_steps`.
    #[serde(default, deserialize_with = "read_max_walk_steps")]
    pub max_walk_steps: Option<NonZeroU64>,
    /// `max_witness_set`.
    #[serde(default, deserialize_with = "read_max_witness_set")]
    pub max_witness_set: Option<NonZeroU64>,
    /// `max_relation_tuples`.
    #[serde(default, deserialize_with = "read_max_relation_tuples")]
    pub max_relation_tuples: Option<NonZeroU64>,
    /// `max_candidates` (FR-625): the most successor candidates one expansion enumerates.
    #[serde(default, deserialize_with = "read_max_candidates")]
    pub max_candidates: Option<NonZeroU64>,
    /// `max_clocks` (FSpec FR-415).
    #[serde(default, deserialize_with = "read_max_clocks")]
    pub max_clocks: Option<NonZeroU64>,
    /// `max_check_work`, EN-6's search-pass and certificate checker work
    /// bound (setting `zone_check.max_check_work`, FR-239).
    #[serde(default, deserialize_with = "read_max_check_work")]
    pub max_check_work: Option<NonZeroU64>,
    /// `max_store_buffer` (FSpec FR-439).
    #[serde(default, deserialize_with = "read_max_store_buffer")]
    pub max_store_buffer: Option<NonZeroU64>,
    /// `max_messages` (FSpec FR-439).
    #[serde(default, deserialize_with = "read_max_messages")]
    pub max_messages: Option<NonZeroU64>,
    /// `max_live_instances` (FSpec FR-428).
    #[serde(default, deserialize_with = "read_max_live_instances")]
    pub max_live_instances: Option<NonZeroU64>,
    /// `max_compensation_definitions` (FSpec FR-059).
    #[serde(default, deserialize_with = "read_max_compensation_definitions")]
    pub max_compensation_definitions: Option<NonZeroU64>,
    /// `max_compensation_registrations` (FSpec FR-059).
    #[serde(default, deserialize_with = "read_max_compensation_registrations")]
    pub max_compensation_registrations: Option<NonZeroU64>,
    /// `max_compensation_order_nodes` (FSpec FR-059).
    #[serde(default, deserialize_with = "read_max_compensation_order_nodes")]
    pub max_compensation_order_nodes: Option<NonZeroU64>,
    /// `max_compensation_order_edges` (FSpec FR-059).
    #[serde(default, deserialize_with = "read_max_compensation_order_edges")]
    pub max_compensation_order_edges: Option<NonZeroU64>,
    /// `max_compensation_attempts` (FSpec FR-059).
    #[serde(default, deserialize_with = "read_max_compensation_attempts")]
    pub max_compensation_attempts: Option<NonZeroU64>,
    /// `max_compensation_identity_bytes` (FSpec FR-059).
    #[serde(default, deserialize_with = "read_max_compensation_identity_bytes")]
    pub max_compensation_identity_bytes: Option<NonZeroU64>,
    /// `max_solver_steps` (FSpec FR-368).
    #[serde(default, deserialize_with = "read_max_solver_steps")]
    pub max_solver_steps: Option<NonZeroU64>,
    /// `max_solver_time` (FSpec FR-368).
    #[serde(default, deserialize_with = "read_max_solver_time")]
    pub max_solver_time: Option<NonZeroU64>,
}

impl TemporalLimitsSelection {
    /// Whether a protocol product bound (FR-225, FSpec FR-428) is set,
    /// which only a run over a protocol subject reads.
    #[implements("FR-1048-AC-5")]
    fn sets_protocol_limits(&self) -> bool {
        self.max_store_buffer.is_some()
            || self.max_messages.is_some()
            || self.max_live_instances.is_some()
    }

    /// Whether any recording-only compensation limit was supplied.
    #[implements("FR-636-AC-12")]
    fn sets_recording_compensation_limits(&self) -> bool {
        self.max_compensation_definitions.is_some()
            || self.max_compensation_registrations.is_some()
            || self.max_compensation_order_nodes.is_some()
            || self.max_compensation_order_edges.is_some()
            || self.max_compensation_attempts.is_some()
            || self.max_compensation_identity_bytes.is_some()
    }

    /// Whether a limit no explicit-state EN-1 run reads is set.
    #[implements("FR-1048-AC-5")]
    fn sets_other_engine_limits(&self) -> bool {
        [self.max_solver_steps, self.max_solver_time]
            .iter()
            .any(Option::is_some)
    }
}

/// A refinement item's abstract subject, FSpec FR-368's `{identity,
/// initial_states}`: the abstract model's domain package identity and the
/// snapshots its initial states are read from.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct AbstractSubjectSelection {
    /// The abstract model's domain package identity.
    pub identity: String,
    /// The abstract subject's initial-state snapshots, in request order.
    pub initial_states: Vec<DocumentSelection>,
    /// The declaration-owned abstract protocol's explicit instance and capacities.
    #[serde(default)]
    pub protocol: Option<ProtocolSelection>,
}

/// FSpec FR-331's `temporal` member of a document item, without the
/// `fairness` FSL resolves from the checked clause.
#[derive(Clone, Debug, Default, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct TemporalSelection {
    /// The item kind; `formula` when absent.
    #[serde(default)]
    pub item_kind: Option<ItemKindSelection>,
    /// Protocol-analysis profile (FR-636, FR-575).
    #[serde(default)]
    pub profile: Option<String>,
    /// The item's model subject; the request's when absent.
    #[serde(default)]
    pub subject: Option<SubjectSelection>,
    /// A refinement item's abstract subject (FR-630, FSpec FR-368).
    #[serde(default)]
    pub abstract_subject: Option<AbstractSubjectSelection>,
    /// The stutter-closure premise.
    #[serde(default)]
    pub stutter_closure: Option<bool>,
    /// A bounded search's horizon.
    #[serde(default)]
    pub max_depth: Option<RequestCount>,
    /// Realizability's local-history bound (FR-636, ADR-036 PA-14).
    #[serde(default)]
    pub max_history: Option<RequestCount>,
    /// The item's own budgets.
    #[serde(default)]
    pub limits: Option<TemporalLimitsSelection>,
    /// The SMT encoding budgets.
    #[serde(default)]
    pub smt_encoding: Option<Value>,
    /// The witness walks per initial state (FSpec FR-392).
    #[serde(default)]
    pub witness_samples: Option<u64>,
    /// The witness-sampling seed (FSpec FR-392).
    #[serde(default)]
    pub seed: Option<Value>,
}

impl TemporalSelection {
    /// The witness-sampling seed as an unsigned count: a JSON integer or its
    /// decimal string; `None` when absent or neither.
    fn seed_count(&self) -> Option<u64> {
        match self.seed.as_ref()? {
            Value::Number(number) => number.as_u64(),
            Value::String(text) => text.parse().ok(),
            _ => None,
        }
    }
}

/// FSpec FR-331's `check` member: the case budget of a value-validity or
/// operation-contract item.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct CheckSelection {
    /// `limits.max_cases`.
    pub limits: CheckLimitsSelection,
}

/// `check.limits`.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct CheckLimitsSelection {
    /// The case budget.
    pub max_cases: NonZeroU64,
}

/// One FSpec FR-520 analysis item, as a document writes it. Closed: an
/// unknown member, and each member FSL computes, refuses the request.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ItemSelection {
    /// The claim's declared name.
    pub claim: Option<String>,
    /// The FSpec FR-290 kind, or `simulation`.
    pub kind: Option<String>,
    /// The backend the caller names.
    pub backend: Option<String>,
    /// Whether the aggregate counts the item; `true` when absent.
    pub required: Option<bool>,
    /// FSpec FR-331 `temporal`.
    pub temporal: Option<TemporalSelection>,
    /// FSpec FR-331 `probabilistic`.
    pub probabilistic: Option<Value>,
    /// The edge-decoded probabilistic selection, when the request carried one.
    /// The raw member above is retained only for request echo; analysis
    /// decisions use this typed value.
    pub probabilistic_input: Option<ProbabilisticSelectionInput>,
    /// FSpec FR-331 `hybrid`.
    pub hybrid: Option<Value>,
    /// FSpec FR-331 `check`.
    pub check: Option<CheckSelection>,
    /// FSpec FR-331 `options`.
    pub options: Option<BTreeMap<String, String>>,
    /// Request directory used to resolve selected Kani and Verus paths after
    /// backend routing. This is neither decoded from nor serialized to the
    /// request.
    #[doc(hidden)]
    pub prove_request_dir: Option<std::path::PathBuf>,
    /// Original input item index for path diagnostics after item expansion.
    #[doc(hidden)]
    pub prove_pointer_index: Option<usize>,
    /// FSpec FR-382 `reductions`, over the unit's declarations (FR-623).
    pub reductions: Option<Value>,
    /// FSpec FR-331 `correspondence`.
    pub correspondence: Option<Value>,
    /// FSpec FR-331 `premises`.
    pub premises: Option<Value>,
    /// FSpec FR-331 `assessed_root`.
    pub assessed_root: Option<Value>,
    /// A `finite-replay` item's supplied trace.
    pub trace: Option<DocumentSelection>,
    /// An FR-739 finite trace population for a finite hyper item.
    pub traces: Option<DocumentSelection>,
    /// A `global-conformance` item's supplied FR-737 recording.
    pub recording: Option<DocumentSelection>,
    /// The runtime-selected origin workflow key (FSpec FR-520-AC-22).
    pub execution_instance: Option<WorkflowInstanceKey>,
    /// Selected on-each workflow relationships (FSpec FR-520-AC-23).
    pub workflow_bindings: Option<RecordingWorkflowBindings>,
    /// FR-1046 receipt selectors, validated before document intake.
    pub effect_decisions: Option<Value>,
    /// The activated population used to close a recording's fan-out scope.
    pub population: Option<Value>,
    /// FR-896: `batch` or `incremental` assessment of a recording.
    pub assessment: Option<super::request::AssessmentMode>,
    /// A `simulation` item's settings (FR-634).
    pub simulation: Option<super::SimulationSelection>,
}

impl ItemSelection {
    /// Backend options used for execution. Prove keeps authored values here
    /// until the selected backend has been resolved.
    #[doc(hidden)]
    pub(crate) fn backend_options(&self) -> BTreeMap<String, String> {
        self.options.clone().unwrap_or_default()
    }

    /// Carry authored options and their path-resolution context with each
    /// resolved occurrence instead of associating them by expanded index.
    pub(crate) fn prove_option_context(&self) -> Option<super::request::ProveOptionContext> {
        (self.options.is_some() || self.prove_request_dir.is_some()).then(|| {
            super::request::ProveOptionContext {
                authored_options: self.options.clone(),
                request_dir: self.prove_request_dir.clone(),
            }
        })
    }

    /// Resolve scope only after the offending member is fixed. An unknown
    /// name or ambiguous declaration cannot replace that diagnostic.
    #[implements("FSpec-FR-521-AC-2", "FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
    fn recording_refusal(
        &self,
        index: RequestIndex,
        on_each: Option<bool>,
        temporal: impl FnOnce(&str) -> bool,
    ) -> Option<ResolvedItem> {
        let (member, cause) = self.recording_selection_member(on_each)?;
        let item = invalid_member_cause(
            index,
            self.claim.as_deref().unwrap_or_default(),
            member,
            cause,
        );
        if self.kind.is_none()
            && self.recording.is_none()
            && self.claim.as_deref().is_some_and(temporal)
        {
            return Some(item.with_settlement_kind(Capability::TemporalSatisfaction));
        }
        Some(self.early_settlement(item))
    }

    /// A refusal can precede claim lookup or kind admission. Keep only the
    /// scope known at that point, without changing which error wins. A
    /// derived temporal item or a recording can identify its own scope.
    #[implements("FSpec-FR-521-AC-2", "FR-622-AC-3")]
    fn early_settlement(&self, item: ResolvedItem) -> ResolvedItem {
        let inferred = if self.recording.is_some() {
            Some(Capability::GlobalConformance)
        } else {
            self.temporal
                .as_ref()
                .and_then(|temporal| temporal.item_kind)
                .filter(|kind| kind.kind() != ItemKind::Formula)
                .map(|_| Capability::TemporalSatisfaction)
        };
        self.settlement(item, inferred)
    }

    /// Use the declaration's default only if no kind was supplied.
    #[implements("FSpec-FR-521-AC-2", "FR-622-AC-3")]
    fn settlement(&self, item: ResolvedItem, inferred: Option<Capability>) -> ResolvedItem {
        if !matches!(item, ResolvedItem::Settled { .. }) {
            return item;
        }
        match self.settlement_kind(inferred) {
            // Composition resolution owns its scope once the name matches.
            Some(Capability::Composition) | None => item,
            Some(kind) => item.with_settlement_kind(kind),
        }
    }

    #[implements("FSpec-FR-521-AC-2", "FR-622-AC-3")]
    fn settlement_kind(&self, inferred: Option<Capability>) -> Option<Capability> {
        match self.kind.as_deref() {
            Some(REFINEMENT_KIND) => Some(Capability::TemporalSatisfaction),
            Some(label) => capability_from_wire(label).ok(),
            None => inferred,
        }
    }

    #[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
    fn recording_selection_member(
        &self,
        on_each: Option<bool>,
    ) -> Option<(&'static str, &'static str)> {
        let selected = if self.workflow_bindings.is_some() {
            Some("workflow_bindings")
        } else if self.execution_instance.is_some() {
            Some("execution_instance")
        } else {
            None
        };
        let recording_mode = self.recording.is_some()
            && self
                .kind
                .as_deref()
                .is_none_or(|kind| kind == "global-conformance")
            && self
                .temporal
                .as_ref()
                .and_then(|temporal| temporal.item_kind)
                .is_none_or(|kind| kind.kind() == ItemKind::Formula);
        if !recording_mode || on_each.is_none() {
            return selected.map(|member| (member, "invalid-value"));
        }
        match on_each {
            Some(true) if self.execution_instance.is_some() => {
                Some(("execution_instance", "invalid-value"))
            }
            Some(false) if self.workflow_bindings.is_some() => {
                Some(("workflow_bindings", "invalid-value"))
            }
            Some(false) if self.execution_instance.is_none() => {
                Some(("execution_instance", "missing-member"))
            }
            _ => None,
        }
    }

    /// Whether the item carries a member whose in-process route `analyze`
    /// does not build yet, so the item settles `unsupported` on its own.
    #[implements("FR-1048-AC-5")]
    fn unrouted(&self) -> bool {
        self.unrouted_routing_options(false, false)
            || self.temporal.as_ref().is_some_and(|temporal| {
                temporal
                    .limits
                    .is_some_and(|limits| limits.max_live_instances.is_some())
            })
    }

    /// [`Self::unrouted`] for an item whose `options` are negotiated against
    /// its candidates' published values (FR-243, FR-635) when it names no
    /// backend, as a temporal claim's `method` is; `options_negotiated`
    /// false sends an option only to the backend the item names (FR-967).
    fn unrouted_routing_options(
        &self,
        options_negotiated: bool,
        reads_witness_sampling: bool,
    ) -> bool {
        self.unrouted_members(options_negotiated)
            || (!reads_witness_sampling
                && self.temporal.as_ref().is_some_and(|temporal| {
                    temporal.witness_samples.is_some() || temporal.seed.is_some()
                }))
    }

    /// [`Self::unrouted`] without the witness sampling members, which a
    /// state-graph claim reads (FR-628). Its backend options are negotiated
    /// against the candidates' published values, as for other temporal
    /// claims (FR-243).
    #[implements("FR-1048-AC-5")]
    fn unrouted_beyond_sampling(&self) -> bool {
        self.unrouted_members(true)
            || self.temporal.as_ref().is_some_and(|temporal| {
                temporal
                    .limits
                    .is_some_and(|limits| limits.max_live_instances.is_some())
            })
    }

    #[implements("FR-636-AC-12", "FR-896-AC-12", "FSpec-FR-331-AC-52")]
    fn unrouted_members(&self, options_negotiated: bool) -> bool {
        let temporal = self.temporal.as_ref();
        let protocol_analysis = matches!(
            self.kind.as_deref(),
            Some("local-projection" | "realizability")
        );
        self.hybrid.is_some()
            || self.correspondence.is_some()
            || (self.premises.is_some() && !protocol_analysis)
            || (self.assessed_root.is_some()
                && !protocol_analysis
                && !(self.kind.as_deref() == Some(capability_wire(Capability::GlobalConformance))
                    && self.recording.is_some()))
            || (self.trace.is_some()
                && self.kind.as_deref() != Some(capability_wire(Capability::FiniteReplay)))
            || (self.recording.is_some()
                && self.kind.as_deref() != Some(capability_wire(Capability::GlobalConformance)))
            || self.simulation.is_some()
            // An option is sent only to the backend the item names (FR-967),
            // unless the item's candidates negotiate it (FR-243).
            || (!options_negotiated
                && self.backend.is_none()
                && !protocol_analysis
                && self
                    .options
                    .as_ref()
                    .is_some_and(|options| !options.is_empty()))
            || temporal.is_some_and(|temporal| {
                (temporal.abstract_subject.is_some()
                    && !matches!(temporal.item_kind, Some(ItemKindSelection::Refinement)))
                    || temporal.smt_encoding.is_some()
                    || temporal
                        .limits
                        .is_some_and(|limits| limits.sets_other_engine_limits())
                    || temporal.limits.is_some_and(|limits| {
                        limits.sets_recording_compensation_limits()
                            && (self.kind.as_deref()
                                != Some(capability_wire(Capability::GlobalConformance))
                                || self.recording.is_none())
                    })
                    || (self
                        .kind
                        .as_deref()
                        .is_some_and(|kind| kind != capability_wire(Capability::Schedulability))
                        && temporal
                            .limits
                            .is_some_and(|limits| limits.max_check_work.is_some()))
            })
    }
}

/// An engine limit named in the request's probabilistic member.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProbabilisticLimitField {
    /// Exact maximum states.
    MaxStates,
    /// Exact maximum transitions.
    MaxTransitions,
    /// Exact maximum automaton states.
    MaxAutomatonStates,
    /// Exact maximum iterations.
    MaxIterations,
    /// Exact precision bits.
    PrecisionBits,
    /// Exact maximum precision bits.
    MaxPrecisionBits,
    /// Exact maximum rational bits.
    MaxRationalBits,
    /// Exact maximum policy iterations.
    MaxPolicyIterations,
    /// Exact maximum witness paths.
    MaxWitnessPaths,
    /// Exact maximum clocks.
    MaxClocks,
    /// Exact maximum clock scale.
    MaxClockScale,
    /// Exact maximum clock cap.
    MaxClockCap,
    /// Statistical maximum samples.
    MaxSamples,
    /// Statistical maximum draws.
    MaxDraws,
    /// Statistical maximum cycle steps.
    MaxCycleSteps,
    /// Statistical maximum timed-sampling steps.
    MaxSampleSteps,
}

/// The edge's result when decoding a request's probabilistic member.
#[derive(Clone, Debug, PartialEq)]
pub struct ProbabilisticSelectionInput {
    /// The typed selection, or a marker to preserve item-local refusal.
    pub selection: Result<ProbabilisticSelection, ()>,
    /// Limit members named in the raw request, even if their values are
    /// malformed. Engine-bound conflict detection depends on member presence.
    pub stated_limits: Vec<ProbabilisticLimitField>,
}

/// The typed probabilistic request fields after edge decoding.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ProbabilisticSelection {
    /// The explicitly selected evidence kind.
    pub evidence: Option<String>,
    /// Statistical method selection.
    pub method: Option<StatisticalMethodSelection>,
    /// Statistical seed spelling.
    pub seed: Option<String>,
    /// Maximum number of witnesses.
    pub max_witnesses: Option<u32>,
    /// Worker count.
    pub workers: Option<NonZeroU32>,
    /// Timed-sampling selection.
    pub timed_sampling: Option<TimedSamplingSelection>,
    /// Limits parsed independently under both evidence-specific schemas.
    pub limits: Option<ProbabilisticLimitsSelection>,
}

/// Both interpretations of the same request `limits` value. The claim may
/// choose an evidence default only after it has been resolved in the core.
#[derive(Clone, Debug, PartialEq)]
pub struct ProbabilisticLimitsSelection {
    /// Exact-probabilistic schema parse result.
    pub exact: Result<ExactLimitsSelection, ()>,
    /// Statistical schema parse result.
    pub statistical: Result<StatisticalLimitsSelection, ()>,
}

/// Statistical method wire data, already decoded by the edge.
#[derive(Clone, Debug, PartialEq)]
pub struct StatisticalMethodSelection {
    /// The method name as supplied.
    pub kind: String,
    /// The regenerative minimum cycle count.
    pub min_cycles: Option<u64>,
}

/// Timed-sampling values, already decoded by the edge.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct TimedSamplingSelection {
    /// Sampling quantum.
    pub q: Option<u32>,
    /// Maximum sampled steps.
    pub max_sample_steps: Option<u64>,
}

/// Statistical limits in FR-191's request spelling.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct StatisticalLimitsSelection {
    /// Maximum samples.
    pub max_samples: Option<NonZeroU64>,
    /// Maximum draws.
    pub max_draws: Option<NonZeroU64>,
    /// Maximum cycle steps.
    pub max_cycle_steps: Option<NonZeroU64>,
}

/// Exact limits in FR-203's flat request spelling.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ExactLimitsSelection {
    /// Maximum states.
    pub max_states: Option<NonZeroU64>,
    /// Maximum transitions.
    pub max_transitions: Option<NonZeroU64>,
    /// Maximum automaton states.
    pub max_automaton_states: Option<NonZeroU64>,
    /// Maximum iterations.
    pub max_iterations: Option<NonZeroU64>,
    /// Initial precision.
    pub precision_bits: Option<NonZeroU32>,
    /// Maximum precision.
    pub max_precision_bits: Option<NonZeroU32>,
    /// Maximum rational bit width.
    pub max_rational_bits: Option<NonZeroU64>,
    /// Maximum policy iterations.
    pub max_policy_iterations: Option<NonZeroU64>,
    /// Maximum witness paths.
    pub max_witness_paths: Option<u64>,
    /// Maximum clocks.
    pub max_clocks: Option<NonZeroU64>,
    /// Maximum clock scale.
    pub max_clock_scale: Option<NonZeroU64>,
    /// Maximum clock cap.
    pub max_clock_cap: Option<NonZeroU64>,
}

/// FR-741's default `min_cycles` of the regenerative method a long-run
/// fraction defaults to.
const DEFAULT_MIN_CYCLES: u64 = 100;

impl TimedSamplingSelection {
    fn resolve(self) -> fsl_replay::statistical::TimedSampling {
        let defaults = fsl_replay::statistical::TimedSampling::default();
        fsl_replay::statistical::TimedSampling {
            q: self.q.unwrap_or(defaults.q),
            max_sample_steps: self.max_sample_steps.unwrap_or(defaults.max_sample_steps),
        }
    }
}

/// FR-191's `StatisticalLimits` members of `probabilistic.limits` (FR-741):
/// each a positive count, the published default when absent.
impl StatisticalLimitsSelection {
    fn resolve(&self) -> fsl_replay::statistical::StatisticalLimits {
        let defaults = fsl_replay::statistical::StatisticalLimits::default();
        fsl_replay::statistical::StatisticalLimits {
            max_samples: self
                .max_samples
                .map_or(defaults.max_samples, NonZeroU64::get),
            max_draws: self.max_draws.map_or(defaults.max_draws, NonZeroU64::get),
            max_cycle_steps: self
                .max_cycle_steps
                .map_or(defaults.max_cycle_steps, NonZeroU64::get),
        }
    }
}

/// FR-203's `ExactProbLimits` members of `probabilistic.limits` (FR-741),
/// in FSpec FR-411's flat spelling: the `model` members sit beside the
/// solver members. Each is a positive count, the published default when
/// absent.
impl ExactLimitsSelection {
    fn resolve(&self) -> Result<crate::exact_probabilistic::ExactProbLimits, ()> {
        let mut limits = crate::exact_probabilistic::ExactProbLimits::default();
        let count = |value: NonZeroU64| usize::try_from(value.get()).map_err(|_| ());
        if let Some(value) = self.max_states {
            limits.model.limits.max_states = count(value)?;
        }
        if let Some(value) = self.max_transitions {
            limits.model.limits.max_transitions = count(value)?;
        }
        if let Some(value) = self.max_automaton_states {
            limits.model.max_automaton_states = value.get();
        }
        if let Some(value) = self.max_iterations {
            limits.max_iterations = value.get();
        }
        if let Some(value) = self.precision_bits {
            limits.precision_bits = value.get();
        }
        if let Some(value) = self.max_precision_bits {
            limits.max_precision_bits = value.get();
        }
        if let Some(value) = self.max_rational_bits {
            limits.max_rational_bits = value.get();
        }
        if let Some(value) = self.max_policy_iterations {
            limits.max_policy_iterations = value.get();
        }
        if let Some(value) = self.max_witness_paths {
            limits.max_witness_paths = value;
        }
        if let Some(value) = self.max_clocks {
            limits.max_clocks = value.get();
        }
        if let Some(value) = self.max_clock_scale {
            limits.max_clock_scale = value.get();
        }
        if let Some(value) = self.max_clock_cap {
            limits.max_clock_cap = value.get();
        }
        if limits.precision_bits > limits.max_precision_bits {
            return Err(());
        }
        Ok(limits)
    }
}

/// FR-741's `probabilistic` request member as the item it negotiates: the
/// evidence kind (`default_evidence` when absent), its method, seed and
/// budgets, each absent member at its published default. `long_run` selects
/// the default method of a long-run fraction, `regenerative` with
/// `min_cycles` 100 (FR-190).
fn probabilistic_item(
    input: &ProbabilisticSelectionInput,
    default_evidence: EvidenceKind,
    long_run: bool,
) -> Result<super::ProbabilisticItem, ()> {
    let selection = input.selection.as_ref().map_err(|_| ())?;
    let evidence = selection
        .evidence
        .as_deref()
        .map(EvidenceKind::from_wire)
        .unwrap_or(Some(default_evidence))
        .ok_or(())?;
    let timed_sampling = selection
        .timed_sampling
        .map(TimedSamplingSelection::resolve);
    let (method, seed, sampler, limits) = match evidence {
        EvidenceKind::Exact => {
            if selection.method.is_some() || selection.seed.is_some() || timed_sampling.is_some() {
                return Err(());
            }
            let limits = match selection.limits.as_ref() {
                None => crate::exact_probabilistic::ExactProbLimits::default(),
                Some(limits) => limits.exact.as_ref().map_err(|_| ())?.resolve()?,
            };
            (None, None, None, super::ProbabilisticLimits::Exact(limits))
        }
        EvidenceKind::Statistical => {
            let method = match selection.method.as_ref() {
                None if long_run => fsl_replay::statistical::StatisticalMethod::Regenerative {
                    min_cycles: DEFAULT_MIN_CYCLES,
                },
                None => fsl_replay::statistical::StatisticalMethod::Okamoto,
                Some(method) => match method.kind.as_str() {
                    "okamoto" if method.min_cycles.is_none() => {
                        fsl_replay::statistical::StatisticalMethod::Okamoto
                    }
                    "sprt" if method.min_cycles.is_none() => {
                        fsl_replay::statistical::StatisticalMethod::Sprt
                    }
                    "clopper-pearson" if method.min_cycles.is_none() => {
                        fsl_replay::statistical::StatisticalMethod::ClopperPearson
                    }
                    "regenerative" => fsl_replay::statistical::StatisticalMethod::Regenerative {
                        min_cycles: method.min_cycles.ok_or(())?,
                    },
                    _ => return Err(()),
                },
            };
            let seed = selection
                .seed
                .as_deref()
                .unwrap_or("0")
                .parse::<u64>()
                .map_err(|_| ())?;
            let sampler = filament_semantic_value::selection::DefinitionRef::new(
                "agent-ix",
                "filament.simulation.sampler/v1",
            )
            .map_err(|_| ())?;
            let limits = match selection.limits.as_ref() {
                None => fsl_replay::statistical::StatisticalLimits::default(),
                Some(limits) => limits.statistical.as_ref().map_err(|_| ())?.resolve(),
            };
            (
                Some(method),
                Some(seed),
                Some(sampler),
                super::ProbabilisticLimits::Statistical(limits),
            )
        }
    };
    Ok(super::ProbabilisticItem {
        evidence,
        limits,
        method,
        seed,
        sampler,
        max_witnesses: selection.max_witnesses,
        workers: selection.workers,
        symmetry: Vec::new(),
        timed_sampling,
    })
}

fn resolve_probabilistic_input(
    index: RequestIndex,
    name: &str,
    input: &ProbabilisticSelectionInput,
    default_evidence: EvidenceKind,
    long_run: bool,
) -> Result<super::ProbabilisticItem, ResolvedItem> {
    probabilistic_item(input, default_evidence, long_run)
        .map_err(|()| invalid_value(index, name, "probabilistic"))
}

fn resolve_probabilistic_selection(
    index: RequestIndex,
    name: &str,
    selection: &ItemSelection,
    package: &CheckedPackage,
    claim: &OccurrenceKey,
    kind: Capability,
) -> Result<Option<super::ProbabilisticItem>, ResolvedItem> {
    let input = decoded_probabilistic_input(index, name, selection)?;
    if input.is_some() && kind != Capability::ProbabilisticSatisfaction {
        return Err(invalid_value(index, name, "probabilistic"));
    }
    let default = ProbabilisticSelectionInput {
        selection: Ok(ProbabilisticSelection::default()),
        stated_limits: Vec::new(),
    };
    let Some(input) = input.or((kind == Capability::ProbabilisticSatisfaction).then_some(&default))
    else {
        return Ok(None);
    };
    let checked = package.checker_record().probabilistic_claim_at(claim);
    let default_evidence = match checked {
        Some(checked) if fsl_semantics::check::claim_exact_only(checked.claim()) => {
            EvidenceKind::Exact
        }
        _ => EvidenceKind::Statistical,
    };
    let long_run = checked.is_some_and(|checked| {
        matches!(
            checked.form(),
            filament_checked::model::probabilistic::ProbForm::LongRunFraction { .. }
        )
    });
    resolve_probabilistic_input(index, name, input, default_evidence, long_run).map(Some)
}

/// Return the typed probabilistic request the command edge decoded. A raw
/// member without that typed value is an invalid runtime selection; treating
/// it as omitted would silently apply claim defaults.
fn decoded_probabilistic_input<'a>(
    index: RequestIndex,
    name: &str,
    selection: &'a ItemSelection,
) -> Result<Option<&'a ProbabilisticSelectionInput>, ResolvedItem> {
    match (
        selection.probabilistic.as_ref(),
        selection.probabilistic_input.as_ref(),
    ) {
        (Some(_), None) => Err(invalid_value(index, name, "probabilistic")),
        (_, input) => Ok(input),
    }
}

/// One item as [`resolve_items`] resolved it.
pub enum ResolvedItem {
    /// Request-wide selection failed before negotiation. This is returned
    /// alone, with the original expansion stop and its bound, never as a claim.
    SelectionStopped(fsl_eval::simulation::ExpansionFailure, Option<u64>),
    /// An item `analyze` runs once it is negotiated.
    Claim(Box<ResolvedClaim>),
    /// A claim settled before negotiation, retaining its request and required flag.
    SettledClaim {
        /// The independently resolved request item.
        claim: Box<ResolvedClaim>,
        /// Its original input-availability settlement.
        record: Box<TerminalRecord>,
    },
    /// A `simulation` item (FR-634), which settles no claim and is not
    /// negotiated.
    Simulation(Box<super::SimulationItem>),
    /// A composition item or one of its premise items (FSL FR-1044).
    Composition(Box<CompositionClaim>),
    /// An item settled without running: its terminal record.
    Settled {
        /// The declared name the item used, when it named one.
        claim_name: Option<String>,
        /// Whether the item has an activation scope, so it carries FR-622's
        /// `axes` even when it settled before its request was written.
        scoped: bool,
        /// The settled record.
        record: Box<TerminalRecord>,
    },
}

impl ResolvedItem {
    /// Only a settlement without an echo needs to retain its scope here.
    /// Claims carry their own kind into negotiation.
    #[implements("FSpec-FR-521-AC-2", "FR-622-AC-3")]
    fn with_settlement_kind(mut self, kind: Capability) -> Self {
        if let Self::Settled { scoped, .. } = &mut self {
            *scoped = has_activation_scope(kind);
        }
        self
    }
}

/// A resolved claim item with its declared name and its candidate outcome.
pub struct ResolvedClaim {
    /// The item `analyze` takes.
    pub item: ClaimItem,
    /// The declared name of the claim, or a derived item's anchor.
    pub claim_name: String,
    /// The candidates the registry gives the item.
    pub candidates: CandidateOutcome,
    /// The item's model subject.
    pub subject: SubjectSelection,
    /// An item whose own subject differs from the request's, or that
    /// carries a member `analyze` has no in-process route for, settles
    /// `unsupported` without being negotiated.
    pub unrouted: bool,
}

/// The caller's negotiation (FR-281 "Negotiated items"): FSL computes the
/// candidates, and the caller settles each item from them, as CG's
/// `negotiate_*` does in the driver.
pub trait Negotiate {
    /// The disposition and its diagnostic for `item` over `candidates`, using
    /// the request owner for any bounded negotiation work. A bounded-work stop
    /// is returned unchanged for settlement to record against that owner. The
    /// owner is the same context used to resolve and settle this item; callers
    /// must not create a per-item root.
    fn negotiate(
        &mut self,
        item: &ClaimItem,
        candidates: &CandidateOutcome,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
        cancel: &Cancel,
    ) -> Result<(RouteDisposition, Option<DispositionDiagnostic>), filament_exact::Stop>;
}

fn unknown_claim(index: RequestIndex, name: &str) -> ResolvedItem {
    let mut detail = Map::new();
    detail.insert("name".to_owned(), json!(name));
    ResolvedItem::Settled {
        claim_name: Some(name.to_owned()),
        scoped: false,
        record: Box::new(TerminalRecord::disposition_invalid_request(
            index,
            CatalogCode::new("invalid_capability", "unknown-claim"),
            detail,
        )),
    }
}

/// FR-628 "Refusals": `witness_samples` on a claim that is not `possible`,
/// and a `seed` that is no unsigned count, refuse the item `invalid-request`
/// naming the member.
fn sampling_refusal(
    index: RequestIndex,
    name: &str,
    claim: &filament_checked::model::state_graph::CheckedStateGraphClaim,
    temporal: &TemporalSelection,
) -> Option<ResolvedItem> {
    let member = if temporal.witness_samples.is_some()
        && !matches!(
            claim.form().view(),
            filament_checked::model::state_graph::StateGraphFormView::Possible { .. }
        ) {
        "temporal.witness_samples"
    } else if temporal.seed.is_some() && temporal.seed_count().is_none() {
        "temporal.seed"
    } else {
        return None;
    };
    let mut detail = Map::new();
    detail.insert("member".to_owned(), json!(member));
    Some(ResolvedItem::Settled {
        claim_name: Some(name.to_owned()),
        scoped: false,
        record: Box::new(TerminalRecord::disposition_invalid_request(
            index,
            CatalogCode::new("invalid_runtime_input", "invalid-value"),
            detail,
        )),
    })
}

fn invalid_kind(index: RequestIndex, name: Option<&str>, cause: &'static str) -> ResolvedItem {
    ResolvedItem::Settled {
        claim_name: name.map(str::to_owned),
        scoped: false,
        record: Box::new(TerminalRecord::disposition_invalid_request(
            index,
            CatalogCode::new("invalid_capability", cause),
            Map::new(),
        )),
    }
}

/// An inapplicable kind whose typed request echo cannot be constructed.
#[implements("FR-507-AC-1")]
fn inapplicable_kind(
    index: RequestIndex,
    name: Option<&str>,
    kind: Capability,
    family: Option<filament_checked::model::capability::DeclarationFamily>,
) -> ResolvedItem {
    let diagnostic = DispositionDiagnostic {
        code: CatalogCode::new("invalid_capability", "inapplicable-kind"),
        payload: Payload::Inapplicable {
            request_index: index,
            capability: kind,
            family,
        },
    };
    ResolvedItem::Settled {
        claim_name: name.map(str::to_owned),
        scoped: false,
        record: Box::new(TerminalRecord::disposition_invalid_request(
            index,
            diagnostic.code,
            diagnostic.payload.detail(),
        )),
    }
}

/// FR-967, FSpec FR-779: an item naming a registered backend with an option
/// that backend's manifest does not publish settles `invalid-request`
/// `invalid_capability`/`unknown-option`, naming the least unpublished
/// name. An item naming no backend, or one the registry does not hold
/// (which settles `unknown-backend`), is not checked.
fn unknown_option(
    index: RequestIndex,
    name: Option<&str>,
    registry: &Registry,
    named: Option<&BackendId>,
    options: &BTreeMap<String, String>,
    pointer_index: Option<usize>,
) -> Option<ResolvedItem> {
    let backend = named?;
    let option = registry
        .descriptor(backend)?
        .unpublished_option(options.keys())?;
    let mut detail = Map::new();
    detail.insert("request_index".to_owned(), json!(index.get()));
    detail.insert("backend".to_owned(), json!(backend.as_str()));
    detail.insert("option".to_owned(), json!(option));
    detail.insert("member".to_owned(), json!(option));
    if let Some(pointer_index) = pointer_index {
        detail.insert("value".to_owned(), json!(options.get(option)));
        detail.insert(
            "pointer".to_owned(),
            json!(format!(
                "/request/items/{pointer_index}/options/{}",
                json_pointer_escape(option)
            )),
        );
    }
    Some(ResolvedItem::Settled {
        claim_name: name.map(str::to_owned),
        scoped: false,
        record: Box::new(TerminalRecord::disposition_invalid_request(
            index,
            CatalogCode::new("invalid_capability", "unknown-option"),
            detail,
        )),
    })
}

/// FR-833's selected-backend option table. This runs only after FR-290 has
/// produced a unique target and the claim kind is applicable.
#[implements("FSpec-FR-833-AC-24", "FSpec-FR-833-AC-26")]
#[implements("FSpec-FR-833-AC-27", "FSpec-FR-833-AC-29")]
fn prove_options_refusal(
    item: &mut ClaimItem,
    descriptor: &fsl_route::BackendDescriptor,
) -> Option<TerminalRecord> {
    let context = item
        .options
        .prove_authored_options
        .clone()
        .unwrap_or_default();
    let authored = context.authored_options.clone().unwrap_or_default();
    let backend = descriptor.id().as_str();
    let index = item.request_index;
    let pointer_index = item
        .options
        .prove_pointer_index
        .unwrap_or_else(|| index.get());
    if let Some(option) = descriptor.unpublished_option(authored.keys()) {
        return Some(prove_option_record(
            index,
            backend,
            option,
            authored.get(option),
            pointer_index,
            "unknown-option",
        ));
    }
    if backend != "kani" && backend != "verus" {
        item.options.backend_options = authored;
        return None;
    }
    if let Some(member) = ["crate", "toolchain"]
        .into_iter()
        .find(|member| !authored.contains_key(*member))
    {
        return Some(prove_option_record(
            index,
            backend,
            member,
            None,
            pointer_index,
            "missing-member",
        ));
    }
    let mut effective = authored.clone();
    if let Some(request_dir) = context.request_dir.as_deref() {
        for member in ["crate", "toolchain"] {
            if let Some(raw) = authored.get(member).filter(|raw| !raw.is_empty()) {
                if let Some(path) = resolve_prove_path(raw, request_dir) {
                    effective.insert(member.to_owned(), path.to_string_lossy().into_owned());
                }
            }
        }
    }
    item.options.backend_options = effective;
    let crate_value = authored.get("crate").expect("required option checked");
    let resolved_crate = item.options.backend_options.get("crate");
    if crate_value.is_empty()
        || !resolved_crate.is_some_and(|path| {
            let path = std::path::Path::new(path);
            path.is_absolute() && cargo_library_target(path)
        })
    {
        return Some(prove_option_record(
            index,
            backend,
            "crate",
            Some(crate_value),
            pointer_index,
            "invalid-option-value",
        ));
    }
    let toolchain_value = authored.get("toolchain").expect("required option checked");
    if toolchain_value.is_empty()
        || !item
            .options
            .backend_options
            .get("toolchain")
            .is_some_and(|path| std::path::Path::new(path).is_absolute())
    {
        return Some(prove_option_record(
            index,
            backend,
            "toolchain",
            Some(toolchain_value),
            pointer_index,
            "invalid-option-value",
        ));
    }
    if backend == "kani"
        && authored.get("unwind").is_some_and(|value| {
            canonical_u64(value).is_none_or(|value| !(1..=1024).contains(&value))
        })
    {
        return Some(prove_option_record(
            index,
            backend,
            "unwind",
            authored.get("unwind"),
            pointer_index,
            "invalid-option-value",
        ));
    }
    for (option, maximum, minimum) in [
        ("memory_bytes", 17_179_869_184_u64, 1_u64),
        ("wall_clock_ms", 9_007_199_254_740_991_u64, 0_u64),
    ] {
        if authored.get(option).is_some_and(|value| {
            canonical_u64(value).is_none_or(|value| value < minimum || value > maximum)
        }) {
            return Some(prove_option_record(
                index,
                backend,
                option,
                authored.get(option),
                pointer_index,
                "invalid-option-value",
            ));
        }
    }
    item.options
        .backend_options
        .entry("memory_bytes".to_owned())
        .or_insert_with(|| "17179869184".to_owned());
    item.options
        .backend_options
        .entry("wall_clock_ms".to_owned())
        .or_insert_with(|| "1800000".to_owned());
    None
}

fn prove_option_record(
    index: RequestIndex,
    backend: &str,
    option: &str,
    value: Option<&String>,
    pointer_index: usize,
    cause: &'static str,
) -> TerminalRecord {
    let mut detail = Map::new();
    detail.insert("request_index".to_owned(), json!(index.get()));
    detail.insert("backend".to_owned(), json!(backend));
    detail.insert("option".to_owned(), json!(option));
    detail.insert("member".to_owned(), json!(option));
    detail.insert("value".to_owned(), json!(value));
    detail.insert(
        "pointer".to_owned(),
        json!(format!(
            "/request/items/{pointer_index}/options/{}",
            json_pointer_escape(option)
        )),
    );
    let catalog = if cause == "missing-member" {
        "invalid_runtime_input"
    } else {
        "invalid_capability"
    };
    TerminalRecord::disposition_invalid_request(index, CatalogCode::new(catalog, cause), detail)
}

#[implements("FSpec-FR-833-AC-23")]
fn cargo_library_target(manifest: &std::path::Path) -> bool {
    if manifest.file_name().and_then(|name| name.to_str()) != Some("Cargo.toml") {
        return false;
    }
    let Ok(contents) = std::fs::read_to_string(manifest) else {
        return false;
    };
    let Ok(document) = contents.parse::<toml::Value>() else {
        return false;
    };
    let Some(package) = document.get("package").and_then(toml::Value::as_table) else {
        return false;
    };
    if !package
        .get("name")
        .and_then(toml::Value::as_str)
        .is_some_and(|name| !name.is_empty())
    {
        return false;
    }
    let autolib = match package.get("autolib") {
        None | Some(toml::Value::Boolean(true)) => true,
        Some(toml::Value::Boolean(false)) => false,
        Some(_) => return false,
    };
    let target = match document.get("lib") {
        Some(toml::Value::Table(library)) => match library.get("path") {
            None => "src/lib.rs",
            Some(toml::Value::String(path)) => path,
            Some(_) => return false,
        },
        Some(_) => return false,
        None if autolib => "src/lib.rs",
        None => return false,
    };
    manifest
        .parent()
        .is_some_and(|directory| directory.join(target).is_file())
}

/// Resolve a selected backend path only after its descriptor is known.
fn resolve_prove_path(value: &str, request_dir: &std::path::Path) -> Option<std::path::PathBuf> {
    let supplied = std::path::Path::new(value);
    let path = if supplied.is_absolute() {
        supplied.to_path_buf()
    } else {
        request_dir.join(supplied)
    };
    if let Ok(canonical) = path.canonicalize() {
        return Some(canonical);
    }
    let path = if path.is_absolute() {
        path
    } else {
        std::env::current_dir().ok()?.join(path)
    };
    let mut resolved = std::path::PathBuf::new();
    for component in path.components() {
        match component {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                resolved.pop();
            }
            component => resolved.push(component.as_os_str()),
        }
    }
    Some(resolved)
}

#[implements("FSpec-FR-833-AC-26", "FSpec-FR-833-AC-29")]
fn canonical_u64(value: &str) -> Option<u64> {
    if value.is_empty() || (value.len() > 1 && value.starts_with('0')) {
        return None;
    }
    if !value.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    value.parse().ok()
}

fn json_pointer_escape(segment: &str) -> String {
    segment.replace('~', "~0").replace('/', "~1")
}

/// FR-634: the request kind of a simulation item.
pub const SIMULATION_KIND: &str = "simulation";

/// FR-630: the request kind of a refinement item.
const REFINEMENT_KIND: &str = "refinement";

/// The checked declarations by their declared qualified name.
fn declarations(package: &CheckedPackage) -> BTreeMap<String, filament_exact::NodeKey> {
    let graph = package.checker_record();
    let mut names: BTreeMap<String, filament_exact::NodeKey> = declared_nodes(package).collect();
    names.extend(graph.checked().hyper_clauses().iter().filter_map(|clause| {
        Some((
            clause.name().to_owned(),
            clause.occurrence()?.node().clone(),
        ))
    }));
    names.extend(
        graph
            .checked()
            .temporal_clauses()
            .iter()
            .map(|clause| (clause.clause().name().to_owned(), clause.identity().clone())),
    );
    // FR-750: a checked hybrid claim is a claim by its declared name.
    names.extend(
        graph
            .hybrid_claim_sites()
            .iter()
            .map(|site| (site.name.clone(), site.identity.clone())),
    );
    // FR-625, FR-489: every state clause is a claim by its declared name,
    // including the pre/post clauses selected as operation-contract items.
    names.extend(
        graph
            .checked()
            .state_clauses()
            .iter()
            .filter(|clause| clause.is_invariant() || clause.operation().is_some())
            .map(|clause| (clause.name().to_owned(), clause.identity().clone())),
    );
    names.extend(
        graph
            .finite_hyper_clauses()
            .iter()
            .filter_map(|clause| Some((clause.name().to_owned(), clause.identity()?.clone()))),
    );
    names.extend(
        graph
            .checked()
            .state_graph_claims()
            .iter()
            .filter_map(|claim| {
                Some((claim.name().to_owned(), claim.occurrence()?.node().clone()))
            }),
    );
    names.extend(
        graph
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .filter_map(|claim| {
                Some((claim.name().to_owned(), claim.occurrence()?.node().clone()))
            }),
    );
    // FR-1044: a component composition is named by its declared name.
    names.extend(
        graph
            .compositions()
            .iter()
            .map(|composition| (composition.name().to_owned(), composition.node().clone())),
    );
    // FR-630: a refinement is named by its declared name and keyed at the
    // node of its requirement record (FR-144).
    names.extend(
        graph
            .checked()
            .refinements()
            .iter()
            .zip(graph.refinement_facts())
            .filter_map(|(refinement, facts)| {
                Some((
                    refinement.name().to_owned(),
                    facts.requirement_occurrence()?.node().clone(),
                ))
            }),
    );
    names
}

/// Whether the claim at `occurrence` is a state-graph claim (FR-165).
pub(super) fn is_state_graph(package: &CheckedPackage, occurrence: &OccurrenceKey) -> bool {
    package
        .checked()
        .state_graph_claims()
        .iter()
        .any(|claim| claim.occurrence() == Some(occurrence))
}

/// The semantic graph's declaring nodes by qualified name.
fn declared_nodes(
    package: &CheckedPackage,
) -> impl Iterator<Item = (String, filament_exact::NodeKey)> + '_ {
    package
        .checker_record()
        .semantic_graph()
        .nodes()
        .filter_map(|node| {
            node.declaration().map(|name| {
                let name = name
                    .iter()
                    .map(|segment| segment.as_str())
                    .collect::<Vec<_>>()
                    .join("::");
                (name, node.key())
            })
        })
}

/// The declared name of the declaration `node`, when it declares one.
fn declared_name(package: &CheckedPackage, node: &filament_exact::NodeKey) -> Option<String> {
    declarations(package)
        .into_iter()
        .find(|(_, key)| key == node)
        .map(|(name, _)| name)
}

/// The occurrence a claim item over the declaration `node` names: the
/// occurrence of its requirement record; for a `Boolean` function, the
/// Boolean value clause its body is (FSpec FR-290, FR-484 "Forms"), at its
/// `claim` or `declaration` occurrence; else its first checked occurrence.
#[implements("FSpec-FR-347-AC-2")]
fn claim_occurrence(
    package: &CheckedPackage,
    records: &[fsl_route::request::RequirementItem],
    node: &filament_exact::NodeKey,
    name: Option<&str>,
    exec: &EvalContext<'_>,
) -> Result<Option<OccurrenceKey>, filament_exact::Stop> {
    let graph = package.checker_record();
    if let Some(clause) = graph.checked().state_clauses().iter().find(|clause| {
        clause.identity() == node
            && clause.operation().is_some()
            && name.is_none_or(|name| clause.name() == name)
    }) {
        return Ok(Some(OccurrenceKey::new(
            clause.identity().clone(),
            clause.claim().clone(),
        )));
    }
    if let Some(record) = records.iter().find(|record| record.node() == node) {
        return Ok(Some(record.occurrence().clone()));
    }
    if let Some(occurrence) = graph
        .checked()
        .hyper_clauses()
        .iter()
        .filter_map(|clause| clause.occurrence())
        .find(|occurrence| occurrence.node() == node)
    {
        return Ok(Some(occurrence.clone()));
    }
    if let Some(clause) = graph
        .checked()
        .temporal_clauses()
        .iter()
        .find(|clause| clause.identity() == node)
    {
        return Ok(Some(OccurrenceKey::new(
            clause.identity().clone(),
            clause.claim().clone(),
        )));
    }
    if let Some(site) = graph
        .hybrid_claim_sites()
        .iter()
        .find(|site| &site.identity == node)
    {
        return Ok(Some(OccurrenceKey::new(
            site.identity.clone(),
            site.claim.clone(),
        )));
    }
    if let Some(clause) = graph.checked().state_clauses().iter().find(|clause| {
        clause.identity() == node && (clause.is_invariant() || clause.operation().is_some())
    }) {
        return Ok(Some(OccurrenceKey::new(
            clause.identity().clone(),
            clause.claim().clone(),
        )));
    }
    if let Some(clause) = graph
        .finite_hyper_clauses()
        .iter()
        .find(|clause| clause.identity() == Some(node))
    {
        return Ok(clause.occurrence().cloned());
    }
    if let Some(clause) =
        induction::value_clause_occurrence(package, node, exec.bounds(), exec.builder())?
    {
        return Ok(Some(clause));
    }
    Ok(graph
        .occurrences(exec.bounds(), exec.builder())?
        .find(|(key, _, _)| key == node)
        .map(|(key, origin, _)| OccurrenceKey::new(key, origin)))
}

/// The extent of the Boolean value clause `claim` that the function `name`
/// (declared at `node`) is: the domains of its parameters, the arguments
/// the clause ranges over (FSpec FR-290, FR-484). A claim that is not that
/// clause, or whose parameter types do not classify, is `bounded`, and its
/// item is refused by the checker that selects it.
fn value_clause_extent(
    package: &CheckedPackage,
    name: &str,
    node: &filament_exact::NodeKey,
    claim: &OccurrenceKey,
    exec: &EvalContext<'_>,
) -> Result<ExtentClassification, filament_exact::Stop> {
    Ok(
        value_clause_claim_extent(package, name, node, claim, exec.bounds(), exec.builder())?
            .map_or(ExtentClassification::Bounded, |extent| {
                ExtentClassification::of(&extent)
            }),
    )
}

/// The extent classification of a hyper item, read from the checked
/// requirement record of the clause (ADR-023 section 3, ADR-014 A-3: a clause
/// over `behaviours` is `temporal-satisfaction` with an `Unbounded` extent
/// whose domain is its infinite trace). Both the source and package routes
/// classify this one fact.
pub(super) fn requirements_extent_classification(
    requirements: &fsl_semantics::family::Requirements,
) -> ExtentClassification {
    ExtentClassification::of(requirements.extent())
}

/// The extent of the hyper clause assembled at `claim`, from the clause's own
/// checked requirements. `Ok(None)` when `claim` is no hyper clause; `Err`
/// when the clause's requirement record does not read (an internal fault, as
/// the package route treats it).
fn hyper_clause_extent(
    package: &CheckedPackage,
    claim: &OccurrenceKey,
) -> Result<Option<ExtentClassification>, ()> {
    let Some(clause) = package
        .checked()
        .hyper_clauses()
        .iter()
        .find(|clause| clause.occurrence() == Some(claim))
    else {
        return Ok(None);
    };
    let facts = package
        .checker_record()
        .hyper_clause_facts_of(clause)
        .ok_or(())?;
    let metadata = fsl_semantics::source::hyper_clause_metadata(clause, facts, claim.node());
    metadata
        .requirements()
        .as_ref()
        .map(|requirements| Some(requirements_extent_classification(requirements)))
        .map_err(|_| ())
}

/// The domains of the Boolean value clause `claim` that the function `name`
/// (declared at `node`) is, as [`value_clause_extent`] classifies them;
/// `None` when `claim` is not that clause or its parameter types do not
/// classify. A stop of the classification under `exec` is returned as the
/// stop it is.
fn value_clause_claim_extent(
    package: &CheckedPackage,
    name: &str,
    node: &filament_exact::NodeKey,
    claim: &OccurrenceKey,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<fsl_semantics::family::ClaimExtent>, filament_exact::Stop> {
    let graph = package.checker_record();
    let declaration = graph.semantic_graph().node(node.clone());
    let is_clause = declaration
        .as_ref()
        .and_then(|declaration| declaration.function_body())
        .is_some_and(|body| body == *claim.node());
    let (Some(callable), Some(parameters), true) = (
        graph.checked().functions().callable(name),
        declaration.and_then(|declaration| declaration.function_parameters()),
        is_clause,
    ) else {
        return Ok(None);
    };
    let roots: Vec<(filament_exact::NodeKey, &filament_exact::ValueType)> = parameters
        .into_iter()
        .zip(
            callable
                .parameters()
                .iter()
                .map(|(_, value_type)| value_type),
        )
        .collect();
    match fsl_semantics::family::requirements::classify_extent(
        &roots,
        graph.scope().types(),
        u64::MAX,
        bounds,
        storage,
    ) {
        Ok(extent) => Ok(Some(extent)),
        Err(fsl_semantics::family::requirements::ClassifyFailure::Stopped(stop)) => Err(stop),
        Err(_) => Ok(None),
    }
}

/// The extent of the Boolean value clause at `claim`, found through the
/// declared function whose body it is (FSpec FR-290, FR-484 "Forms");
/// `None` when no declared function's body is `claim`'s node or its
/// parameter types do not classify. A stop of the classification under
/// `exec` is returned as the stop it is.
#[implements("FSpec-FR-347-AC-2")]
pub(crate) fn boolean_value_clause_extent(
    package: &CheckedPackage,
    claim: &OccurrenceKey,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<fsl_semantics::family::ClaimExtent>, filament_exact::Stop> {
    let graph = package.checker_record();
    if let Some(owner) = induction::clause_owner(package, claim) {
        let Some(function) = graph.checked().functions().callable(owner) else {
            return Ok(None);
        };
        return value_clause_claim_extent(
            package,
            owner,
            function.identity(),
            claim,
            bounds,
            storage,
        );
    }
    for (name, node) in declarations(package) {
        let body = graph
            .semantic_graph()
            .node(node.clone())
            .and_then(|declaration| declaration.function_body());
        if body.as_ref() == Some(claim.node()) {
            if let Some(extent) =
                value_clause_claim_extent(package, &name, &node, claim, bounds, storage)?
            {
                return Ok(Some(extent));
            }
        }
    }
    Ok(None)
}

/// Resolve `selections` (FR-620 "Resolving items") over `package`, the
/// request's default `subject` and the caller's `registry`; `None`
/// selections are FR-620's default items: one per checked claim and kind,
/// then each model subject's derived items, the claims ordered by `units`,
/// the request's source units in request order (the program, then each
/// library as listed). Each result is either an item to negotiate and run
/// or an item already settled.
#[implements("FR-940-AC-54", "FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
pub fn resolve_items(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    selections: Option<&[ItemSelection]>,
    registry: &Registry,
    units: &[RawSourceRef],
    binding: &SubjectBinding<'_>,
    limits: &AnalyzeLimits,
    exec: &mut EvalContext<'_>,
) -> Vec<ResolvedItem> {
    resolve_items_with_protocol_ordinals(
        ItemResolutionSubject { package, subject },
        selections,
        registry,
        units,
        binding,
        limits,
        &BTreeMap::new(),
        exec,
    )
}

/// The checked package and original default subject used to resolve request items.
pub struct ItemResolutionSubject<'package, 'subject> {
    /// The original checked package whose claims are selected.
    pub package: &'package CheckedPackage,
    /// The caller's original default subject selection.
    pub subject: &'subject SubjectSelection,
}

/// Resolve items while retaining physical protocol control ordinals from the
/// emitted package used by a source-fallback route. The identities resolution
/// builds are retained under `exec`; a stop there resolves the item as
/// stopped.
#[implements("FR-940-AC-54", "FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
#[implements("FSpec-FR-521-AC-2")]
#[allow(clippy::too_many_arguments)]
pub fn resolve_items_with_protocol_ordinals(
    resolution: ItemResolutionSubject<'_, '_>,
    selections: Option<&[ItemSelection]>,
    registry: &Registry,
    units: &[RawSourceRef],
    binding: &SubjectBinding<'_>,
    limits: &AnalyzeLimits,
    protocol_ordinals: &BTreeMap<filament_exact::NodeKey, Option<u64>>,
    exec: &mut EvalContext<'_>,
) -> Vec<ResolvedItem> {
    let ItemResolutionSubject { package, subject } = resolution;
    match selections {
        Some(selections) => {
            let mut compositions = composition_item::Context {
                package,
                subject,
                registry,
                binding,
                limits,
                exec,
            };
            let mut resolved = Vec::with_capacity(selections.len());
            let mut premises = Vec::new();
            for selection in selections {
                let index = RequestIndex::new(resolved.len());
                let on_each = selection.claim.as_deref().and_then(|name| {
                    package.checked().protocol(name).map(|protocol| {
                        matches!(
                            protocol.obligations().activation(),
                            filament_checked::model::protocol::CheckedActivation::OnEach { .. }
                        )
                    })
                });
                if let Some(refusal) = selection.recording_refusal(index, on_each, |name| {
                    resolve_item::temporal_declaration(package, name)
                }) {
                    resolved.push(refusal);
                    continue;
                }
                match refinement_operation_contract_occurrences(package, selection, exec) {
                    Ok(Some(occurrences)) => {
                        for occurrence in occurrences {
                            let index = RequestIndex::new(resolved.len());
                            resolved.push(resolve_one_at_occurrence_with_protocol_ordinals(
                                ItemResolutionSubject { package, subject },
                                index,
                                selection,
                                registry,
                                binding,
                                Some(occurrence),
                                protocol_ordinals,
                                exec,
                            ));
                        }
                        continue;
                    }
                    Ok(None) => {}
                    Err(stop) => {
                        resolved.push(ResolvedItem::SelectionStopped(stop.into(), None));
                        continue;
                    }
                }
                let index = RequestIndex::new(resolved.len());
                match composition_item::resolve(&compositions, index, selection) {
                    Some(selected) => {
                        resolved.push(selected.item);
                        premises.push((index, selected.premises));
                    }
                    None => resolved.push(resolve_one_at_occurrence_with_protocol_ordinals(
                        ItemResolutionSubject { package, subject },
                        index,
                        selection,
                        registry,
                        binding,
                        None,
                        protocol_ordinals,
                        exec,
                    )),
                }
            }
            // FR-1044: the premise items follow the caller's items.
            let first = resolved.len();
            let derived = match composition_item::premise_items(
                &mut compositions,
                premises,
                &mut resolved,
                first,
            ) {
                Ok(derived) => derived,
                Err(never) => match never {},
            };
            resolved.extend(derived);
            append_hyper_subject_items(package, subject, registry, &mut resolved, exec);
            resolved
        }
        None => default_items(
            package,
            subject,
            registry,
            units,
            binding,
            limits,
            protocol_ordinals,
            exec,
        ),
    }
}

/// The occurrence keys a named refinement's `operation-contract` selection
/// requests: generated simulation occurrences when proof-eligible, otherwise
/// its declaration occurrence for the typed not-proof-eligible result.
#[implements("FR-940-AC-54")]
#[implements("FR-940-AC-55")]
fn refinement_operation_contract_occurrences(
    package: &CheckedPackage,
    selection: &ItemSelection,
    exec: &EvalContext<'_>,
) -> Result<Option<Vec<OccurrenceKey>>, filament_exact::Stop> {
    if selection.kind.as_deref() != Some(capability_wire(Capability::OperationContract)) {
        return Ok(None);
    }
    let Some(name) = selection.claim.as_deref() else {
        return Ok(None);
    };
    let declarations = declarations(package);
    let Some(node) = declarations.get(name) else {
        return Ok(None);
    };
    let graph = package.checker_record();
    let Some((refinement, facts)) = graph
        .checked()
        .refinements()
        .iter()
        .zip(graph.refinement_facts())
        .find(|(_, facts)| {
            facts
                .requirement_occurrence()
                .is_some_and(|occurrence| occurrence.node() == node)
        })
    else {
        return Ok(None);
    };
    if facts.proof_eligible() {
        operation_contract_simulation_occurrences(
            node,
            &fsl_replay::SourceRefinement::new(refinement, facts),
            exec,
        )
        .map(Some)
    } else {
        Ok(facts
            .requirement_occurrence()
            .cloned()
            .map(|occurrence| vec![occurrence]))
    }
}

/// The exact generated operation-contract occurrences owned by a refinement,
/// in ordinal order, shared by source and admitted-package selection.
#[implements("FR-940-AC-54")]
fn operation_contract_simulation_occurrences(
    owner: &filament_exact::NodeKey,
    refinement: &dyn fsl_replay::RefinementRead,
    exec: &EvalContext<'_>,
) -> Result<Vec<OccurrenceKey>, filament_exact::Stop> {
    generated_operation_contract_occurrences(
        owner,
        (0..=refinement.steps().count()).filter_map(|ordinal| u64::try_from(ordinal).ok()),
        exec,
    )
}

/// The admitted occurrence keys selected for one named refinement's
/// operation-contract item. Proof-eligible refinements return their generated
/// simulation occurrences; a typed refinement with no generated occurrences
/// returns its admitted declaration occurrence.
#[implements("FR-940-AC-54")]
#[implements("FR-940-AC-55")]
#[implements("FR-940-AC-57")]
fn package_operation_contract_simulation_occurrences(
    package: &fsl_package::BarePackage<'_>,
    declaration: &fsl_package::CheckedNodeId,
    exec: &EvalContext<'_>,
) -> Result<Option<Vec<OccurrenceKey>>, AnalyzeDocumentError> {
    let stop_of = |stop| stopped(exec, stop);
    let Some(owner) = package
        .node_key(declaration, exec.bounds(), exec.builder())
        .map_err(stop_of)?
    else {
        return Ok(None);
    };
    let Some(checked_node) = package
        .package()
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.node_id == *declaration)
    else {
        return Ok(None);
    };
    let Some(declaration_occurrence) = checked_node.occurrences.iter().find(|occurrence| {
        occurrence.role == filament_contract_model::CheckedOccurrenceRole::Declaration
    }) else {
        return Ok(None);
    };
    let declaration_ordinal = declaration_occurrence.ordinal;
    if !matches!(
        package.package().term(declaration),
        Some(filament_contract_model::CheckedTerm::Refinement { .. })
    ) {
        return Ok(None);
    }
    let generated: Vec<_> = checked_node
        .occurrences
        .iter()
        .filter(|occurrence| {
            occurrence.role == filament_contract_model::CheckedOccurrenceRole::Generated
        })
        .map(|occurrence| occurrence.ordinal)
        .collect();
    if generated.is_empty() {
        let declared =
            occurrence_key(owner, "declaration", declaration_ordinal, exec).map_err(stop_of)?;
        return Ok(Some(vec![declared]));
    }
    let Some(filament_contract_model::CheckedTerm::Refinement { steps, .. }) =
        package.package().term(declaration)
    else {
        return Ok(None);
    };
    let expected: Vec<_> = (0..=steps.len())
        .filter_map(|ordinal| u64::try_from(ordinal).ok())
        .collect();
    if generated != expected {
        return Ok(None);
    }
    generated_operation_contract_occurrences(&owner, generated, exec)
        .map(Some)
        .map_err(stop_of)
}

#[implements("FR-940-AC-54")]
fn generated_operation_contract_occurrences(
    owner: &filament_exact::NodeKey,
    ordinals: impl IntoIterator<Item = u64>,
    exec: &EvalContext<'_>,
) -> Result<Vec<OccurrenceKey>, filament_exact::Stop> {
    let mut generated = ordinals
        .into_iter()
        .map(|ordinal| occurrence_key(owner.clone(), "generated", ordinal, exec))
        .collect::<Result<Vec<_>, _>>()?;
    generated.sort_by_key(|occurrence| occurrence.origin().ordinal());
    Ok(generated)
}

mod composition_item;
mod composition_native;
mod held_identity;
mod package_run;
pub(crate) use package_run::PackageSimulationInput;
pub(crate) use package_run::{settle_plan_step, PlanStep};
#[cfg(feature = "test-support")]
pub use package_run::{simulation_extents, SimulationExtentsError};
mod quire_assignment;
pub(crate) use quire_assignment::QuireAssignmentError;
pub(crate) mod package_value;
pub use package_value::{clause_target, not_a_form, package_value_claim, ClauseTarget, ValueClaim};

pub use composition_item::{ComponentOwner, CompositionClaim};
pub use held_identity::HeldIdentityError;

pub use package_run::{
    admitted_analysis_read, settle_package_call, settle_package_call_with_checkpoint,
    settle_package_run, settle_prove_package_run, with_admitted_package_analyze,
    with_admitted_package_and_checkpoint, with_admitted_package_protocol_monitor,
    with_admitted_package_prove, AdmittedProtocolMonitor, PackageRun, PackageRunError,
    PendingFamily, PendingPackageFamily, PendingPackageItem,
};

/// One requirement item of a run call (FR-395 "Item of the call") with the
/// backend and options the run names for it (FR-960).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallItem {
    /// The item's record occurrence: its FSpec FR-331 claim.
    pub claim: OccurrenceKey,
    /// The item's FR-395 request index.
    pub request_index: RequestIndex,
    /// The backend the run names for the item, when it names one.
    pub backend: Option<BackendId>,
    /// The named backend's options (FSpec FR-196).
    pub options: BTreeMap<String, String>,
}

/// Resolve the requirement items of a call of `function` (FR-960, FR-961
/// step 4): each item's candidates are FR-075's for its named backend, an
/// unnamed item's narrowed by FR-962's tie rule, and its request item
/// carries the named backend and its options. An option the named
/// backend's manifest does not publish settles the item
/// `invalid_capability`/`unknown-option` (FR-967). A named backend the
/// registry does not hold keeps FR-075's unknown-backend marker, which
/// negotiation settles, and its options are not checked.
pub fn resolve_call_items(
    package: &CheckedPackage,
    function: &str,
    items: &[CallItem],
    registry: &Registry,
    exec: &mut EvalContext<'_>,
) -> Vec<ResolvedItem> {
    items
        .iter()
        .map(|call_item| resolve_call_item(package, function, call_item, registry, exec))
        .collect()
}

fn resolve_call_item(
    package: &CheckedPackage,
    function: &str,
    call_item: &CallItem,
    registry: &Registry,
    exec: &EvalContext<'_>,
) -> ResolvedItem {
    let index = call_item.request_index;
    let named = call_item.backend.as_ref();
    if let Some(refused) = unknown_option(
        index,
        Some(function),
        registry,
        named,
        &call_item.options,
        None,
    ) {
        return refused;
    }
    let Some(record) = requirement_items(package, registry, named)
        .into_iter()
        .find(|record| record.occurrence() == &call_item.claim)
    else {
        return ResolvedItem::Settled {
            claim_name: Some(function.to_owned()),
            scoped: false,
            record: Box::new(TerminalRecord::disposition_failed(
                index,
                filament_semantic_value::catalog::InternalFault::new(
                    "run-requirements",
                    "call-item-is-a-record",
                )
                .catalog_code(),
            )),
        };
    };
    let kind = record.kind();
    let candidates = match crate::tie_rule::resolve_tie(
        package,
        &call_item.claim,
        kind,
        named,
        false,
        record.candidates().clone(),
        exec.route(),
    ) {
        Ok(candidates) => candidates,
        Err(stop) => return ResolvedItem::SelectionStopped(stop.into(), None),
    };
    let item = ClaimItem {
        request_index: index,
        claim: call_item.claim.clone(),
        kind,
        extent: record.extent(),
        backend: call_item.backend.clone(),
        candidates: candidate_list(&candidates),
        options: ItemOptions {
            required: true,
            max_cases: None,
            max_check_work: None,
            max_states: None,
            max_transitions: None,
            trace: None,
            traces: None,
            recording: None,
            assessed_root: None,
            assessed_root_draft: None,
            execution_instance: None,
            workflow_bindings: None,
            population: None,
            assessment: None,
            backend_options: call_item.options.clone(),
            protocol_analysis: None,
            prove_authored_options: None,
            prove_pointer_index: None,
        },
        form: None,
    };
    ResolvedItem::Claim(Box::new(ResolvedClaim {
        item,
        claim_name: function.to_owned(),
        candidates,
        subject: SubjectSelection::default(),
        unrouted: false,
    }))
}

fn requirement_items(
    package: &CheckedPackage,
    registry: &Registry,
    named: Option<&BackendId>,
) -> Vec<fsl_route::request::RequirementItem> {
    fsl_route::request::items_from_requirements(
        package.checker_record().requirements(),
        registry,
        named,
    )
}

#[implements(
    "FR-940-AC-10",
    "FR-173-AC-3",
    "FR-896-AC-8",
    "FR-896-AC-9",
    "FR-896-AC-10"
)]
fn resolve_one(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    index: RequestIndex,
    selection: &ItemSelection,
    registry: &Registry,
    binding: &SubjectBinding<'_>,
    exec: &EvalContext<'_>,
) -> ResolvedItem {
    resolve_one_at_occurrence(
        package, subject, index, selection, registry, binding, None, exec,
    )
}

/// The state-graph claim `name`, when its claim is a use of `node`.
fn named_state_graph<'p>(
    package: &'p CheckedPackage,
    name: &str,
    node: &filament_exact::NodeKey,
) -> Option<&'p filament_checked::model::state_graph::CheckedStateGraphClaim> {
    package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == name)
        .filter(|claim| claim.occurrence().is_some_and(|found| found.node() == node))
}

/// The checked protocol whose clause node is `node`.
fn protocol_of_clause<'p>(
    package: &'p CheckedPackage,
    node: &filament_exact::NodeKey,
) -> Option<&'p filament_checked::model::protocol::CheckedProtocol> {
    let checked = package.checked();
    checked.protocols().iter().find(|protocol| {
        checked
            .protocol_node_keys(protocol.name())
            .and_then(|keys| keys.clause())
            == Some(node)
    })
}

/// FR-623: admit the item's pending `reductions` over what the unit declares,
/// so the item runs under FSpec FR-382's wire form and its echo states it. A
/// subject the binding refuses is left for the run to refuse.
/// A stop of the subject admission under `exec` is the outer error.
fn admit_reductions<'a>(
    input: &fsl_eval::simulation::model::ModelCheckInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: &AnalyzeLimits,
    item: &mut ClaimItem,
    exec: &mut EvalContext<'_>,
) -> Result<Result<(), super::reduction_item::ReductionIssue>, AnalyzeDocumentError> {
    let Some(ItemForm::Temporal(form)) = &mut item.form else {
        return Ok(Ok(()));
    };
    let Some(selection) = form.pending_reductions.take() else {
        return Ok(Ok(()));
    };
    let simulation = super::request::simulation(input, binding, limits);
    let system = match fsl_eval::simulation::model::ModelSystem::new(simulation, exec) {
        Ok(system) => system,
        Err(
            failure @ (fsl_semantics::model::observation::AdmissionFailure::Stopped(_)
            | fsl_semantics::model::observation::AdmissionFailure::Recorded(_)),
        ) => return Err(binding_failure(exec, failure)),
        Err(_) => {
            form.pending_reductions = Some(selection);
            return Ok(Ok(()));
        }
    };
    Ok(admit_reductions_over(form, selection, &system, binding))
}

/// Admit `selection` over the admitted `system` into `form`.
fn admit_reductions_over(
    form: &mut super::request::TemporalItem,
    selection: Value,
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    binding: &SubjectBinding<'_>,
) -> Result<(), super::reduction_item::ReductionIssue> {
    form.reductions = super::reduction_item::admit(&selection, system, &binding.universes)?;
    form.constraint_node_key = form
        .reductions
        .constraint
        .as_deref()
        .and_then(|name| system.constraint_node(name));
    if form.reductions.constraint.is_some() && form.constraint_node_key.is_none() {
        return Err(super::reduction_item::ReductionIssue::Malformed(
            "the admitted state constraint has no checked node key".to_owned(),
        ));
    }
    Ok(())
}

/// FR-626: a derived item (`deadlock-freedom`, `time-lock-freedom` or
/// `race-freedom`) named by the model alias of its subject, which is the
/// declaration the derived item anchors at (FSpec FR-368 "Claim and
/// anchor"). `None` when the item is no derived item or `name` is no model
/// alias, so the caller settles `unknown-claim`; an alias whose subject
/// derives no such item (a time-lock item over an untimed subject, a
/// deadlock item under `terminal any`) settles `inapplicable-kind`.
fn resolve_derived(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    index: RequestIndex,
    selection: &ItemSelection,
    registry: &Registry,
    binding: &SubjectBinding<'_>,
    name: &str,
    exec: &EvalContext<'_>,
) -> Option<ResolvedItem> {
    let temporal = selection.temporal.as_ref()?;
    let kind = temporal.item_kind?.kind();
    if matches!(kind, ItemKind::Formula | ItemKind::Refinement) {
        return None;
    }
    let graph = package.checker_record();
    let identity = graph.checked().model_package_identity(name)?;
    let root = graph
        .model_roots()
        .find(|(selected, _)| selected.identity == identity)
        .map(|(_, root)| root)?;
    if temporal.max_depth.is_some() {
        // FSpec FR-368-AC-20: a derived item carries no `max_depth`.
        let mut detail = Map::new();
        detail.insert("member".to_owned(), json!("temporal.max_depth"));
        return Some(ResolvedItem::Settled {
            claim_name: Some(name.to_owned()),
            scoped: false,
            record: Box::new(TerminalRecord::disposition_invalid_request(
                index,
                CatalogCode::new("invalid_runtime_input", "invalid-value"),
                detail,
            )),
        });
    }
    let reads = read_identities(package, binding);
    if let Some(refusal) = named_model_anchor_refusal(index, name, identity, reads.iter().copied())
    {
        return Some(refusal);
    }
    let derived = derived_items_for_selections(package, subject, registry, &[], 0, &reads, exec)
        .into_iter()
        .find_map(|resolved| match resolved {
            ResolvedItem::Claim(claim)
                if claim.item.claim.node() == &root
                    && matches!(
                        &claim.item.form,
                        Some(ItemForm::Temporal(form)) if form.item_kind == kind
                    ) =>
            {
                Some(claim)
            }
            ResolvedItem::SelectionStopped(..)
            | ResolvedItem::Claim(_)
            | ResolvedItem::Composition(_)
            | ResolvedItem::Settled { .. }
            | ResolvedItem::SettledClaim { .. }
            | ResolvedItem::Simulation(_) => None,
        });
    let Some(mut claim) = derived else {
        return Some(invalid_kind(index, Some(name), "inapplicable-kind"));
    };
    let own_subject = temporal
        .subject
        .clone()
        .map_or_else(|| subject.clone(), |own| own.completed_by(subject));
    claim.item.request_index = index;
    let named = selection.backend.as_deref().map(BackendId::new);
    let backend_options = selection.backend_options();
    if let Some(refused) = unknown_option(
        index,
        Some(name),
        registry,
        named.as_ref(),
        selection.options.as_ref().unwrap_or(&backend_options),
        selection.prove_pointer_index,
    ) {
        return Some(refused);
    }
    claim.candidates = registry.restrict_to_timing(
        registry.candidates(claim.item.kind, named.as_ref()),
        timed_over(package, &reads),
    );
    claim.item.candidates = candidate_list(&claim.candidates);
    claim.item.backend = named;
    claim.item.options = ItemOptions {
        required: selection.required.unwrap_or(true),
        max_cases: None,
        max_check_work: None,
        max_states: None,
        max_transitions: None,
        trace: None,
        traces: None,
        recording: None,
        assessed_root: None,
        assessed_root_draft: None,
        execution_instance: None,
        workflow_bindings: None,
        population: None,
        assessment: None,
        backend_options,
        protocol_analysis: None,
        prove_authored_options: selection.prove_option_context(),
        prove_pointer_index: selection.prove_pointer_index,
    };
    let mut form = temporal_item(package, &claim.item.claim, temporal);
    form.pending_reductions.clone_from(&selection.reductions);
    claim.item.form = Some(ItemForm::Temporal(form));
    claim.claim_name = name.to_owned();
    claim.unrouted = selection.unrouted()
        || reads_no_clocks(timed_over(package, &reads), temporal)
        || !own_subject.same_model(subject);
    claim.subject = own_subject;
    Some(ResolvedItem::Claim(claim))
}

/// The explicit model selection must name the subject's one read identity.
#[implements("FR-124-AC-12", "FSpec-FR-368-AC-22")]
fn named_model_anchor_refusal<'a>(
    index: RequestIndex,
    name: &str,
    identity: &str,
    mut reads: impl Iterator<Item = &'a str>,
) -> Option<ResolvedItem> {
    match (reads.next(), reads.next()) {
        (Some(only), None) if only == identity => None,
        (Some(_), None) => Some(invalid_kind(index, Some(name), "inapplicable-kind")),
        _ => Some(ResolvedItem::Settled {
            claim_name: Some(name.to_owned()),
            scoped: false,
            record: Box::new(TerminalRecord::disposition_unsupported(
                index,
                fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
                Map::new(),
            )),
        }),
    }
}

/// FR-246, FR-633: a `schedulable` or `response` claim named by its declared
/// name. A task-set claim's node is minted beside the semantic graph (FSpec
/// FR-482), so its name resolves through the checked task sets and its
/// record's occurrence, not through [`declarations`]. `None` when `name` is
/// no task-set claim.
fn resolve_schedule_claim(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    index: RequestIndex,
    selection: &ItemSelection,
    registry: &Registry,
    name: &str,
    exec: &EvalContext<'_>,
) -> Option<ResolvedItem> {
    let Some(checked) = package
        .checked()
        .task_sets()
        .claims()
        .iter()
        .find(|checked| checked.name() == name)
    else {
        return None;
    };
    let claim = match fsl_semantics::source::schedule_claim_occurrence(
        checked,
        exec.bounds(),
        exec.builder(),
    ) {
        Ok(Some(claim)) => claim,
        Ok(None) => return None,
        Err(stop) => return Some(ResolvedItem::SelectionStopped(stop.into(), None)),
    };
    if selection
        .kind
        .as_deref()
        .is_some_and(|label| label != capability_wire(Capability::Schedulability))
    {
        return Some(invalid_kind(index, Some(name), "inapplicable-kind"));
    }
    let named = selection.backend.as_deref().map(BackendId::new);
    let backend_options = selection.backend_options();
    if let Some(refused) = unknown_option(
        index,
        Some(name),
        registry,
        named.as_ref(),
        selection.options.as_ref().unwrap_or(&backend_options),
        selection.prove_pointer_index,
    ) {
        return Some(refused);
    }
    let records = requirement_items(package, registry, named.as_ref());
    let candidates = records
        .iter()
        .find(|record| record.occurrence() == &claim)
        .map_or_else(
            || registry.candidates(Capability::Schedulability, named.as_ref()),
            |record| record.candidates().clone(),
        );
    let candidates = match crate::tie_rule::resolve_tie(
        package,
        &claim,
        Capability::Schedulability,
        named.as_ref(),
        false,
        candidates,
        exec.route(),
    ) {
        Ok(candidates) => candidates,
        Err(stop) => return Some(ResolvedItem::SelectionStopped(stop.into(), None)),
    };
    let candidate_backends = candidate_list(&candidates);
    // EN-7's closed-form analysis has no finite bound to request. Other
    // candidate sets retain the bounded classification, including EN-6.
    let extent = if matches!(candidate_backends.as_slice(), [backend]
        if backend.id().as_str() == crate::schedulability::manifest::BACKEND_ID)
    {
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        }
    } else {
        ExtentClassification::Bounded
    };
    Some(ResolvedItem::Claim(Box::new(ResolvedClaim {
        item: ClaimItem {
            request_index: index,
            claim,
            kind: Capability::Schedulability,
            extent,
            backend: named,
            candidates: candidate_backends,
            options: ItemOptions {
                required: selection.required.unwrap_or(true),
                max_cases: None,
                max_check_work: selection
                    .temporal
                    .as_ref()
                    .and_then(|temporal| temporal.limits)
                    .and_then(|limits| limits.max_check_work),
                max_states: selection
                    .temporal
                    .as_ref()
                    .and_then(|temporal| temporal.limits)
                    .and_then(|limits| limits.max_states),
                max_transitions: selection
                    .temporal
                    .as_ref()
                    .and_then(|temporal| temporal.limits)
                    .and_then(|limits| limits.max_transitions),
                trace: None,
                traces: None,
                recording: None,
                assessed_root: None,
                assessed_root_draft: None,
                execution_instance: None,
                workflow_bindings: None,
                population: selection.population.clone(),
                assessment: selection.assessment,
                backend_options,
                protocol_analysis: None,
                prove_authored_options: selection.prove_option_context(),
                prove_pointer_index: selection.prove_pointer_index,
            },
            form: None,
        },
        claim_name: name.to_owned(),
        candidates,
        subject: subject.clone(),
        unrouted: selection.unrouted(),
    })))
}

/// A request member the item cannot read: the item settles `declined`
/// `invalid-input` `invalid_runtime_input`/`invalid-value` naming `member`.
#[implements("FR-636-AC-9")]
fn invalid_value(index: RequestIndex, name: &str, member: &str) -> ResolvedItem {
    let mut detail = Map::new();
    detail.insert("member".to_owned(), json!(member));
    ResolvedItem::Settled {
        claim_name: Some(name.to_owned()),
        scoped: false,
        record: Box::new(
            TerminalRecord::disposition_declined(
                index,
                fsl_replay::ProofRefusalCause::InvalidInput,
                fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                CatalogCode::new("invalid_runtime_input", "invalid-value"),
            )
            .with_diagnostic_detail(detail),
        ),
    }
}

/// A required protocol-analysis request member was absent.
/// The protocol-analysis members admitted identically by both intake routes.
#[implements("FR-636-AC-8")]
#[implements("FR-636-AC-9")]
#[implements("FR-636-AC-10")]
fn protocol_analysis_selection(
    index: RequestIndex,
    name: &str,
    selection: &ItemSelection,
    kind: Capability,
    role: Option<String>,
    exec: &EvalContext<'_>,
) -> Result<ProtocolAnalysisSelection, ResolvedItem> {
    let temporal = selection.temporal.clone().unwrap_or_default();
    let Some(profile) = temporal.profile else {
        return Err(invalid_member(index, name, "temporal.profile"));
    };
    let Some(depth) = temporal.max_depth else {
        return Err(invalid_member(index, name, "temporal.max_depth"));
    };
    let Some(max_depth) = depth.value().filter(|depth| *depth != 0) else {
        return Err(invalid_member_cause(
            index,
            name,
            "temporal.max_depth",
            "invalid-value",
        ));
    };
    if crate::protocol_analysis::Profile::from_wire(&profile).is_none() {
        return Err(invalid_member_cause(
            index,
            name,
            "temporal.profile",
            "invalid-value",
        ));
    }
    if kind == Capability::Realizability && temporal.max_history.is_none() {
        return Err(invalid_member(index, name, "temporal.max_history"));
    }
    if kind == Capability::Realizability
        && temporal
            .max_history
            .is_some_and(|bound| bound.value().is_none_or(|value| value == 0))
    {
        return Err(invalid_member_cause(
            index,
            name,
            "temporal.max_history",
            "invalid-value",
        ));
    }
    if kind == Capability::LocalProjection && temporal.max_history.is_some() {
        return Err(invalid_member_cause(
            index,
            name,
            "temporal.max_history",
            "unknown-member",
        ));
    }
    let Some(root_wire) = selection.assessed_root.as_ref() else {
        return Err(invalid_member(index, name, "assessed_root"));
    };
    let assessed_root_draft =
        fsl_replay::protocol_analysis::read_assessed_root(root_wire, exec.bounds(), exec.builder())
            .map_err(|stop| ResolvedItem::SelectionStopped(stop.into(), None))?
            .map_err(|member| invalid_member_cause(index, name, member.path(), "invalid-value"))?;
    if kind == Capability::LocalProjection && role.is_none() {
        return Err(invalid_member(index, name, "options.role"));
    }
    let mut facts = [None, None];
    for (at, key) in ["role_knowledge", "environment"].into_iter().enumerate() {
        let member = format!("options.{key}");
        let encoded = selection
            .options
            .as_ref()
            .and_then(|options| options.get(key));
        if kind == Capability::LocalProjection {
            if encoded.is_some() {
                return Err(invalid_member_cause(index, name, &member, "unknown-member"));
            }
            continue;
        }
        let encoded = encoded.ok_or_else(|| invalid_member(index, name, &member))?;
        let decoded: Option<Vec<String>> = serde_json::from_str(encoded)
            .map_err(|_| invalid_member_cause(index, name, &member, "invalid-value"))?;
        facts[at] = Some(match decoded {
            None => None,
            Some(values) => {
                let count = values.len();
                let unique: std::collections::BTreeSet<_> = values.into_iter().collect();
                if unique.len() != count {
                    return Err(invalid_member_cause(index, name, &member, "invalid-value"));
                }
                Some(unique)
            }
        });
    }
    for (key, facts) in ["role_knowledge", "environment"].into_iter().zip(&facts) {
        if facts
            .as_ref()
            .and_then(Option::as_ref)
            .is_some_and(|set| !set.is_empty())
        {
            return Err(invalid_value(index, name, &format!("options.{key}")));
        }
    }
    Ok(ProtocolAnalysisSelection {
        profile,
        max_depth,
        max_history: temporal.max_history.and_then(RequestCount::value),
        role,
        assessed_root: selection.assessed_root.clone(),
        assessed_root_draft,
        protocol: None,
        role_knowledge: facts[0].take(),
        environment: facts[1].take(),
    })
}

fn invalid_member(index: RequestIndex, name: &str, member: &str) -> ResolvedItem {
    invalid_member_cause(index, name, member, "missing-member")
}

/// Admit the caller's recording root once, before the item can execute.
#[implements("FR-896-AC-12", "FSpec-FR-331-AC-52", "FSpec-FR-331-AC-53")]
fn recording_assessed_root(
    index: RequestIndex,
    name: &str,
    selection: &ItemSelection,
    kind: Capability,
    exec: &EvalContext<'_>,
) -> Result<Option<fsl_replay::protocol_analysis::AssessedRootDraft>, ResolvedItem> {
    if kind != Capability::GlobalConformance {
        return Ok(None);
    }
    if selection.recording.is_none() {
        return if selection.assessed_root.is_some() {
            Err(invalid_member_cause(
                index,
                name,
                "assessed_root",
                "invalid-value",
            ))
        } else {
            Ok(None)
        };
    }
    let root = selection
        .assessed_root
        .as_ref()
        .ok_or_else(|| invalid_member(index, name, "assessed_root"))?;
    // Presence determines the request refusal; the shared reader below owns
    // all shape, object-tag and structural-identity validation.
    for (parent, value, fields) in [
        ("assessed_root", Some(root), &["observation", "subject"][..]),
        (
            "assessed_root.observation",
            root.get("observation"),
            &["authority", "identity"][..],
        ),
        (
            "assessed_root.subject",
            root.get("subject"),
            &["tag", "universe", "type", "object_identity"][..],
        ),
    ] {
        if let Some(object) = value.and_then(Value::as_object) {
            for field in fields {
                if !object.contains_key(*field) {
                    return Err(invalid_member(index, name, &format!("{parent}.{field}")));
                }
            }
        }
    }
    fsl_replay::protocol_analysis::read_assessed_root(root, exec.bounds(), exec.builder())
        .map_err(|stop| ResolvedItem::SelectionStopped(stop.into(), None))?
        .map(Some)
        .map_err(|member| invalid_member_cause(index, name, member.path(), "invalid-value"))
}

#[implements("FR-636-AC-9", "FR-636-AC-10")]
fn invalid_member_cause(
    index: RequestIndex,
    name: &str,
    member: &str,
    cause: &'static str,
) -> ResolvedItem {
    let mut detail = Map::new();
    detail.insert("member".to_owned(), json!(member));
    ResolvedItem::Settled {
        claim_name: Some(name.to_owned()),
        scoped: false,
        record: Box::new(TerminalRecord::disposition_invalid_request(
            index,
            CatalogCode::new("invalid_runtime_input", cause),
            detail,
        )),
    }
}

/// FSL FR-1033 and FR-730: a protocol freedom or loop-proof item whose
/// `claim` names the scoped control path is decided over that protocol.
/// `None` when the selection names no eligible control.
#[implements(
    "FR-1048-AC-5",
    "FR-1048-AC-6",
    "FSpec-FR-785-AC-3",
    "FSpec-FR-336-AC-20",
    "FSpec-FR-368-AC-14"
)]
fn resolve_protocol_freedom(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    index: RequestIndex,
    selection: &ItemSelection,
    registry: &Registry,
    name: &str,
    protocol_ordinals: &BTreeMap<filament_exact::NodeKey, Option<u64>>,
    exec: &EvalContext<'_>,
) -> Option<ResolvedItem> {
    let temporal = selection.temporal.as_ref()?;
    let kind = temporal.item_kind?.kind();
    let owner = name.split("::").next()?;
    let checked = package.checked().protocol(owner)?;
    let repeat = match kind {
        ItemKind::RaceFreedom => {
            let outermost =
                fsl_eval::simulation::protocol::ResolvedMemory::resolve(checked, &[]).ok()?;
            if !outermost
                .parallels()
                .iter()
                .any(|parallel| parallel.parallel == name)
            {
                return None;
            }
            None
        }
        ItemKind::LoopInvariant | ItemKind::LoopTermination => {
            let (_, path) = name.split_once("::")?;
            let path = path.split("::").collect::<Vec<_>>();
            let mut controls = checked.controls().controls().iter().filter(|control| {
                control
                    .path()
                    .iter()
                    .map(String::as_str)
                    .eq(path.iter().copied())
            });
            let control = controls.next()?;
            if controls.next().is_some() {
                return Some(invalid_value(index, name, "claim"));
            }
            let repeat =
                checked.slots().repeats().iter().find(|repeat| {
                    repeat.node() == control.node() && repeat.loop_proof().is_some()
                })?;
            if kind == ItemKind::LoopTermination && repeat.maximum().is_some() {
                return Some(invalid_kind(index, Some(name), "inapplicable-kind"));
            }
            if temporal.max_depth.is_some() {
                return Some(invalid_value(index, name, "temporal.max_depth"));
            }
            Some((repeat.node(), u64::try_from(control.node().index()).ok()?))
        }
        ItemKind::Formula
        | ItemKind::DeadlockFreedom
        | ItemKind::TimeLockFreedom
        | ItemKind::Refinement => return None,
    };
    let own_subject = temporal
        .subject
        .clone()
        .map_or_else(|| subject.clone(), |own| own.completed_by(subject));
    let Some(selected) = own_subject.protocol.as_ref() else {
        let mut detail = Map::new();
        detail.insert("member".to_owned(), json!("temporal.subject.protocol"));
        return Some(ResolvedItem::Settled {
            claim_name: Some(name.to_owned()),
            scoped: false,
            record: Box::new(
                TerminalRecord::disposition_declined(
                    index,
                    fsl_replay::ProofRefusalCause::InvalidInput,
                    fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                    CatalogCode::new("invalid_runtime_input", "missing-member"),
                )
                .with_diagnostic_detail(detail),
            ),
        });
    };
    if selected.protocol != owner {
        return Some(unknown_claim(index, name));
    }
    let binding = match selected.binding(package, &own_subject.memory) {
        Ok(binding) => binding,
        Err(refusal) => return Some(refusal.settled(index, name)),
    };
    let Some(node) = checked.node() else {
        return Some(invalid_kind(index, Some(name), "inapplicable-kind"));
    };
    let named = selection.backend.as_deref().map(BackendId::new);
    let backend_options = selection.backend_options();
    if let Some(refused) = unknown_option(
        index,
        Some(name),
        registry,
        named.as_ref(),
        selection.options.as_ref().unwrap_or(&backend_options),
        selection.prove_pointer_index,
    ) {
        return Some(refused);
    }
    let claim = match repeat {
        Some((repeat, source_ordinal)) => {
            let repeat_node = package
                .checked()
                .protocol_node_keys(owner)?
                .nodes()
                .get(&repeat)?;
            let ordinal = match protocol_ordinals.get(repeat_node).copied() {
                Some(Some(ordinal)) => ordinal,
                Some(None) => return Some(invalid_value(index, name, "claim")),
                None => source_ordinal,
            };
            occurrence_key(repeat_node.clone(), "declaration", ordinal, exec)
        }
        None => OccurrenceKey::declaration(node.clone(), exec.bounds(), exec.builder()),
    };
    let claim = match claim {
        Ok(claim) => claim,
        Err(stop) => return Some(ResolvedItem::SelectionStopped(stop.into(), None)),
    };
    let candidates = registry.restrict_to_timing(
        registry.candidates(Capability::TemporalSatisfaction, named.as_ref()),
        false,
    );
    let mut form = temporal_item(package, &claim, temporal);
    form.protocol = Some(binding);
    Some(ResolvedItem::Claim(Box::new(ResolvedClaim {
        item: ClaimItem {
            request_index: index,
            claim,
            kind: Capability::TemporalSatisfaction,
            extent: ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
            backend: named,
            candidates: candidate_list(&candidates),
            options: ItemOptions {
                required: selection.required.unwrap_or(true),
                max_cases: None,
                max_check_work: None,
                max_states: None,
                max_transitions: None,
                trace: None,
                traces: selection.traces.as_ref().map(DocumentSelection::reference),
                recording: None,
                assessed_root: None,
                assessed_root_draft: None,
                execution_instance: None,
                workflow_bindings: None,
                population: selection.population.clone(),
                assessment: selection.assessment,
                backend_options,
                protocol_analysis: None,
                prove_authored_options: selection.prove_option_context(),
                prove_pointer_index: selection.prove_pointer_index,
            },
            form: Some(ItemForm::Temporal(form)),
        },
        claim_name: name.to_owned(),
        candidates,
        subject: own_subject.clone(),
        unrouted: selection.unrouted_routing_options(false, false)
            || !own_subject.same_model(subject),
    })))
}

/// Whether the item sets `max_clocks`, which only a timed subject reads
/// (FSpec FR-415): on an untimed subject no route reads it.
fn reads_no_clocks(timed: bool, temporal: &TemporalSelection) -> bool {
    !timed
        && temporal
            .limits
            .is_some_and(|limits| limits.max_clocks.is_some())
}

/// Whether the model subject the package's selections give is timed
/// (FR-243): a selected model declares a time source.
pub(super) fn timed(package: &CheckedPackage) -> bool {
    timed_over(package, &model_identities(package))
}

/// Whether the clause `claim` reads a timed model (FR-243): a model selection
/// its subject reads (the models its universes cover, every selection when
/// they cover none, as derived items read them) declares a time source. A
/// clause over an untimed model whose subject reads no timed model stays on
/// EN-1 beside a timed model it does not read; one whose subject also reads a
/// timed model is timed. A clause whose `over` type is no selection of the
/// package, or that is no clause, reads every selection.
pub(super) fn claim_timed(
    package: &CheckedPackage,
    claim: &OccurrenceKey,
    binding: &SubjectBinding<'_>,
) -> bool {
    let owner = package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|clause| {
            &OccurrenceKey::new(clause.identity().clone(), clause.claim().clone()) == claim
        })
        .and_then(|clause| match &clause.clause().over().1 {
            filament_exact::ValueType::Reference(object) => {
                Some(object.original().package().to_owned())
            }
            _ => None,
        });
    let selected = owner
        .as_deref()
        .is_some_and(|owner| model_identities(package).contains(owner));
    claim_routing(
        selected,
        || timed_over(package, &read_identities(package, binding)),
        || timed(package),
    )
}

/// The routing decision of [`claim_timed`]: a clause over a model the package
/// selects is timed when a model its subject reads is (`reads_timed`); any
/// other clause reads every selection, so it is timed when the package is
/// (`package_timed`).
fn claim_routing(
    owner_selected: bool,
    reads_timed: impl FnOnce() -> bool,
    package_timed: impl FnOnce() -> bool,
) -> bool {
    if owner_selected {
        reads_timed()
    } else {
        package_timed()
    }
}

#[cfg(test)]
mod claim_routing_tests {
    use super::claim_routing;

    /// QSL-2654, FR-243: a clause over an untimed model whose subject reads a
    /// timed model is timed, whatever the package says of the models it does
    /// not read; one whose subject reads only untimed models is not, though
    /// the package holds a timed one.
    #[test]
    fn a_subject_reading_a_timed_model_is_timed_whatever_its_over_model() {
        assert!(claim_routing(true, || true, || false));
        assert!(claim_routing(true, || true, || true));
        assert!(!claim_routing(true, || false, || true));
        assert!(!claim_routing(true, || false, || false));
    }

    /// QSL-2654: a clause whose `over` type is no model selection reads every
    /// selection, so it is timed exactly when the package is, and never reads
    /// the subject's models.
    #[test]
    fn a_clause_over_no_selected_model_falls_back_to_the_package() {
        assert!(claim_routing(
            false,
            || panic!("the subject's reads are not consulted"),
            || true
        ));
        assert!(!claim_routing(
            false,
            || panic!("the subject's reads are not consulted"),
            || false
        ));
    }
}

/// [`timed`] for a subject that reads the model selections `reads` holds:
/// only a model it reads can make it timed (FR-243).
fn timed_over(package: &CheckedPackage, reads: &BTreeSet<&str>) -> bool {
    fsl_route::deadlock::SubjectReading::read(package.checker_record(), |identity| {
        reads.contains(identity)
    })
    .timed()
}

/// The identity of every model selection of `package`.
fn model_identities(package: &CheckedPackage) -> BTreeSet<&str> {
    package
        .checked()
        .model_selections()
        .iter()
        .map(|selection| selection.identity.as_str())
        .collect()
}

/// The identities of the model selections the subject `binding` reads: those
/// whose domain package one of its universes covers (FR-124-AC-12, FSpec
/// FR-368-AC-22). A subject whose universes cover none reads every selection,
/// as [`fsl_eval::simulation::model::ModelSystem::new_over_read_identities`]
/// reads it.
fn read_identities<'p>(
    package: &'p CheckedPackage,
    binding: &SubjectBinding<'_>,
) -> BTreeSet<&'p str> {
    let all = model_identities(package);
    let read: BTreeSet<&str> = all
        .iter()
        .copied()
        .filter(|identity| {
            binding
                .universes
                .iter()
                .any(|universe| universe.population.package == *identity)
        })
        .collect();
    if read.is_empty() {
        all
    } else {
        read
    }
}

fn candidate_list(candidates: &CandidateOutcome) -> Vec<fsl_route::Candidate> {
    match candidates {
        CandidateOutcome::Candidates(set) => set.candidates().to_vec(),
        CandidateOutcome::UnknownBackend(_) => Vec::new(),
    }
}

/// The temporal form of an item over `claim`: the clause's resolved
/// fairness, and each limit the item sets over the published default.
fn temporal_item(
    package: &CheckedPackage,
    claim: &OccurrenceKey,
    selection: &TemporalSelection,
) -> TemporalItem {
    let mut item = temporal_settings(selection);
    if item.item_kind == ItemKind::Formula {
        if let Some(clause) = package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|clause| clause.identity() == claim.node())
        {
            item.fairness = clause.clause().fairness().to_vec();
        }
    }
    item
}

/// The temporal form an item's `selection` sets: its item kind and each
/// limit it sets over the published default, with no fairness, which the
/// claim's clause resolves.
#[implements("FR-1048-AC-5")]
#[implements("FR-636-AC-12")]
#[implements("FR-628-AC-6")]
fn temporal_settings(selection: &TemporalSelection) -> TemporalItem {
    let mut item = TemporalItem {
        item_kind: selection
            .item_kind
            .map_or(ItemKind::Formula, ItemKindSelection::kind),
        stutter_closure: selection.stutter_closure,
        // Protocol-analysis items validate their bound before reaching an
        // engine; other items retain the existing `usize` conversion rule.
        max_depth: selection
            .max_depth
            .and_then(RequestCount::value)
            .and_then(|depth| usize::try_from(depth).ok()),
        witness_samples: selection.witness_samples,
        seed: selection.seed_count(),
        abstract_initial: selection.abstract_subject.as_ref().map(|subject| {
            subject
                .initial_states
                .iter()
                .map(DocumentSelection::reference)
                .collect()
        }),
        abstract_subject: selection.abstract_subject.as_ref().and_then(|subject| {
            Some(fsl_route::request::AbstractSubject {
                library: fsl_semantics::library::LibraryName::new(subject.identity.clone()).ok()?,
                initial_states: subject
                    .initial_states
                    .iter()
                    .map(DocumentSelection::reference)
                    .collect(),
            })
        }),
        abstract_protocol_selection: selection
            .abstract_subject
            .as_ref()
            .and_then(|subject| subject.protocol.clone()),
        ..TemporalItem::default()
    };
    if let Some(limits) = &selection.limits {
        use fsl_replay::ModelCheckLimit;
        item.requested_limits = [
            (limits.max_states, ModelCheckLimit::MaxStates),
            (limits.max_transitions, ModelCheckLimit::MaxTransitions),
            (limits.max_walk_steps, ModelCheckLimit::MaxWalkSteps),
            (
                limits.max_automaton_states,
                ModelCheckLimit::MaxAutomatonStates,
            ),
            (limits.max_witness_set, ModelCheckLimit::MaxWitnessSet),
            (
                limits.max_relation_tuples,
                ModelCheckLimit::MaxRelationTuples,
            ),
        ]
        .into_iter()
        .filter_map(|(value, limit)| value.map(|_| limit))
        .collect();
        let set = |value: Option<NonZeroU64>, slot: &mut u64| {
            if let Some(value) = value {
                *slot = value.get();
            }
        };
        // The reader admits only counts that fit `usize` (`count`).
        let set_usize = |value: Option<NonZeroU64>, slot: &mut usize| {
            if let Some(value) = value {
                *slot = usize::try_from(value.get()).unwrap_or(usize::MAX);
            }
        };
        set_usize(limits.max_states, &mut item.limits.limits.max_states);
        set_usize(
            limits.max_transitions,
            &mut item.limits.limits.max_transitions,
        );
        set(
            limits.max_automaton_states,
            &mut item.limits.max_automaton_states,
        );
        set(limits.max_walk_steps, &mut item.limits.max_walk_steps);
        item.max_clocks = limits.max_clocks;
        item.smt_max_solver_steps = limits.max_solver_steps;
        item.smt_max_solver_time = limits.max_solver_time;
        item.max_check_work = limits.max_check_work;
        item.max_store_buffer = limits.max_store_buffer.map(NonZeroU64::get);
        item.max_messages = limits.max_messages.map(NonZeroU64::get);
        item.max_live_instances = limits.max_live_instances.map(NonZeroU64::get);
        item.recording_compensation_limits = super::request::RecordingCompensationLimits {
            max_compensation_definitions: limits.max_compensation_definitions,
            max_compensation_registrations: limits.max_compensation_registrations,
            max_compensation_order_nodes: limits.max_compensation_order_nodes,
            max_compensation_order_edges: limits.max_compensation_order_edges,
            max_compensation_attempts: limits.max_compensation_attempts,
            max_compensation_identity_bytes: limits.max_compensation_identity_bytes,
        };
        set(limits.max_witness_set, &mut item.limits.max_witness_set);
        set(
            limits.max_relation_tuples,
            &mut item.limits.max_relation_tuples,
        );
        set(limits.max_candidates, &mut item.max_candidates);
    }
    item
}

/// FR-620's default items: one per checked claim and kind, the claims in
/// source order across every declaration family, followed by the derived
/// items of the model subject.
#[implements("FR-224-AC-9")]
fn default_items(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    registry: &Registry,
    units: &[RawSourceRef],
    binding: &SubjectBinding<'_>,
    limits: &AnalyzeLimits,
    protocol_ordinals: &BTreeMap<filament_exact::NodeKey, Option<u64>>,
    exec: &mut EvalContext<'_>,
) -> Vec<ResolvedItem> {
    let graph = package.checker_record();
    let records = requirement_items(package, registry, None);
    let mut nodes: Vec<filament_exact::NodeKey> = graph
        .checked()
        .temporal_clauses()
        .iter()
        .map(|clause| clause.identity().clone())
        .collect();
    for record in &records {
        if !nodes.contains(record.node()) {
            nodes.push(record.node().clone());
        }
    }
    // FR-1044: a `compose` declaration is a default item beside the claims.
    for composition in graph.compositions() {
        if !nodes.contains(composition.node()) {
            nodes.push(composition.node().clone());
        }
    }
    let mut position_stop = None;
    let mut position = |node: &filament_exact::NodeKey| -> (usize, u64) {
        if let Some(composition) = composition_item::composition_at(package, node) {
            let unit = units
                .iter()
                .position(|candidate| candidate == graph.source())
                .unwrap_or(usize::MAX);
            let start = u64::try_from(composition.spans().declaration.start).unwrap_or(u64::MAX);
            return (unit, start);
        }
        let occurrence = match claim_occurrence(package, &records, node, None, exec) {
            Ok(occurrence) => occurrence,
            Err(stop) => {
                position_stop = Some(stop);
                None
            }
        };
        let region = occurrence
            .and_then(|occurrence| {
                graph.occurrence_region(occurrence.node().clone(), occurrence.origin())
            })
            .map(|region| (region.source().clone(), region.start()))
            .or_else(|| {
                // A temporal clause's own declaration span lies in the
                // program unit when its occurrence records no region.
                let (_, facts) = graph
                    .checked()
                    .temporal_clauses()
                    .iter()
                    .zip(graph.temporal_clause_facts())
                    .find(|(clause, _)| clause.identity() == node)?;
                let start = u64::try_from(facts.span().start).ok()?;
                Some((units.first()?.clone(), start))
            });
        region.map_or((usize::MAX, u64::MAX), |(source, start)| {
            let unit = units
                .iter()
                .position(|candidate| *candidate == source)
                .unwrap_or(usize::MAX);
            (unit, start)
        })
    };
    // FR-620: source order across every declaration family, the units in
    // request order and each unit's declarations by the start byte of their
    // span; the sort is stable, so a node with no recorded region keeps its
    // place after those with one.
    nodes.sort_by_cached_key(|node| position(node));
    if let Some(stop) = position_stop {
        return vec![ResolvedItem::SelectionStopped(stop.into(), None)];
    }
    let mut resolved = Vec::new();
    let mut compositions = composition_item::Context {
        package,
        subject,
        registry,
        binding,
        limits,
        exec,
    };
    let mut premises = Vec::new();
    for node in &nodes {
        let Some(name) = declared_name(package, node) else {
            continue;
        };
        if let Some(composition) = composition_item::composition_at(package, node) {
            // FSpec FR-491 selects an `assume-guarantee` declaration by name only.
            if composition.rule() != fsl_semantics::check::CompositionRule::AssumeGuarantee {
                let selection = ItemSelection {
                    claim: Some(name),
                    kind: Some(capability_wire(Capability::Composition).to_owned()),
                    ..ItemSelection::default()
                };
                let index = RequestIndex::new(resolved.len());
                match composition_item::resolve(&compositions, index, &selection) {
                    Some(selected) => {
                        resolved.push(selected.item);
                        premises.push((index, selected.premises));
                    }
                    None => resolved.push(composition_item::failed(index, composition.name())),
                }
            }
            continue;
        }
        let kinds: Vec<Capability> = records
            .iter()
            .filter(|record| record.node() == node)
            .map(|record| record.kind())
            .collect();
        for kind in ALL_CAPABILITIES.iter().filter(|kind| kinds.contains(kind)) {
            let selection = ItemSelection {
                claim: Some(name.clone()),
                kind: Some(capability_wire(*kind).to_owned()),
                ..ItemSelection::default()
            };
            resolved.push(resolve_one(
                package,
                subject,
                RequestIndex::new(resolved.len()),
                &selection,
                registry,
                binding,
                exec,
            ));
        }
    }
    // FR-246, FR-620: a task-set claim's record is a default item too, the
    // claims in source order.
    for claim in graph.checked().task_sets().claims() {
        let selection = ItemSelection {
            claim: Some(claim.name().to_owned()),
            kind: Some(capability_wire(Capability::Schedulability).to_owned()),
            ..ItemSelection::default()
        };
        resolved.push(resolve_one(
            package,
            subject,
            RequestIndex::new(resolved.len()),
            &selection,
            registry,
            binding,
            exec,
        ));
    }
    // The protocol admission below needs the mutable route context. Release
    // the composition resolver's immutable borrow before that admission and
    // recreate it for premise materialization afterward.
    drop(compositions);
    let derived = if subject.protocol.is_some() {
        protocol_derived_items(
            package,
            subject,
            registry,
            (binding, limits),
            &resolved,
            resolved.len(),
            protocol_ordinals,
            exec,
        )
    } else {
        derived_items(
            package,
            subject,
            registry,
            binding,
            &resolved,
            resolved.len(),
            exec,
        )
    };
    if matches!(derived.as_slice(), [ResolvedItem::SelectionStopped(..)]) {
        return derived;
    }
    resolved.extend(derived);
    let first = resolved.len();
    let mut compositions = composition_item::Context {
        package,
        subject,
        registry,
        binding,
        limits,
        exec,
    };
    let written =
        match composition_item::premise_items(&mut compositions, premises, &mut resolved, first) {
            Ok(written) => written,
            Err(never) => match never {},
        };
    resolved.extend(written);
    append_hyper_subject_items(package, subject, registry, &mut resolved, exec);
    resolved
}

/// FSpec FR-368's derived items of the subject the authored temporal items
/// of `authored` are over, numbered from `first`.
fn derived_items(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    registry: &Registry,
    binding: &SubjectBinding<'_>,
    authored: &[ResolvedItem],
    first: usize,
    exec: &EvalContext<'_>,
) -> Vec<ResolvedItem> {
    // FR-124-AC-12: the subject's items are over the models its universes
    // read, not over every model the unit selects.
    let selections = read_identities(package, binding);
    derived_items_for_selections(
        package,
        subject,
        registry,
        authored,
        first,
        &selections,
        exec,
    )
}

/// The model subjects named by hyper aliases, each of which contributes its
/// own derived items after the caller's authored items (FR-173, ADR-023 HM-6).
fn append_hyper_subject_items(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    registry: &Registry,
    resolved: &mut Vec<ResolvedItem>,
    exec: &EvalContext<'_>,
) {
    let graph = package.checker_record();
    let mut aliases = BTreeSet::new();
    for item in resolved.iter() {
        let ResolvedItem::Claim(claim) = item else {
            continue;
        };
        if claim.item.kind != Capability::TemporalSatisfaction {
            continue;
        }
        if let Some(clause) = graph
            .checked()
            .hyper_clauses()
            .iter()
            .find(|clause| clause.occurrence() == Some(&claim.item.claim))
        {
            aliases.extend(
                clause
                    .identity()
                    .aliases()
                    .iter()
                    .map(|alias| alias.as_str().to_owned()),
            );
        }
    }
    for alias in aliases {
        let Some(identity) = graph.checked().model_package_identity(&alias) else {
            continue;
        };
        let root = graph
            .model_roots()
            .find(|(selection, _)| selection.identity == identity)
            .map(|(_, root)| root);
        if root.as_ref().is_some_and(|root| {
            resolved.iter().any(|item| {
                matches!(
                    item,
                    ResolvedItem::Claim(claim)
                        if claim.item.claim.node() == root
                            && matches!(
                                &claim.item.form,
                                Some(ItemForm::Temporal(form))
                                    if form.item_kind == ItemKind::DeadlockFreedom
                            )
                )
            })
        }) {
            continue;
        }
        let selections = BTreeSet::from([identity]);
        let first = resolved.len();
        let derived =
            derived_items_for_selections(package, subject, registry, &[], first, &selections, exec);
        resolved.extend(derived);
    }
}

fn derived_items_for_selections(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    registry: &Registry,
    authored: &[ResolvedItem],
    first: usize,
    selections: &BTreeSet<&str>,
    exec: &EvalContext<'_>,
) -> Vec<ResolvedItem> {
    let graph = package.checker_record();
    let timed = timed_over(package, selections);
    let mut request = fsl_route::model_request::ModelRequest::<()>::new();
    // FSpec FR-368: a model subject has its derived items whether or not the
    // unit authors a clause, so the subject is joined to the derivation
    // before any authored item is written.
    request.state_graph(
        &fsl_route::deadlock::ModelStateGraphItem {
            subject: &(),
            package: graph,
        },
        selections,
    );
    let occurrences: Vec<OccurrenceKey> = authored
        .iter()
        .filter_map(|resolved| match resolved {
            ResolvedItem::Claim(claim)
                if claim.item.kind == Capability::TemporalSatisfaction
                    && graph
                        .checked()
                        .temporal_clauses()
                        .iter()
                        .any(|clause| clause.identity() == claim.item.claim.node()) =>
            {
                Some(claim.item.claim.clone())
            }
            ResolvedItem::SelectionStopped(..)
            | ResolvedItem::Claim(_)
            | ResolvedItem::Composition(_)
            | ResolvedItem::Settled { .. }
            | ResolvedItem::SettledClaim { .. }
            | ResolvedItem::Simulation(_) => None,
        })
        .collect();
    let requirements = fsl_semantics::family::Requirements::new(
        Capability::TemporalSatisfaction,
        fsl_semantics::family::ClaimExtent::Bounded,
    );
    for occurrence in &occurrences {
        request.authored(
            &fsl_route::deadlock::ModelTemporalItem {
                occurrence,
                subject: &(),
                package: graph,
            },
            &requirements,
            selections,
        );
    }
    let written = match request.derived(
        registry,
        None,
        &fsl_route::request::DerivedLimits::default(),
        (exec.bounds(), exec.builder()),
    ) {
        Ok(written) => written,
        Err(stop) => return vec![ResolvedItem::SelectionStopped(stop.into(), None)],
    };
    written
        .items()
        .iter()
        .filter(|item| {
            item.item_kind()
                .is_some_and(|kind| kind != ItemKind::Formula)
        })
        .enumerate()
        .map(|(offset, item)| {
            derived_claim(
                package,
                subject,
                registry,
                item,
                (RequestIndex::new(first + offset), timed),
                None,
                None,
            )
        })
        .collect()
}

/// The resolved claim of the derived request item `item` over `subject`, at
/// the request index and with the timing of the subject the first member of
/// `(index, timed)` and its second give, run over the protocol subject
/// `protocol` when it has one.
fn derived_claim(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    registry: &Registry,
    item: &fsl_route::request::RequestItem,
    (index, timed): (RequestIndex, bool),
    protocol: Option<&super::request::ProtocolBinding>,
    claim: Option<OccurrenceKey>,
) -> ResolvedItem {
    let candidates = registry.restrict_to_timing(
        item.candidates()
            .cloned()
            .unwrap_or_else(|| registry.candidates(item.kind(), None)),
        timed,
    );
    let claim_name = declared_name(package, item.node()).unwrap_or_else(|| {
        protocol
            .map(|binding| binding.protocol.clone())
            .unwrap_or_default()
    });
    ResolvedItem::Claim(Box::new(ResolvedClaim {
        item: ClaimItem {
            request_index: index,
            claim: claim.unwrap_or_else(|| item.occurrence().clone()),
            kind: item.kind(),
            extent: item.extent(),
            backend: None,
            candidates: candidate_list(&candidates),
            options: ItemOptions {
                required: true,
                max_cases: None,
                max_check_work: None,
                max_states: None,
                max_transitions: None,
                trace: None,
                traces: None,
                recording: None,
                assessed_root: None,
                assessed_root_draft: None,
                execution_instance: None,
                workflow_bindings: None,
                population: None,
                assessment: None,
                backend_options: BTreeMap::new(),
                protocol_analysis: None,
                prove_authored_options: None,
                prove_pointer_index: None,
            },
            form: Some(ItemForm::Temporal(TemporalItem {
                item_kind: item.item_kind().unwrap_or(ItemKind::Formula),
                protocol: protocol.cloned(),
                ..TemporalItem::default()
            })),
        },
        claim_name,
        candidates,
        subject: subject.clone(),
        unrouted: false,
    }))
}

/// FSL FR-1033 and FSpec FR-429, FR-438: the derived items of the protocol
/// subject `subject` binds, written beside the authored items of `authored`
/// that are decided over it: a `deadlock-freedom` item, and, when a resolved
/// model is weak and an access is non-atomic, a `race-freedom` item.
#[implements("FSpec-FR-336-AC-20", "FSpec-FR-368-AC-14")]
#[implements("FSpec-FR-521-AC-2")]
#[implements("FR-224-AC-7", "FR-224-AC-8", "FR-224-AC-9")]
fn protocol_derived_items(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    registry: &Registry,
    (admission, limits): (&SubjectBinding<'_>, &AnalyzeLimits),
    authored: &[ResolvedItem],
    first: usize,
    protocol_ordinals: &BTreeMap<filament_exact::NodeKey, Option<u64>>,
    exec: &mut EvalContext<'_>,
) -> Vec<ResolvedItem> {
    let graph = package.checker_record();
    let Some(binding) = subject
        .protocol
        .as_ref()
        .and_then(|selected| selected.binding(package, &subject.memory).ok())
    else {
        return Vec::new();
    };
    let Some(checked) = graph.checked().protocol(&binding.protocol) else {
        return Vec::new();
    };
    let Some(facts) = graph.protocol_facts_of(checked) else {
        return Vec::new();
    };
    let occurrences: Vec<OccurrenceKey> = authored
        .iter()
        .filter_map(|resolved| match resolved {
            ResolvedItem::Claim(claim)
                if matches!(
                    &claim.item.form,
                    Some(ItemForm::Temporal(form)) if form.protocol.as_ref() == Some(&binding)
                        && form.item_kind == ItemKind::Formula
                ) =>
            {
                Some(claim.item.claim.clone())
            }
            ResolvedItem::SelectionStopped(..)
            | ResolvedItem::Claim(_)
            | ResolvedItem::Composition(_)
            | ResolvedItem::Settled { .. }
            | ResolvedItem::SettledClaim { .. }
            | ResolvedItem::Simulation(_) => None,
        })
        .collect();
    if occurrences.is_empty() {
        return Vec::new();
    }
    let non_atomic = match super::protocol_item::has_non_atomic_access(
        package, admission, limits, &binding, exec,
    ) {
        Ok(candidate) => candidate,
        Err((stop, bound)) => return vec![ResolvedItem::SelectionStopped(stop, bound)],
    };
    let requirements = fsl_semantics::family::Requirements::new(
        Capability::TemporalSatisfaction,
        fsl_semantics::family::ClaimExtent::Bounded,
    );
    let mut request =
        fsl_route::model_request::ModelRequest::<super::request::ProtocolBinding>::new();
    for occurrence in &occurrences {
        request.protocol(
            &fsl_route::deadlock::ProtocolTemporalItem {
                occurrence,
                subject: &binding,
                protocol: checked,
                facts,
                models: &binding.effective,
                non_atomic_access: non_atomic,
            },
            &requirements,
        );
    }
    let written = match request.derived(
        registry,
        None,
        &fsl_route::request::DerivedLimits::default(),
        (exec.bounds(), exec.builder()),
    ) {
        Ok(written) => written,
        Err(stop) => return vec![ResolvedItem::SelectionStopped(stop.into(), None)],
    };
    written
        .items()
        .iter()
        .filter(|item| {
            item.item_kind()
                .is_some_and(|kind| kind != ItemKind::Formula)
        })
        .enumerate()
        .map(|(offset, item)| {
            let claim = match item.item_kind() {
                Some(ItemKind::LoopInvariant | ItemKind::LoopTermination) => {
                    let ordinal = item.occurrence().origin().ordinal();
                    let nodes = graph
                        .checked()
                        .protocol_node_keys(&binding.protocol)
                        .expect("checked protocol loop proof has protocol node keys")
                        .nodes();
                    let checked_repeat = filament_checked::model::protocol::ProtocolNodeId::new(
                        usize::try_from(ordinal)
                            .expect("checked protocol repeat index fits in usize"),
                    );
                    let repeats = checked.slots().repeats();
                    let repeat = repeats
                        .iter()
                        .find(|candidate| {
                            candidate.node() == checked_repeat && candidate.loop_proof().is_some()
                        })
                        .map(|candidate| candidate.node())
                        .or_else(|| {
                            repeats
                                .iter()
                                .filter(|candidate| candidate.loop_proof().is_some())
                                .nth(usize::try_from(ordinal).ok()?)
                                .map(|candidate| candidate.node())
                        })
                        .expect("checked protocol loop proof has a repeat node");
                    let node = nodes
                        .get(&repeat)
                        .expect("checked protocol loop proof has a keyed repeat node");
                    let source_ordinal = match protocol_ordinals.get(node).copied() {
                        Some(Some(ordinal)) => ordinal,
                        Some(None) => {
                            return invalid_value(
                                RequestIndex::new(first + offset),
                                &binding.protocol,
                                "claim",
                            )
                            .with_settlement_kind(Capability::TemporalSatisfaction);
                        }
                        None => u64::try_from(repeat.index()).unwrap_or(0),
                    };
                    match occurrence_key(node.clone(), "declaration", source_ordinal, exec) {
                        Ok(claim) => Some(claim),
                        Err(stop) => return ResolvedItem::SelectionStopped(stop.into(), None),
                    }
                }
                _ => None,
            };
            derived_claim(
                package,
                subject,
                registry,
                item,
                (RequestIndex::new(first + offset), timed(package)),
                Some(&binding),
                claim,
            )
        })
        .collect()
}

/// A request-item wire failure preserves a bounded kernel stop separately
/// from ordinary JSON serialization errors.
#[derive(Debug, thiserror::Error)]
pub enum RequestItemWireError {
    /// JSON data could not be serialized.
    #[error(transparent)]
    Json(#[from] serde_json::Error),
    /// Bounded request identity or reduction serialization stopped.
    #[error("request item wire stopped: {0:?}")]
    Stopped(filament_exact::Stop),
}

impl serde::ser::Error for RequestItemWireError {
    fn custom<T: std::fmt::Display>(message: T) -> Self {
        Self::Json(<serde_json::Error as serde::ser::Error>::custom(message))
    }
}

impl ClaimItem {
    /// FR-620's canonical FSpec FR-331 request item of this item over
    /// `subject`: `request_index`, the `claim` occurrence key, the `kind`,
    /// the `extent`, the `candidates`, a named `backend`, and for a temporal
    /// item its `subject`, `item_kind`, resolved `fairness`, `max_depth`
    /// and every `limits` member made explicit.
    ///
    /// # Errors
    ///
    /// When the claim's node key or a fairness constraint has no wire
    /// spelling.
    #[implements(
        "FR-621-AC-39",
        "FSpec-FR-520-AC-22",
        "FSpec-FR-520-AC-23",
        "FR-896-AC-12",
        "FSpec-FR-351-AC-8"
    )]
    pub fn request_item_wire(
        &self,
        subject: &SubjectSelection,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Value, RequestItemWireError> {
        let mut item = Map::new();
        item.insert("request_index".to_owned(), json!(self.request_index.get()));
        item.insert("kind".to_owned(), json!(capability_wire(self.kind)));
        item.insert(
            "claim".to_owned(),
            fsl_replay::claim_locus_wire(&self.claim)?,
        );
        item.insert(
            "extent".to_owned(),
            match self.extent {
                ExtentClassification::Bounded => {
                    json!({"classification": "bounded", "bounds": []})
                }
                ExtentClassification::Unbounded {
                    finite_bound_available,
                } if self.kind == Capability::Composition
                    && matches!(self.form, Some(ItemForm::Composition(_))) =>
                {
                    crate::provider::unbounded_extent_wire(
                        std::iter::empty(),
                        finite_bound_available,
                        |node| {
                            serde_json::to_value(fsl_foundation::node_wire::WireNodeId(
                                node.clone(),
                            ))
                        },
                    )?
                }
                ExtentClassification::Unbounded {
                    finite_bound_available,
                } => json!({"classification": "unbounded",
                    "finite_bound_available": finite_bound_available}),
            },
        );
        item.insert(
            "candidates".to_owned(),
            json!({"type": "set", "backends": self
                .candidates
                .iter()
                .map(|candidate| candidate.id().as_str())
                .collect::<Vec<_>>()}),
        );
        self.insert_backend_wire(&mut item);
        if let Some(trace) = &self.options.trace {
            item.insert(
                "trace".to_owned(),
                json!({"authority": trace.authority, "identity": trace.identity}),
            );
        }
        if let Some(traces) = &self.options.traces {
            item.insert(
                "traces".to_owned(),
                json!({"authority": traces.authority, "identity": traces.identity}),
            );
        }
        if let Some(recording) = &self.options.recording {
            item.insert(
                "recording".to_owned(),
                json!({"authority": recording.authority, "identity": recording.identity}),
            );
        }
        if let Some(root) = &self.options.assessed_root {
            item.insert("assessed_root".to_owned(), root.clone());
        }
        if let Some(instance) = &self.options.execution_instance {
            item.insert(
                "execution_instance".to_owned(),
                serde_json::to_value(instance)?,
            );
        }
        if let Some(bindings) = &self.options.workflow_bindings {
            item.insert(
                "workflow_bindings".to_owned(),
                serde_json::to_value(bindings)?,
            );
        }
        if let Some(population) = &self.options.population {
            item.insert("population".to_owned(), population.clone());
        }
        if let Some(assessment) = &self.options.assessment {
            item.insert("assessment".to_owned(), json!(assessment.word()));
        }
        if let Some(max_cases) = self.options.max_cases {
            item.insert(
                "check".to_owned(),
                json!({"limits": {"max_cases": max_cases.get()}}),
            );
        }
        if let Some(ItemForm::Hybrid(hybrid)) = &self.form {
            item.insert("requirements".to_owned(), json!(["hybrid-dynamics"]));
            if let Some(budget) = hybrid.limits.hybrid_member() {
                item.insert("hybrid".to_owned(), budget);
            }
            if !hybrid.options.is_empty() {
                item.insert("options".to_owned(), json!(hybrid.options));
            }
        }
        if let Some(ItemForm::Composition(composition)) = &self.form {
            item.insert("premises".to_owned(), json!(composition.premises));
            item.insert("assumptions".to_owned(), json!(composition.assumptions));
            if !self.options.backend_options.is_empty() {
                item.insert("options".to_owned(), json!(self.options.backend_options));
            }
        }
        if let Some(protocol) = &self.options.protocol_analysis {
            if let Some(root) = &protocol.assessed_root {
                item.insert("assessed_root".to_owned(), root.clone());
            }
            let mut options = self.options.backend_options.clone();
            if let Some(role) = &protocol.role {
                options.insert("role".to_owned(), role.clone());
            }
            if !options.is_empty() {
                item.insert("options".to_owned(), json!(options));
            }
        }
        if let Some(ItemForm::Temporal(temporal)) = &self.form {
            let mut member = Map::new();
            member.insert("subject".to_owned(), subject.wire());
            member.insert("item_kind".to_owned(), json!(temporal.item_kind.to_wire()));
            if let Some(abstract_subject) = &temporal.abstract_subject {
                let mut selected = serde_json::Map::new();
                selected.insert(
                    "identity".to_owned(),
                    json!(abstract_subject.library.as_str()),
                );
                selected.insert(
                    "initial_states".to_owned(),
                    json!(abstract_subject
                        .initial_states
                        .iter()
                        .map(|reference| {
                            DocumentSelection {
                                authority: reference.authority.clone(),
                                identity: reference.identity.clone(),
                            }
                        })
                        .collect::<Vec<_>>()),
                );
                if let Some(protocol) = &temporal.abstract_protocol_selection {
                    selected.insert("protocol".to_owned(), serde_json::to_value(protocol)?);
                }
                member.insert("abstract_subject".to_owned(), Value::Object(selected));
            }
            if let Some(protocol) = &self.options.protocol_analysis {
                member.insert("profile".to_owned(), json!(protocol.profile));
                if let Some(max_history) = protocol.max_history {
                    member.insert("max_history".to_owned(), json!(max_history));
                }
            }
            member.insert(
                "fairness".to_owned(),
                Value::Array(
                    temporal
                        .fairness
                        .iter()
                        .map(fairness_wire)
                        .collect::<Result<_, _>>()?,
                ),
            );
            if let Some(protocol) = &temporal.protocol {
                item.insert(
                    "memory".to_owned(),
                    Value::Array(
                        protocol
                            .effective
                            .iter()
                            .map(|(parallel, model)| {
                                json!({"parallel": parallel, "model": model.label()})
                            })
                            .collect(),
                    ),
                );
            }
            if !temporal.reductions.is_empty() {
                item.insert(
                    "reductions".to_owned(),
                    super::reduction_item::wire(
                        &temporal.reductions,
                        temporal.constraint_node_key.as_ref(),
                        bounds,
                        storage,
                    )?,
                );
            }
            if let Some(stutter) = temporal.stutter_closure {
                member.insert("stutter_closure".to_owned(), json!(stutter));
            }
            if let Some(depth) = temporal.max_depth {
                member.insert("max_depth".to_owned(), json!(depth));
            }
            if let Some(samples) = temporal.witness_samples {
                member.insert("witness_samples".to_owned(), json!(samples));
            }
            if let Some(seed) = temporal.seed {
                member.insert("seed".to_owned(), json!(seed));
            }
            let limits = &temporal.limits;
            member.insert(
                "limits".to_owned(),
                json!({
                    "max_states": limits.limits.max_states,
                    "max_transitions": limits.limits.max_transitions,
                    "max_automaton_states": limits.max_automaton_states,
                    "max_walk_steps": limits.max_walk_steps,
                    "max_witness_set": limits.max_witness_set,
                    "max_relation_tuples": limits.max_relation_tuples,
                }),
            );
            item.insert("temporal".to_owned(), Value::Object(member));
        } else if self.kind == Capability::Schedulability {
            let mut limits = Map::new();
            if let Some(max_steps) = self.options.max_check_work {
                limits.insert("max_check_work".to_owned(), json!(max_steps.get()));
            }
            if let Some(max_states) = self.options.max_states {
                limits.insert("max_states".to_owned(), json!(max_states.get()));
            }
            if let Some(max_transitions) = self.options.max_transitions {
                limits.insert("max_transitions".to_owned(), json!(max_transitions.get()));
            }
            if !limits.is_empty() {
                item.insert("temporal".to_owned(), json!({"limits": limits}));
            }
        }
        if let Some(ItemForm::Probabilistic(probabilistic)) = &self.form {
            let mut member = Map::new();
            member.insert(
                "evidence".to_owned(),
                json!(probabilistic.evidence.to_wire()),
            );
            match probabilistic.evidence {
                EvidenceKind::Statistical => {
                    let method = match probabilistic.method {
                        Some(fsl_replay::statistical::StatisticalMethod::Okamoto) => {
                            json!({"type": "okamoto"})
                        }
                        Some(fsl_replay::statistical::StatisticalMethod::Sprt) => {
                            json!({"type": "sprt"})
                        }
                        Some(fsl_replay::statistical::StatisticalMethod::ClopperPearson) => {
                            json!({"type": "clopper-pearson"})
                        }
                        Some(fsl_replay::statistical::StatisticalMethod::Regenerative {
                            min_cycles,
                        }) => json!({"type": "regenerative", "min_cycles": min_cycles}),
                        None => {
                            return Err(serde::ser::Error::custom("missing statistical method"));
                        }
                    };
                    member.insert("method".to_owned(), method);
                    member.insert(
                        "seed".to_owned(),
                        json!(probabilistic.seed.unwrap_or_default().to_string()),
                    );
                    member.insert(
                        "max_witnesses".to_owned(),
                        json!(probabilistic
                            .max_witnesses
                            .unwrap_or(crate::statistical::DEFAULT_MAX_WITNESSES)),
                    );
                    member.insert(
                        "workers".to_owned(),
                        json!(probabilistic.workers.map_or(1, NonZeroU32::get)),
                    );
                    let timed_sampling = probabilistic.timed_sampling.unwrap_or_default();
                    member.insert(
                        "timed_sampling".to_owned(),
                        json!({
                            "q": timed_sampling.q,
                            "max_sample_steps": timed_sampling.max_sample_steps,
                        }),
                    );
                }
                EvidenceKind::Exact => {}
            }
            // FR-741: FSL writes every budget the caller left out, at its
            // published default.
            let limits = match probabilistic.limits {
                super::ProbabilisticLimits::Statistical(limits) => json!({
                    "max_samples": limits.max_samples,
                    "max_draws": limits.max_draws,
                    "max_cycle_steps": limits.max_cycle_steps,
                }),
                super::ProbabilisticLimits::Exact(limits) => json!({
                    "max_states": limits.model.limits.max_states,
                    "max_transitions": limits.model.limits.max_transitions,
                    "max_automaton_states": limits.model.max_automaton_states,
                    "max_iterations": limits.max_iterations,
                    "precision_bits": limits.precision_bits,
                    "max_precision_bits": limits.max_precision_bits,
                    "max_rational_bits": limits.max_rational_bits,
                    "max_policy_iterations": limits.max_policy_iterations,
                }),
            };
            member.insert("limits".to_owned(), limits);
            item.insert("probabilistic".to_owned(), Value::Object(member));
        }
        Ok(Value::Object(item))
    }

    #[implements(
        "FR-621-AC-39",
        "FSpec-FR-520-AC-22",
        "FSpec-FR-520-AC-23",
        "FR-896-AC-12",
        "FSpec-FR-351-AC-8"
    )]
    fn insert_backend_wire(&self, item: &mut Map<String, Value>) {
        if let Some(backend) = &self.backend {
            item.insert("backend".to_owned(), json!(backend.as_str()));
        }
    }
}

/// FSpec FR-364's `{kind, operation, granularity}` fairness constraint.
///
/// # Errors
///
/// When the constraint has no canonical spelling, which the caller reports
/// as a fault rather than writing a placeholder entry.
fn fairness_wire(
    constraint: &filament_semantic_value::fairness::FairnessConstraint,
) -> Result<Value, serde_json::Error> {
    let bytes =
        filament_canonical::to_vec(constraint, filament_canonical::Limits::new(u64::MAX))
            .map_err(|error| <serde_json::Error as serde::ser::Error>::custom(error.to_string()))?;
    serde_json::from_slice(&bytes)
}

/// What one request settles for the FR-621 document.
pub struct AnalyzeRun<'a> {
    /// The checked package.
    pub package: &'a CheckedPackage,
    /// The request's shared subject binding.
    pub binding: SubjectBinding<'a>,
    /// Source bytes under every label the package names.
    pub provision: SourceProvision,
    /// The resolved items, in request order.
    pub items: Vec<ResolvedItem>,
    /// The engines `analyze` may run.
    pub engines: &'a Engines,
    /// The shared limits.
    pub limits: AnalyzeLimits,
    /// Which proofs settle `proved`.
    pub certification: fsl_replay::CertificationPolicy,
    /// Whether this request authorizes independent evidence construction and
    /// checking.
    pub evidence_mode: fsl_foundation::evidence::EvidenceMode,
    /// Caller-selected function invocation identity for generated replay.
    pub invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
    /// Caller-selected source observation identity for generated replay.
    pub source_observation: Option<fsl_semantics::model::observation::DocumentRef>,
    /// The items as the caller stated them, in request order: the run
    /// refuses an item that states a limit the caller also set (FR-255
    /// "Caller limits and item limits"). Empty states no item members.
    pub selections: &'a [ItemSelection],
}

/// Source items either carry their original command admission or are
/// validated by the standalone reader at its own admission point.
#[doc(hidden)]
pub struct SourceRunAdmission<'a> {
    run: AnalyzeRun<'a>,
    facts: Option<super::request::InvocationFacts>,
}

impl<'a> From<AnalyzeRun<'a>> for SourceRunAdmission<'a> {
    fn from(run: AnalyzeRun<'a>) -> Self {
        Self { run, facts: None }
    }
}

impl<'a> SourceRunAdmission<'a> {
    /// Validate the resolved command selection before its execution context
    /// is opened. The same owned selection proceeds to negotiation.
    ///
    /// # Errors
    /// Returns the first engine-setting or invocation reference refusal.
    #[implements("FR-620-AC-17", "FR-620-AC-22", "FR-255-AC-49")]
    pub fn validate_command(run: AnalyzeRun<'a>) -> Result<Self, super::AnalyzeRefusal> {
        run.limits.engines.admit_source_items(
            run.package, &run.binding, run.selections, &run.items,
        )?;
        let model = fsl_eval::simulation::model::ModelCheckInput::source(run.package);
        let facts = super::request::InvocationFacts::of(
            run.package, &model, &run.binding, &run.items,
        );
        super::request::validate_invocation_references(
            facts.requires_invocation(), run.invocation.as_ref(), run.source_observation.as_ref(),
        )?;
        Ok(Self { run, facts: Some(facts) })
    }
}

/// A recording-only result acquisition refusal owning actual computation.
#[derive(Debug)]
pub struct RecordingPreparationFailure {
    request_index: RequestIndex,
    source: Box<RecordingPreparationSource>,
    records: Vec<TerminalRecord>,
    recording_settlements: Vec<super::RecordingSettlement>,
}
#[derive(Debug)]
enum RecordingPreparationSource {
    Accounting,
    NativePrefix(fsl_replay::NativeProtocolPrefixRefusal),
    Recording(crate::protocol_analysis::recording::RecordingRefusal),
}
impl std::fmt::Display for RecordingPreparationFailure {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &*self.source {
            RecordingPreparationSource::Accounting => {
                formatter.write_str("original recording accounting projection was refused")
            }
            RecordingPreparationSource::NativePrefix(source) => {
                std::fmt::Display::fmt(source, formatter)
            }
            RecordingPreparationSource::Recording(source) => {
                std::fmt::Display::fmt(source, formatter)
            }
        }
    }
}
impl std::error::Error for RecordingPreparationFailure {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match &*self.source {
            RecordingPreparationSource::NativePrefix(source) => return Some(source),
            RecordingPreparationSource::Recording(source) => return Some(source),
            RecordingPreparationSource::Accounting => {}
        }
        self.recording_settlements
            .iter()
            .find(|slot| slot.request_index() == self.request_index)
            .and_then(|slot| slot.accounting().as_ref().err())
            .map(|error| error as &(dyn std::error::Error + 'static))
    }
}
impl RecordingPreparationFailure {
    /// The request item whose recording preparation was refused.
    #[implements("FR-621-AC-42")]
    pub fn request_index(&self) -> RequestIndex {
        self.request_index
    }
    /// The terminal records the run held when preparation was refused.
    #[implements("FR-621-AC-42")]
    pub fn records(&self) -> &[TerminalRecord] {
        &self.records
    }
    /// The recording settlements the run held when preparation was refused.
    #[implements("FR-621-AC-42")]
    pub fn recording_settlements(&self) -> &[super::RecordingSettlement] {
        &self.recording_settlements
    }
    /// Original owned read-preparation denial; accounting errors keep their
    /// independently retained original Err in the corresponding actual slot.
    pub fn native_prefix(&self) -> Option<&fsl_replay::NativeProtocolPrefixRefusal> {
        match &*self.source {
            RecordingPreparationSource::NativePrefix(source) => Some(source),
            RecordingPreparationSource::Recording(source) => source.native_prefix(),
            RecordingPreparationSource::Accounting => None,
        }
    }
}

/// Why no FR-621 document could be written.
#[derive(Debug, thiserror::Error)]
pub enum AnalyzeDocumentError {
    /// Original recording accounting and rows survive the writer refusal.
    #[error("{0}")]
    RecordingPreparation(#[from] RecordingPreparationFailure),
    /// Original native physical failure, retaining its available expression point.
    #[error("native construction failed: {0:?}")]
    NativeConstruction(Box<fsl_eval::simulation::model::ClauseOutcome>),
    /// Original native physical failure retained by a shared simulation finding.
    #[error("native construction failed: {0:?}")]
    NativeConstructionShared(std::sync::Arc<fsl_eval::simulation::model::ClauseOutcome>),
    /// The shared subject or source provision was refused before any item
    /// ran (FR-624).
    #[error(transparent)]
    Refused(Box<super::AnalyzeRefusal>),
    /// The actual runtime's reference catalog or output policy refused.
    #[error(transparent)]
    ReferenceOutput(Box<fsl_replay::ReferenceOutputError>),
    /// Native accounting retained its original warning-storage refusal.
    #[error(transparent)]
    Accounting(fsl_replay::outcome::accounting::AccountingError),
    /// The request output owner refused semantic-incomplete materialization.
    #[error("analyze output admission failed: {0:?}")]
    OutputAdmission(fsl_foundation::budget::OutputAdmissionFailure),
    /// The original typed failure from request-funded item, cause or path projection.
    #[error(transparent)]
    CauseCodec(#[from] fsl_replay::CauseCodecError),
    /// The strict outcome reader's original typed refusal.
    #[error(transparent)]
    OutcomeRead(#[from] fsl_replay::OutcomeReadError),
    /// A semantic-incomplete result reached output without its owner projection.
    #[error("semantic-incomplete projection is unavailable: {0:?}")]
    IncompleteProjection(fsl_foundation::semantic_incomplete::IncompleteProjectionState),
    /// A funded projection's native allocation failed.
    #[error("semantic-incomplete projection allocation failed: {requested}")]
    IncompleteProjectionAllocation {
        /// The size of the native allocation that failed.
        requested: usize,
    },
    /// A funded projection's native layout exceeded addressable capacity.
    #[error("semantic-incomplete projection capacity failed: {requested}")]
    IncompleteProjectionCapacity {
        /// The requested size that exceeded addressable capacity.
        requested: usize,
    },
    /// An internal fault stopped the run.
    #[error("the analyze run faulted")]
    Fault,
    /// A result node id could not be written in the document-held form.
    #[error(transparent)]
    Identity(#[from] HeldIdentityError),
    /// A temporal SMT outcome could not be joined with the negotiated run.
    #[error(transparent)]
    TemporalSmtOutcome(#[from] TemporalSmtOutcomeRefusal),
    /// A value bound, the storage owner, a cancellation or the deadline
    /// stopped the run's own admission work: a stop, never a fault.
    #[error("the analyze run stopped: {stop:?} ({record:?})")]
    Stopped {
        /// The typed kernel stop that produced the portable record; `None`
        /// when the stop reached analyze only as its record.
        stop: Option<filament_exact::Stop>,
        /// The request owner's portable record for the stop.
        record: Box<fsl_foundation::stop_record::StopRecord>,
    },
    /// A kernel operation of the run's own admission work refused for a
    /// reason that is not a bound stop: a semantic refusal or a physical
    /// allocation or capacity failure.
    #[error("an analyze kernel operation refused: {0:?}")]
    Kernel(filament_exact::Stop),
}

impl AnalyzeDocumentError {
    /// The cancellation or deadline that ended the run's own admission work,
    /// when that is what ended it.
    fn interruption(&self) -> Option<filament_exact::CancelCause> {
        let record = match self {
            Self::Stopped { record, .. } => record.as_ref(),
            Self::Refused(refusal) => match refusal.as_ref() {
                super::AnalyzeRefusal::ProtocolSelection { stop, .. } => stop.stop_record()?,
                _ => return None,
            },
            _ => return None,
        };
        fsl_foundation::stop_record::interruption(record)
    }
}

/// An item of a decoded request that no record settles yet (FR-620).
#[derive(Clone, Debug)]
pub struct OpenItem {
    request_index: RequestIndex,
    claim_name: Option<String>,
    /// Whether the item has an activation scope, so it carries FR-622's `axes`.
    scoped: bool,
}

impl OpenItem {
    /// The items `selections` requests, in request order.
    pub fn of_selections(selections: &[ItemSelection]) -> Vec<Self> {
        selections
            .iter()
            .enumerate()
            .map(|(position, selection)| Self {
                request_index: RequestIndex::new(position),
                claim_name: selection.claim.clone(),
                scoped: selection
                    .settlement_kind(None)
                    .is_some_and(has_activation_scope),
            })
            .collect()
    }

    /// `items` as open items; `None` when a selection stop stands for them.
    fn of_resolved(items: &[ResolvedItem]) -> Option<Vec<Self>> {
        items
            .iter()
            .enumerate()
            .map(|(position, item)| {
                let (claim_name, scoped) = match item {
                    ResolvedItem::SelectionStopped(..) => return None,
                    ResolvedItem::Claim(claim) | ResolvedItem::SettledClaim { claim, .. } => (
                        Some(claim.claim_name.clone()),
                        has_activation_scope(claim.item.kind),
                    ),
                    ResolvedItem::Settled {
                        claim_name, scoped, ..
                    } => (claim_name.clone(), *scoped),
                    ResolvedItem::Composition(composition) => {
                        (Some(composition.claim.claim_name.clone()), false)
                    }
                    ResolvedItem::Simulation(_) => (None, false),
                };
                Some(Self {
                    request_index: RequestIndex::new(position),
                    claim_name,
                    scoped,
                })
            })
            .collect()
    }
}

/// A simulation item `cause` stopped before it produced a document: it settles
/// `incomplete` beside the items already settled, which keep their records
/// (FR-276).
#[implements("FR-276-AC-4")]
fn interrupted_simulation(index: RequestIndex, cause: filament_exact::CancelCause) -> SettledItem {
    SettledItem {
        claim_name: None,
        scoped: false,
        record: TerminalRecord::open_item_stopped(index, super::interrupted_record(cause)),
    }
}

/// What a run has settled so far. The caller of a settlement holds it, so an
/// interrupt before the engines run loses none of the records (FR-276).
#[derive(Default)]
pub struct SettledLedger {
    /// The resolved items as open items, once resolution has completed.
    open: RefCell<Option<Vec<OpenItem>>>,
    /// The records settled without running.
    records: RefCell<BTreeMap<RequestIndex, SettledItem>>,
    observe_prove: bool,
    prove_inventory: RefCell<Option<prove_inventory::ProveInventory>>,
}

impl SettledLedger {
    /// Whether an interrupt can be settled from the ledger's own open items.
    #[must_use]
    pub fn holds_open_items(&self) -> bool {
        self.open
            .borrow()
            .as_ref()
            .is_some_and(|open| !open.is_empty())
    }

    /// Forget an abandoned attempt, before another resolves the request.
    pub fn clear(&self) {
        self.open.take();
        self.records.take();
        self.prove_inventory.take();
    }

    fn set_open(&self, items: &[ResolvedItem]) {
        *self.open.borrow_mut() = OpenItem::of_resolved(items);
    }

    fn keep(&self, item: SettledItem) {
        self.records
            .borrow_mut()
            .insert(item.record.request_index(), item);
    }

    fn contains(&self, index: RequestIndex) -> bool {
        self.records.borrow().contains_key(&index)
    }

    fn take_records(&self) -> BTreeMap<RequestIndex, SettledItem> {
        self.records.take()
    }
}

/// An item still to be processed, which may already carry its record.
trait Unprocessed {
    /// Move the record the item carries, if any, into `ledger`.
    fn keep(self, ledger: &SettledLedger);
}

impl Unprocessed for ResolvedItem {
    fn keep(self, ledger: &SettledLedger) {
        let item = match self {
            Self::Settled {
                claim_name,
                scoped,
                record,
            } => SettledItem {
                claim_name,
                scoped,
                record: *record,
            },
            Self::SettledClaim { claim, record } => SettledItem {
                scoped: has_activation_scope(claim.item.kind),
                claim_name: Some(claim.claim_name),
                record: *record,
            },
            Self::Composition(composition) => match composition.settled {
                Some(record) => SettledItem::echoed(*record),
                None => return,
            },
            Self::SelectionStopped(..) | Self::Claim(_) | Self::Simulation(_) => return,
        };
        ledger.keep(item);
    }
}

/// Items on their way to settlement. Whatever is still held when a stop
/// abandons them keeps its record in the ledger.
struct Held<'l, T: Unprocessed> {
    ledger: &'l SettledLedger,
    items: Vec<T>,
}

impl<'l, T: Unprocessed> Held<'l, T> {
    fn new(ledger: &'l SettledLedger, items: Vec<T>) -> Self {
        Self { ledger, items }
    }
}

impl<T: Unprocessed> Deref for Held<'_, T> {
    type Target = Vec<T>;

    fn deref(&self) -> &Vec<T> {
        &self.items
    }
}

impl<T: Unprocessed> DerefMut for Held<'_, T> {
    fn deref_mut(&mut self) -> &mut Vec<T> {
        &mut self.items
    }
}

impl<T: Unprocessed> Drop for Held<'_, T> {
    fn drop(&mut self) {
        for item in self.items.drain(..) {
            item.keep(self.ledger);
        }
    }
}

/// The FR-621 run of a decoded request that `cause` interrupted before any
/// engine ran: an item `ledger` holds a record for keeps it, and each other
/// item is `incomplete` with that cause (FR-620, FR-276). `items` are the
/// request's selections, used when the run stopped before resolution
/// completed.
///
/// # Errors
///
/// An output or internal failure of writing the document.
#[implements("FR-276-AC-1", "FR-276-AC-7", "FR-620-AC-21")]
pub fn settle_open_items(
    items: Vec<OpenItem>,
    cause: filament_exact::CancelCause,
    engines: &Engines,
    limits: &AnalyzeLimits,
    operation: fsl_replay::Operation,
    ledger: &SettledLedger,
) -> Result<SettledRun, AnalyzeDocumentError> {
    settle_open_items_after_interruption(
        items,
        super::interrupted_record(cause),
        engines,
        limits,
        operation,
        ledger,
    )
}

/// Settle an interrupted native run from its live ledger and original stop.
/// A stop whose locations need a checked graph cannot use this open-item writer.
#[doc(hidden)]
#[implements("FR-276-AC-1", "FR-276-AC-4")]
pub fn settle_open_items_after_interruption(
    items: Vec<OpenItem>,
    stop: fsl_foundation::stop_record::StopRecord,
    engines: &Engines,
    limits: &AnalyzeLimits,
    operation: fsl_replay::Operation,
    ledger: &SettledLedger,
) -> Result<SettledRun, AnalyzeDocumentError> {
    if fsl_foundation::stop_record::interruption(&stop).is_none() {
        return Err(AnalyzeDocumentError::Fault);
    }
    // The interruption is in the records. Writing them is bounded by the
    // run's value limits, not by the handle that already tripped.
    let bounds = filament_exact::Bounds::new(limits.value, filament_exact::Cancel::new());
    let exec = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    settle_open_items_with_stop(
        items,
        stop,
        registry_entries(engines),
        limits,
        operation,
        ledger,
        &exec,
    )
}

/// Settle open rows from a live ledger under the supplied writer owner.
/// Admission facts alone cannot restore a ledger lost with another process.
fn settle_open_items_with_stop(
    items: Vec<OpenItem>,
    stop: fsl_foundation::stop_record::StopRecord,
    registry: impl Iterator<Item = RegistryEntry>,
    limits: &AnalyzeLimits,
    operation: fsl_replay::Operation,
    ledger: &SettledLedger,
    exec: &EvalContext<'_>,
) -> Result<SettledRun, AnalyzeDocumentError> {
    // This writer has no graph for a stop's source location or stack.
    // Keep the original record whole or refuse the projection.
    if stop.location.is_some() || !stop.call_stack.is_empty() {
        return Err(AnalyzeDocumentError::Fault);
    }
    let open = ledger.open.take();
    // The ledger's own items number the records as they were settled. The
    // selections may not, so a record then has to name the same claim.
    let aligned = open.is_some();
    let mut kept = ledger.take_records();
    let settled = open
        .unwrap_or(items)
        .into_iter()
        .map(|item| {
            let kept = kept.remove(&item.request_index).filter(|kept| {
                aligned || (kept.claim_name.is_some() && kept.claim_name == item.claim_name)
            });
            let (scoped, record) = match kept {
                Some(kept) => (item.scoped || kept.scoped, kept.record),
                None => (
                    item.scoped,
                    TerminalRecord::open_item_stopped(item.request_index, stop.clone()),
                ),
            };
            (
                item.request_index,
                SettledItem {
                    claim_name: item.claim_name,
                    scoped,
                    record,
                },
            )
        })
        .collect();
    write_run(
        SettledParts {
            output_admission: fsl_foundation::budget::OutputAdmission::new(
                fsl_foundation::budget::OutputAdmissionLimits {
                    projected_nodes: limits.subject.emit.projected_nodes,
                },
            ),
            recording_settlements: Vec::new(),
            shared_recording_outputs: BTreeMap::new(),
            records: Vec::new(),
            diagnostic_items: Vec::new(),
            counterexamples: Vec::new(),
            details: Vec::new(),
            diagnostics: Vec::new(),
            item_diagnostics: BTreeMap::new(),
            protocol_conformance: BTreeMap::new(),
            precomputed_outcomes: BTreeMap::new(),
            graphs: super::DocumentGraphs::default().into(),
        },
        settled,
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        Vec::new(),
        registry,
        operation,
        limits,
        None,
        None,
        Some(exec),
    )
}

/// The settlement of a call of `function` whose `items` `cause` stopped
/// before any was negotiated: each is `incomplete` with that cause (FR-961).
///
/// # Errors
///
/// An output or internal failure of writing the document.
#[implements("FR-961-AC-5")]
pub fn settle_stopped_call(
    items: &[CallItem],
    function: &str,
    cause: filament_exact::CancelCause,
    engines: &Engines,
    limits: &AnalyzeLimits,
    operation: fsl_replay::Operation,
) -> Result<SettledRun, AnalyzeDocumentError> {
    let open = items
        .iter()
        .map(|item| OpenItem {
            request_index: item.request_index,
            claim_name: Some(function.to_owned()),
            scoped: false,
        })
        .collect();
    settle_open_items(
        open,
        cause,
        engines,
        limits,
        operation,
        &SettledLedger::default(),
    )
}

/// The document error of a kernel `stop` the run's own admission work met
/// under `exec`: the portable stop record, or the kernel refusal itself when
/// it is not a bound stop.
pub(super) fn stopped(exec: &EvalContext<'_>, stop: filament_exact::Stop) -> AnalyzeDocumentError {
    match exec.route().stop_record(stop.clone()) {
        Ok(record) => AnalyzeDocumentError::Stopped {
            stop: Some(stop),
            record,
        },
        Err(fsl_foundation::stop_record::NotAStop(stop)) => AnalyzeDocumentError::Kernel(stop),
    }
}

/// Retain a stop that reached analyze as its portable record; an
/// interruption keeps its kernel stop.
pub(super) fn stopped_record(
    record: Box<fsl_foundation::stop_record::StopRecord>,
) -> AnalyzeDocumentError {
    let cause = fsl_foundation::stop_record::interruption(&record);
    AnalyzeDocumentError::Stopped {
        stop: cause.map(|cause| filament_exact::Stop::Cancelled { cause }),
        record,
    }
}

/// The run's error for a subject admission that did not complete: a stop of
/// the request's bounds or cancel is that stop, never a refusal of the binding
/// (FR-624). A named search bound of admission stays an incomplete binding.
#[implements("FR-276-AC-7", "FR-286-AC-5")]
pub(super) fn binding_failure(
    exec: &EvalContext<'_>,
    failure: fsl_semantics::model::observation::AdmissionFailure,
) -> AnalyzeDocumentError {
    use fsl_semantics::model::observation::AdmissionFailure;
    match failure {
        AdmissionFailure::Stopped(stop) => stopped(exec, stop),
        AdmissionFailure::Recorded(record)
            if fsl_foundation::stop_record::is_interruption(&record) =>
        {
            stopped_record(Box::new(record))
        }
        failure => AnalyzeDocumentError::from(super::AnalyzeRefusal::Binding(failure)),
    }
}

/// The run's error for a temporal SMT query encoding refusal: its stop when
/// the encoding stopped, else a fault.
fn smt_encoding_failure(
    exec: &EvalContext<'_>,
    refusal: fsl_replay::SmtEncodingRefusal,
) -> AnalyzeDocumentError {
    match refusal {
        fsl_replay::SmtEncodingRefusal::Stopped(record) => stopped_record(Box::new(record)),
        _ => AnalyzeDocumentError::Fault,
    }
}

fn bounded_overlay_encoding_failure(
    exec: &EvalContext<'_>,
    request_index: RequestIndex,
    refusal: fsl_replay::SmtEncodingRefusal,
) -> AnalyzeDocumentError {
    use fsl_eval::smt::{Measure, Refusal, SmtEncodingRefusal};
    use fsl_foundation::stop_record::{StopNeeded, StopUnit};
    match refusal {
        SmtEncodingRefusal::Stopped(record) => stopped_record(Box::new(record)),
        SmtEncodingRefusal::Allocation { requested } => stopped(
            exec,
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: requested,
            }),
        ),
        SmtEncodingRefusal::Fault(_) => AnalyzeDocumentError::Fault,
        SmtEncodingRefusal::Refused(
            Refusal::SubjectAdmission(failure) | Refusal::ConflictingIdentity(failure),
        ) => binding_failure(exec, *failure),
        SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure,
            value,
            limit,
            setting,
        }) => {
            let Some(setting) = fsl_replay::ModelCheckLimit::from_setting_name(setting) else {
                return AnalyzeDocumentError::Fault;
            };
            let unit = if measure == Measure::ScriptBytes {
                StopUnit::Bytes
            } else {
                StopUnit::Count
            };
            stopped_record(Box::new(setting.stop_record(
                limit,
                Some(StopNeeded {
                    amount: filament_exact::Needed::Exact(value),
                    unit,
                }),
            )))
        }
        refusal => TemporalSmtOutcomeRefusal::LegacyBoundedModel {
            request_index,
            refusal: Box::new(refusal),
        }
        .into(),
    }
}

/// The `role` occurrence `ordinal` of `node`, its role and origin retained
/// under `exec`'s bounds and storage owner.
pub(super) fn occurrence_key(
    node: NodeKey,
    role: &str,
    ordinal: u64,
    exec: &EvalContext<'_>,
) -> Result<OccurrenceKey, filament_exact::Stop> {
    let role = filament_exact::Role::construct(role.to_owned(), exec.bounds(), exec.builder())?;
    let origin = filament_exact::Origin::construct(role, ordinal);
    Ok(OccurrenceKey::new(node, origin))
}

impl From<super::AnalyzeRefusal> for AnalyzeDocumentError {
    fn from(refusal: super::AnalyzeRefusal) -> Self {
        Self::Refused(Box::new(refusal))
    }
}

/// Retain the native error from the request-funded item projection boundary.
#[implements("FR-286-AC-21")]
#[implements("FR-621-AC-17")]
fn outcome_item_document_error(error: fsl_replay::OutcomeItemError) -> AnalyzeDocumentError {
    match error {
        fsl_replay::OutcomeItemError::CauseProjection(original) => match original {
            fsl_replay::CauseCodecError::OutputAdmission(failure) => {
                AnalyzeDocumentError::OutputAdmission(failure)
            }
            original => AnalyzeDocumentError::CauseCodec(original),
        },
        fsl_replay::OutcomeItemError::PathComparison(original) => {
            AnalyzeDocumentError::from(super::AnalyzeRefusal::ProtocolComparison(
                fsl_replay::ReplayRefusal::RuntimeValuePathComparison(original),
            ))
        }
        fsl_replay::OutcomeItemError::MissingCounterexample
        | fsl_replay::OutcomeItemError::CounterexampleAssociation
        | fsl_replay::OutcomeItemError::CounterexampleBodyMismatch
        | fsl_replay::OutcomeItemError::Unspelled(_) => AnalyzeDocumentError::Fault,
    }
}

/// Why a request-indexed temporal SMT outcome could not be applied.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TemporalSmtOutcomeRefusal {
    /// More than one cvc5 outcome names the same request index.
    #[error("duplicate temporal SMT outcome for request {request_index:?}")]
    DuplicateRequestIndex {
        /// The duplicated request index.
        request_index: RequestIndex,
    },
    /// An outcome names no negotiated request.
    #[error("temporal SMT outcome names unknown request {request_index:?}")]
    UnknownRequestIndex {
        /// The request index absent from the negotiated run.
        request_index: RequestIndex,
    },
    /// A negotiated request index identifies more than one item.
    #[error("request index {request_index:?} identifies multiple items")]
    AmbiguousRequestIndex {
        /// The ambiguous request index.
        request_index: RequestIndex,
    },
    /// An outcome names a negotiated request that is not temporal satisfaction.
    #[error("request {request_index:?} is not a temporal SMT item")]
    NotTemporalRequest {
        /// The request index for the other item kind.
        request_index: RequestIndex,
    },
    /// One request carries more than one Z3 run.
    #[error("request {request_index:?} carries multiple Z3 runs")]
    MultipleCrossCheckRuns {
        /// The request index with multiple runs.
        request_index: RequestIndex,
    },
    /// A temporal SMT outcome carries a cross-check from a tool other than Z3.
    #[error("request {request_index:?} cross-check tool {tool:?} is not z3")]
    UnexpectedCrossCheckTool {
        /// The request index with the unexpected cross-check tool.
        request_index: RequestIndex,
        /// The tool name supplied by the cross-check evidence.
        tool: String,
    },
    /// The optional FR-314 settlement is inconsistent with its temporal SMT result.
    #[error("request {request_index:?} has invalid SMT proof settlement evidence")]
    InvalidProofSettlement {
        /// The request index with inconsistent proof evidence.
        request_index: RequestIndex,
    },
    /// The original bounded model refused the legacy proof query.
    #[error("request {request_index:?} has no legacy bounded SMT query: {refusal}")]
    LegacyBoundedModel {
        /// The original negotiated item index.
        request_index: RequestIndex,
        /// The legacy encoding's original refusal and locus.
        refusal: Box<fsl_replay::SmtEncodingRefusal>,
    },
    /// The cross-check table refuses the primary result and run.
    #[error("request {request_index:?} cross-check was refused: {refusal}")]
    CrossCheckRefused {
        /// The request index whose table row was refused.
        request_index: RequestIndex,
        /// Why FR-290 refused the primary result and cross-check pair.
        refusal: CrossCheckRefusal,
    },
    /// A non-proof status did not match the FSL-owned primary record.
    #[error("request {request_index:?} has no matching primary for solver status {status:?}")]
    NonProofPrimaryMismatch {
        /// The request index whose record did not match the observed status.
        request_index: RequestIndex,
        /// The observed solver status.
        status: SolverStatus,
    },
    /// FR-290 refused a cross-check beside a non-proof status.
    #[error("request {request_index:?} solver status {status:?} was refused by FR-290: {refusal}")]
    NonProofCrossCheckRefused {
        /// The request index whose table row was refused.
        request_index: RequestIndex,
        /// The observed solver status, preserved for the caller.
        status: SolverStatus,
        /// Why FR-290 refused the primary result and cross-check pair.
        refusal: CrossCheckRefusal,
    },
}

/// Negotiate `run`'s items with `negotiate`, analyze them under `owner`
/// and write FR-621's `filament-outcome/1` document with its FR-285 exit
/// code.
///
/// # Errors
///
/// [`AnalyzeDocumentError::Refused`] for a whole-request refusal (the
/// caller writes FR-624's refusal document), and
/// [`AnalyzeDocumentError::Fault`] for an internal fault.
pub fn analyze_document(
    run: AnalyzeRun<'_>,
    negotiate: &mut dyn Negotiate,
    owner: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<(Value, u8), AnalyzeDocumentError> {
    settle_run(run, negotiate, owner).map(|settled| (settled.document, settled.exit_code))
}

/// Write an FR-621 document with cvc5 temporal SMT outcomes.
///
/// Outcomes are joined to the run by request index. FSL keeps its own primary
/// record for non-certificate outcomes; a supplied certificate settlement
/// adds checker metadata. The writer applies each outcome's Z3 run, or an
/// explicit absent run when the list is empty, through FR-290-AC-16.
/// A conclusive bounded proof also requires a legacy FR-315 query of the
/// admitted item, rendered under its original limits on the caller's owner.
///
/// # Errors
///
/// As [`analyze_document`], and [`AnalyzeDocumentError::TemporalSmtOutcome`]
/// when an outcome duplicates or does not match a negotiated temporal item,
/// carries multiple cross-check runs, or the FR-290 table refuses the run.
#[implements("FR-290-AC-16")]
pub fn analyze_document_with_temporal_smt_outcomes(
    run: AnalyzeRun<'_>,
    negotiate: &mut dyn Negotiate,
    owner: &mut fsl_eval::context::EvalContext<'_>,
    evidence: Vec<TemporalSmtOutcomeEvidence>,
) -> Result<(Value, u8), AnalyzeDocumentError> {
    settle_run_with_temporal_smt_outcomes(run, negotiate, owner, evidence)
        .map(|settled| (settled.document, settled.exit_code))
}

/// One FR-635 `registry` entry: a registered backend and its FSpec FR-331
/// tool record.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RegistryEntry {
    /// The backend.
    pub backend: BackendId,
    /// Its tool record.
    pub tool: super::BackendTool,
}

fn registry_entries(engines: &Engines) -> impl Iterator<Item = RegistryEntry> + '_ {
    engines.tools().map(|(descriptor, tool)| RegistryEntry {
        backend: descriptor.id().clone(),
        tool: tool.clone(),
    })
}

impl RegistryEntry {
    /// Read the closed native registry entry and its nonempty tool labels.
    ///
    /// # Errors
    /// Returns the original member/type refusal or a tool-label refusal.
    #[implements("FR-621-AC-34")]
    pub fn read(value: &Value) -> Result<Self, serde_json::Error> {
        #[derive(serde::Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Tool {
            name: String,
            version: String,
        }
        #[derive(serde::Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Entry {
            backend: String,
            tool: Tool,
        }
        let entry: Entry = serde_json::from_value(value.clone())?;
        let tool = super::BackendTool::new(entry.tool.name, entry.tool.version)
            .map_err(<serde_json::Error as serde::de::Error>::custom)?;
        Ok(Self {
            backend: BackendId::new(entry.backend),
            tool,
        })
    }

    /// The entry's `{backend, tool}` wire spelling.
    pub fn wire(&self) -> Value {
        json!({"backend": self.backend.as_str(),
            "tool": {"name": self.tool.name(), "version": self.tool.version()}})
    }
}

/// What [`settle_run`] settled: the typed records and reproduced
/// counterexamples, each item's FR-621 entry, the registry, the FR-621
/// document over them and its FR-285 exit code.
pub struct SettledRun {
    /// The recording-item settlements, with their accounting and assessments.
    pub recording_settlements: Vec<super::RecordingSettlement>,
    /// One terminal record per item, in request-index order.
    pub records: Vec<TerminalRecord>,
    /// Exactly one reproduced counterexample per `refuted` record.
    pub counterexamples: Vec<super::ItemCounterexample>,
    /// FR-635's registry, sorted by backend.
    pub registry: Vec<RegistryEntry>,
    /// The FR-621 document.
    pub document: Value,
    /// The owning outcome category, retained before JSON encoding.
    pub category: Category,
    /// The most severe item's FR-285 exit code; 0 with no item.
    pub exit_code: u8,
    output_admission: fsl_foundation::budget::OutputAdmission,
    replay: fsl_replay::ReplayLimits,
    diagnostic_grant: Option<fsl_foundation::budget::DiagnosticGrant>,
    diagnostic_items: Vec<fsl_replay::DiagnosticItemContext>,
}

impl SettledRun {
    /// Each item's FR-621 entry, in request-index order.
    pub fn items(&self) -> &[Value] {
        self.document["items"].as_array().map_or(&[], Vec::as_slice)
    }

    /// Move the item entries out for a caller that publishes its own document.
    pub fn take_items(&mut self) -> Vec<Value> {
        self.document
            .get_mut("items")
            .and_then(Value::as_array_mut)
            .map(std::mem::take)
            .unwrap_or_default()
    }

    /// The effective replay input ceiling for this native outcome.
    #[doc(hidden)]
    pub fn replay_input_bytes(&self) -> u64 {
        self.replay.input_bytes
    }

    /// Strict-read this run's outcome bytes under its original replay limits.
    ///
    /// # Errors
    /// Preserves the outcome reader's canonical, schema and diagnostic refusals.
    #[implements("FSpec-FR-331-AC-81", "FSpec-FR-833-AC-20")]
    pub fn read_outcome(
        &self,
        bytes: &[u8],
    ) -> Result<fsl_replay::OutcomeDocumentRead, fsl_replay::OutcomeReadError> {
        match self.diagnostic_grant.as_ref() {
            Some(grant) => fsl_replay::outcome::read_outcome_document_with_diagnostics(
                bytes,
                self.replay,
                &fsl_replay::DiagnosticReadContext {
                    grant: Some(grant),
                    items: &self.diagnostic_items,
                },
            ),
            None => fsl_replay::outcome::read_outcome_document_bounded(bytes, self.replay),
        }
    }
}

/// Negotiate `run`'s items with `negotiate`, run them under `owner`
/// (sending each external provider its one request after every item is
/// negotiated, FR-950) and settle each as one record: the one settlement
/// path `analyze` and `run` share (FR-961, FR-963).
///
/// # Errors
///
/// As [`analyze_document`].
pub fn settle_run(
    run: AnalyzeRun<'_>,
    negotiate: &mut dyn Negotiate,
    owner: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<SettledRun, AnalyzeDocumentError> {
    settle_run_for_operation(
        run,
        negotiate,
        owner,
        Vec::new(),
        fsl_replay::Operation::Analyze,
        &|_| None,
    )
}

/// [`settle_run`] with the `prove` operation identity and its shared
/// `aggregate`/`registry` outcome members.
#[implements("FSpec-FR-833-AC-1")]
pub fn settle_prove_run(
    run: AnalyzeRun<'_>,
    negotiate: &mut dyn Negotiate,
    owner: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<SettledRun, AnalyzeDocumentError> {
    settle_run_for_operation(
        run,
        negotiate,
        owner,
        Vec::new(),
        fsl_replay::Operation::Prove,
        &|_| None,
    )
}

/// [`settle_run`] with cvc5 temporal SMT outcomes supplied by request index.
/// The request-indexed entries are the exact temporal SMT outcomes the caller
/// received; ordinary temporal engine results are absent from this slice.
/// Conclusive bounded evidence requires a successful FR-315 legacy query of
/// the admitted item. An incomplete or failed primary remains authoritative.
///
/// # Errors
///
/// Returns [`AnalyzeDocumentError::TemporalSmtOutcome`] when the outcome
/// collection is duplicated, does not bind to a temporal item, contains
/// multiple Z3 runs for one item, names a tool other than `z3`, or the FR-290
/// table refuses a run.
#[implements("FR-290-AC-16")]
#[implements("FR-620-AC-17")]
pub fn settle_run_with_temporal_smt_outcomes(
    run: AnalyzeRun<'_>,
    negotiate: &mut dyn Negotiate,
    owner: &mut fsl_eval::context::EvalContext<'_>,
    evidence: Vec<TemporalSmtOutcomeEvidence>,
) -> Result<SettledRun, AnalyzeDocumentError> {
    settle_run_for_operation(
        run,
        negotiate,
        owner,
        evidence,
        fsl_replay::Operation::Analyze,
        &|_| None,
    )
}

/// Settle an analyze or prove route with the frontend's original deadline
/// sampled at each item decision, using the caller's request context.
pub fn settle_run_with_checkpoint<'a>(
    run: AnalyzeRun<'a>,
    negotiate: &mut dyn Negotiate,
    owner: &mut fsl_eval::context::EvalContext<'_>,
    operation: fsl_replay::Operation,
    checkpoint: super::ItemCheckpoint<'a>,
) -> Result<SettledRun, AnalyzeDocumentError> {
    settle_run_for_operation(run, negotiate, owner, Vec::new(), operation, checkpoint)
}

#[implements("FR-620-AC-18")]
fn settle_run_for_operation<'a>(
    run: AnalyzeRun<'a>,
    negotiate: &mut dyn Negotiate,
    owner: &mut fsl_eval::context::EvalContext<'_>,
    evidence: Vec<TemporalSmtOutcomeEvidence>,
    operation: fsl_replay::Operation,
    checkpoint: super::ItemCheckpoint<'a>,
) -> Result<SettledRun, AnalyzeDocumentError> {
    let ledger = SettledLedger::default();
    let (engines, limits) = (run.engines, run.limits);
    let settled = with_settlement(
        run.into(),
        negotiate,
        owner,
        evidence,
        operation,
        None,
        None,
        checkpoint,
        &ledger,
        |_, _, _, _, _, _, _, _, execute| execute(None, None, None),
    )
    .and_then(std::convert::identity);
    match settled {
        Err(error) if ledger.holds_open_items() => match error.interruption() {
            Some(cause) => {
                settle_open_items(Vec::new(), cause, engines, &limits, operation, &ledger)
            }
            None => Err(error),
        },
        settled => settled,
    }
}

/// Visit an admitted and negotiated source analyze operation before any engine runs.
///
/// `registry` is the registry used to resolve `run.items`. The callback owns a
/// one-shot execution continuation; its output may retain a caller's own typed error.
/// The borrowed original operation remains alive through the callback.
///
/// # Errors
/// Returns the original admission or negotiation refusal before visiting the operation.
#[implements("FR-620-AC-18")]
#[implements("FR-620-AC-19", "FR-620-AC-20")]
#[implements("FR-620-AC-17")]
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
pub fn with_admitted_analyze<'a, R>(
    run: AnalyzeRun<'a>,
    registry: &'a Registry,
    negotiate: &mut dyn Negotiate,
    owner: &mut fsl_eval::context::EvalContext<'_>,
    visit: impl FnOnce(AdmittedAnalyze<'_, AnalyzeDocumentError>) -> R,
) -> Result<R, AnalyzeDocumentError> {
    let ledger = SettledLedger::default();
    with_admitted_analyze_and_checkpoint(run, registry, negotiate, owner, &|_| None, &ledger, visit)
}

/// Admit an analyze operation and retain its frontend item checkpoint through
/// the original one-shot execution.
pub fn with_admitted_analyze_and_checkpoint<'a, R>(
    run: AnalyzeRun<'a>,
    registry: &'a Registry,
    negotiate: &mut dyn Negotiate,
    owner: &mut fsl_eval::context::EvalContext<'_>,
    checkpoint: super::ItemCheckpoint<'a>,
    ledger: &'a SettledLedger,
    visit: impl FnOnce(AdmittedAnalyze<'_, AnalyzeDocumentError>) -> R,
) -> Result<R, AnalyzeDocumentError> {
    with_admitted_source_and_checkpoint(
        run,
        registry,
        negotiate,
        owner,
        fsl_replay::Operation::Analyze,
        None,
        checkpoint,
        ledger,
        visit,
    )
}

/// Retain the original checked source selection and strict read for the command's
/// contextual outcome read. Both Analyze and Prove use the same admission.
#[doc(hidden)]
#[implements("FR-621-AC-48")]
#[allow(clippy::too_many_arguments)]
pub fn with_admitted_source_and_checkpoint<'a, R>(
    run: AnalyzeRun<'a>,
    registry: &'a Registry,
    negotiate: &mut dyn Negotiate,
    owner: &mut fsl_eval::context::EvalContext<'_>,
    operation: fsl_replay::Operation,
    source_catalog: Option<&'a fsl_semantics::library::bundle::DefinitionCatalog>,
    checkpoint: super::ItemCheckpoint<'a>,
    ledger: &'a SettledLedger,
    visit: impl FnOnce(AdmittedAnalyze<'_, AnalyzeDocumentError>) -> R,
) -> Result<R, AnalyzeDocumentError> {
    with_admitted_source_and_checkpoint_with_native_kernel_compiler(
        run,
        registry,
        negotiate,
        owner,
        operation,
        source_catalog,
        checkpoint,
        ledger,
        None,
        visit,
    )
}

/// Admit a checked source and optionally install the caller-selected native
/// successor compiler on its model input before model preparation.
#[doc(hidden)]
#[allow(clippy::too_many_arguments)]
pub fn with_admitted_source_and_checkpoint_with_native_kernel_compiler<'a, R>(
    run: impl Into<SourceRunAdmission<'a>>,
    registry: &'a Registry,
    negotiate: &mut dyn Negotiate,
    owner: &mut fsl_eval::context::EvalContext<'_>,
    operation: fsl_replay::Operation,
    source_catalog: Option<&'a fsl_semantics::library::bundle::DefinitionCatalog>,
    checkpoint: super::ItemCheckpoint<'a>,
    ledger: &'a SettledLedger,
    native_kernel_compiler: Option<std::sync::Arc<dyn fsl_eval::simulation::NativeKernelCompiler>>,
    visit: impl FnOnce(AdmittedAnalyze<'_, AnalyzeDocumentError>) -> R,
) -> Result<R, AnalyzeDocumentError> {
    let run = run.into();
    let source_owner = run.run.package;
    let certification = run.run.certification;
    let cancel = owner.bounds().cancel().clone();
    with_settlement(
        run,
        negotiate,
        owner,
        Vec::new(),
        operation,
        source_catalog,
        native_kernel_compiler,
        checkpoint,
        ledger,
        |selected,
         requests,
         claim_names,
         routes,
         required,
         source_read,
         source_authored_induction_handoff,
         reference_budget,
         execute| {
            visit(AdmittedAnalyze::new(
                AnalyzeSelection {
                    registry,
                    source_read,
                    source_authored_induction_handoff: Some(source_authored_induction_handoff),
                    selected,
                    requests,
                    claim_names,
                    routes,
                    required,
                    reference_budget: Some(reference_budget),
                    cancel: Some(cancel.clone()),
                    source_owner: Some(source_owner),
                    admitted_owner: None,
                    certification,
                },
                execute,
            ))
        },
    )
}

#[implements("FR-620-AC-18")]
#[implements("FR-620-AC-19")]
#[implements("FR-286-AC-40", "FR-940-AC-61")]
#[implements("FR-620-AC-17")]
#[implements("FR-620-AC-22")]
#[implements("FR-507-AC-1", "FR-627-AC-4")]
#[implements("FR-290-AC-16")]
#[implements("FR-255-AC-71", "FSpec-FR-331-AC-75")]
#[implements("FR-281-AC-28")]
#[allow(clippy::too_many_arguments)]
fn with_settlement<'a, R>(
    admission: SourceRunAdmission<'a>,
    negotiate: &mut dyn Negotiate,
    owner: &'a mut fsl_eval::context::EvalContext<'_>,
    evidence: Vec<TemporalSmtOutcomeEvidence>,
    operation: fsl_replay::Operation,
    source_catalog: Option<&'a fsl_semantics::library::bundle::DefinitionCatalog>,
    native_kernel_compiler: Option<std::sync::Arc<dyn fsl_eval::simulation::NativeKernelCompiler>>,
    checkpoint: super::ItemCheckpoint<'a>,
    ledger: &'a SettledLedger,
    visit: impl FnOnce(
        Vec<(RequestIndex, BackendId, bool)>,
        Vec<Value>,
        Vec<String>,
        BTreeMap<RequestIndex, super::ItemRoute>,
        BTreeMap<RequestIndex, bool>,
        Option<&fsl_package::AdmittedPackageRead<'_>>,
        &dyn crate::provider::SourceAuthoredInductionHandoff,
        fsl_eval::simulation::model::ReferenceBudget,
        admitted::ExecuteAnalyze<'_, AnalyzeDocumentError>,
    ) -> R,
) -> Result<R, AnalyzeDocumentError> {
    let cancel = owner.bounds().cancel().clone();
    let SourceRunAdmission { run, facts: invocation_facts } = admission;
    let AnalyzeRun {
        package,
        binding,
        provision,
        items,
        engines,
        limits,
        certification,
        evidence_mode,
        selections,
        invocation,
        source_observation,
    } = run;
    ledger.clear();
    ledger.set_open(&items);
    ledger.retain_prove_inventory(&items, owner, |claim| {
        package.checker_record().owning_model(claim.node())
    })?;
    let items = Held::new(ledger, items);
    owner.poll().map_err(stopped_record)?;
    if invocation_facts.is_none() {
        limits
            .engines
            .admit_source_items(package, &binding, selections, &items)
            .map_err(AnalyzeDocumentError::from)?;
    }
    refuse_clock_claim_items(package, &items)?;
    // The source run's own route funds package read and later normalization.
    let mut exec = owner;
    let source_read = crate::provider::read_package_with_graph(
        package,
        binding.packages,
        limits.subject.emit,
        limits.read,
        &super::clause_item::clock_selections(package, &provision),
        &cancel,
    );
    let source_read = match source_read {
        (Err(crate::provider::NotAdmitted::Refused(refusal)), _) => {
            return Err(AnalyzeDocumentError::from(super::AnalyzeRefusal::Package(
                refusal,
            )));
        }
        (Err(crate::provider::NotAdmitted::Stopped(stop)), _) => {
            return Err(analysis_failure(exec, stop.into_stage()));
        }
        (Err(crate::provider::NotAdmitted::EmitterCancelled(cause)), _) => {
            return Err(source_emitter_cancelled_error(cause));
        }
        read => read,
    };
    // Reduction admission and later settlement share the original prepared
    // owners and native-join allowance, after the native package admission.
    let mut analysis = super::RunInput::source(package);
    if let Some(compiler) = native_kernel_compiler {
        analysis.model = analysis
            .model
            .with_native_kernel_compiler(compiler)
            .with_independent_evidence(evidence_mode.is_checked());
    }
    analysis.invocation = invocation.clone();
    analysis.source_observation = source_observation.clone();
    let reference_budget = (
        std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
            exec.bounds(),
            exec.builder(),
        )),
        super::reference_output::identity_limits(&limits),
    );
    analysis.model = analysis
        .model
        .with_reference_budget(reference_budget.0.clone(), reference_budget.1);
    // Model normalization continues under the same request route.
    analysis
        .model
        .prepare_normalized_models(
            binding.packages,
            limits.subject.normalization,
            exec.bounds(),
            exec.builder(),
        )
        .map_err(|failure| binding_failure(exec, failure))?;
    let invocation_facts = match invocation_facts {
        Some(facts) => facts,
        None => {
            let facts = super::request::InvocationFacts::of(package, &analysis.model, &binding, &items);
            super::request::validate_invocation_references(
                facts.requires_invocation(), invocation.as_ref(), source_observation.as_ref(),
            ).map_err(AnalyzeDocumentError::from)?;
            facts
        }
    };
    let Negotiation {
        components,
        gates,
        negotiated,
        unrouted_items,
        placeholders,
        echoes,
        simulations,
    } = negotiate_items(
        items,
        negotiate,
        &ItemReads {
            admit: &|item, exec| admit_reductions(&analysis.model, &binding, &limits, item, exec),
            extent: &|item, _| {
                source_request_extent(package, item).map_err(|_| AnalyzeDocumentError::Fault)
            },
            owner: &|claim| {
                package
                    .checker_record()
                    .owning_model(claim.node())
                    .map(str::to_owned)
            },
            family: &|kind, claim| crate::claim_family::claim_family(package, kind, claim),
            engines: limits.engines,
            registrations: engines,
            operation,
        },
        &mut *exec,
    )?;
    let echoes = composition_native::bind_policies(echoes, certification);
    let mut indexed_evidence = BTreeMap::new();
    for evidence in evidence {
        let index = evidence.request_index();
        if indexed_evidence.insert(index, evidence).is_some() {
            return Err(TemporalSmtOutcomeRefusal::DuplicateRequestIndex {
                request_index: index,
            }
            .into());
        }
    }
    for (index, evidence) in &indexed_evidence {
        let matching_items: Vec<_> = negotiated
            .iter()
            .filter(|item| item.item.request_index == *index)
            .collect();
        match matching_items.as_slice() {
            [] => {
                return Err(TemporalSmtOutcomeRefusal::UnknownRequestIndex {
                    request_index: *index,
                }
                .into());
            }
            [item] if item.item.kind != Capability::TemporalSatisfaction => {
                return Err(TemporalSmtOutcomeRefusal::NotTemporalRequest {
                    request_index: *index,
                }
                .into());
            }
            [_] => {}
            _ => {
                return Err(TemporalSmtOutcomeRefusal::AmbiguousRequestIndex {
                    request_index: *index,
                }
                .into());
            }
        }
        if evidence.cross_check_runs().len() > 1 {
            return Err(TemporalSmtOutcomeRefusal::MultipleCrossCheckRuns {
                request_index: *index,
            }
            .into());
        }
        let tool = evidence.cross_check_runs().first().map(|run| match run {
            CrossCheckRun::Ran(cross_check) => &cross_check.tool,
            CrossCheckRun::Absent { tool } => tool,
        });
        if let Some(tool) = tool {
            if SmtCrossCheckTool::from_name(tool).is_none() {
                return Err(TemporalSmtOutcomeRefusal::UnexpectedCrossCheckTool {
                    request_index: *index,
                    tool: tool.clone(),
                }
                .into());
            }
        }
    }
    let facts = admitted::selection_facts(&negotiated, &echoes, |claim| {
        !binding.initial.is_empty() && super::EngineBounds::source_invariant(package, claim)
    });
    let (_, admitted_routes) = negotiated_routes(&negotiated, &unrouted_items, engines);
    // FR-1044: each component item runs over the checked package of its
    // component, a dependency of the request's package.
    let components = components
        .into_iter()
        .map(|(index, identity)| {
            fsl_semantics::library::LibraryName::new(&identity)
                .ok()
                .and_then(|library| package.dependencies().get(&library).cloned())
                .map(|component| (index, component))
                .ok_or_else(|| AnalyzeDocumentError::Fault)
        })
        .collect::<Result<BTreeMap<_, _>, _>>()?;
    let negotiated = &negotiated;
    let binding = &binding;
    let provision = &provision;
    super::request::with_analyze_bound(
        analysis,
        binding,
        provision,
        negotiated,
        &components,
        super::request::AnalyzeExecution {
            engines,
            limits: &limits,
            cancel: &cancel,
            certification,
            evidence_mode,
            source_read: Some(source_read),
            source_catalog,
            invocation_facts: Some(invocation_facts),
            checkpoint,
        },
        |source_read, source_authored_induction_handoff, source_input, analyze| {
            let mut execute_exec = &mut *exec;
            let execution_cancel = cancel.clone();
            let execute: admitted::ExecuteAnalyze<'_, AnalyzeDocumentError> = Box::new(move |mut walk, observer, phases| {
                let mut outcome = analyze(observer, phases)
                    .map_err(|failure| analysis_failure(&*execute_exec, failure))?
                    .into_value();
                let mut output_admission = outcome.output_admission.into_inner();
                // The evidence slice names exactly the cvc5 temporal SMT outcomes. Validate
                // and prepare every replacement before changing any analyzer record.
                let mut records = std::mem::take(&mut outcome.records)
                    .into_iter().map(Some).collect::<Vec<_>>();
                let mut checker_updates = BTreeSet::new();
                for (index, evidence) in indexed_evidence {
                    let matching_items: Vec<_> = negotiated
                        .iter()
                        .filter(|item| item.item.request_index == index)
                        .collect();
                    let [matching_item] = matching_items.as_slice() else {
                        if matching_items.len() > 1 {
                            return Err(TemporalSmtOutcomeRefusal::AmbiguousRequestIndex {
                                request_index: index,
                            }
                            .into());
                        }
                        return Err(TemporalSmtOutcomeRefusal::UnknownRequestIndex {
                            request_index: index,
                        }
                        .into());
                    };
                    if matching_item.item.kind != Capability::TemporalSatisfaction {
                        return Err(TemporalSmtOutcomeRefusal::NotTemporalRequest {
                            request_index: index,
                        }
                        .into());
                    }
                    if evidence.cross_check_runs().len() > 1 {
                        return Err(TemporalSmtOutcomeRefusal::MultipleCrossCheckRuns {
                            request_index: index,
                        }
                        .into());
                    }
                    if ledger.contains(index) || placeholders.contains_key(&index)
                        || unrouted_items.contains(&index)
                        || matching_item.item.claim != *evidence.claim()
                        || matching_item.disposition.target().map(|target| target.id())
                            != Some(evidence.backend())
                    {
                        return Err(AnalyzeDocumentError::Fault);
                    }
                    let ItemForm::Temporal(temporal) = matching_item
                        .item
                        .form
                        .as_ref()
                        .ok_or(AnalyzeDocumentError::Fault)?
                    else {
                        return Err(TemporalSmtOutcomeRefusal::NotTemporalRequest {
                            request_index: index,
                        }
                        .into());
                    };
                    let clock_selections = super::clause_item::clock_selections(package, provision);
                    let encoding = temporal.smt_encoding.unwrap_or_default();
                    if evidence.item_kind() != temporal.item_kind
                        || evidence.temporal_clock_selections() != clock_selections
                        || evidence.smt_encoding() != &encoding
                    {
                        return Err(AnalyzeDocumentError::Fault);
                    }
                    let base_position = records.iter()
                        .position(|record| record.as_ref().is_some_and(|record| record.request_index() == index))
                        .ok_or(AnalyzeDocumentError::Fault)?;
                    if records.iter().filter_map(Option::as_ref)
                        .filter(|record| record.request_index() == index)
                        .count()
                        != 1
                        || outcome
                            .details
                            .iter()
                            .filter(|detail| detail.request_index == index)
                            .count()
                            != 1
                    {
                        return Err(AnalyzeDocumentError::Fault);
                    }

                    let mut subject = fsl_eval::model_subject::ModelSubject {
                        simulation: super::request::simulation(&source_input, binding, &limits),
                        proof_bounds: temporal
                            .proof_bounds
                            .iter()
                            .map(|bound| {
                                bound.checked_copy(execute_exec.bounds(), execute_exec.builder())
                            })
                            .collect::<Result<Vec<_>, _>>()
                            .map_err(|stop| stopped(&*execute_exec, stop))?,
                    };
                    if fsl_replay::SubjectIdentity::of(
                        &subject,
                        execute_exec.bounds(),
                        execute_exec.builder(),
                    )
                    .map_err(|stop| stopped(&*execute_exec, stop))?
                        != *evidence.subject()
                    {
                        return Err(AnalyzeDocumentError::Fault);
                    }

                    let proof_basis = evidence.conclusive_proof_basis();
                    if matches!(proof_basis, Some(fsl_replay::SmtProofBasis::BoundedComplete { .. }))
                        && records[base_position].as_ref().is_some_and(|base| {
                            matches!(base.value().category(), Category::Incomplete | Category::InternalFailure)
                        })
                    {
                        continue;
                    }

                    let base_record = records[base_position].take()
                        .ok_or(AnalyzeDocumentError::Fault)?;
                    let backend = evidence.backend().clone();
                    let non_proof_status = evidence.non_proof_status();
                    let (settlement, cross_check_runs) = evidence.into_settlement_and_runs();
                    let mut record = if let Some(settlement) = settlement {
                        if settlement.cross_check().is_some() {
                            return Err(TemporalSmtOutcomeRefusal::InvalidProofSettlement {
                                request_index: index,
                            }
                            .into());
                        }
                        let certified = settlement.checker() == Some(fsl_replay::CertificateChecker::SmtProof);
                        let original_clause = || package.checked().temporal_clauses().iter()
                            .find(|node| node.identity() == matching_item.item.claim.node()
                                && node.claim() == matching_item.item.claim.origin())
                            .map(|node| node.clause())
                            .ok_or(AnalyzeDocumentError::Fault);
                        let mut bounded_digest = None;
                        if let Some(fsl_replay::SmtProofBasis::BoundedComplete { depth }) = proof_basis {
                            if temporal.max_depth.is_some_and(|limit| u64::try_from(limit).is_ok_and(|limit| depth > limit)) {
                                return Err(TemporalSmtOutcomeRefusal::InvalidProofSettlement { request_index: index }.into());
                            }
                            let unavailable = |refusal| TemporalSmtOutcomeRefusal::LegacyBoundedModel {
                                request_index: index, refusal: Box::new(refusal),
                            };
                            let read = source_read.ok_or_else(|| unavailable(fsl_replay::Refusal::ItemForm {
                                form: "a bounded model without an admitted source package",
                            }.into()))?;
                            subject.simulation.input.source_read = Some(fsl_package::SourceRead::new(
                                read, binding.packages, &clock_selections,
                            ));
                            subject.simulation.limits.expansion.max_candidates = temporal.max_candidates;
                            // Render once under the original item limits. Success establishes
                            // translation eligibility. FR-127/314 still settle the proof.
                            let query = fsl_replay::encode_temporal_smt_query(
                                &subject, original_clause()?, fsl_replay::SmtQueryKind::Unrolling { depth },
                                &encoding, &mut *execute_exec,
                            ).map_err(|refusal| bounded_overlay_encoding_failure(&*execute_exec, index, refusal))?;
                            if certified {
                                bounded_digest = Some(fsl_replay::smt_query_digest(&query));
                            }
                        }
                        if certified {
                            let expected_digests = match settlement.value() {
                                TerminalValue::Proved {
                                    basis: fsl_replay::ProofBasis::BoundedComplete { .. },
                                    certification: fsl_replay::Certification::Certified,
                                } => {
                                    vec![bounded_digest.ok_or(TemporalSmtOutcomeRefusal::InvalidProofSettlement { request_index: index })?]
                                }
                                TerminalValue::Proved {
                                    basis: fsl_replay::ProofBasis::Inductive { depth },
                                    certification: fsl_replay::Certification::Certified,
                                } => vec![
                                    fsl_replay::smt_query_digest(
                                        &fsl_replay::encode_temporal_smt_query(
                                            &subject,
                                            original_clause()?,
                                            fsl_replay::SmtQueryKind::InductionBase {
                                                depth: *depth,
                                            },
                                            &encoding,
                                            &mut *execute_exec,
                                        )
                                        .map_err(|refusal| {
                                            smt_encoding_failure(&*execute_exec, refusal)
                                        })?,
                                    ),
                                    fsl_replay::smt_query_digest(
                                        &fsl_replay::encode_temporal_smt_query(
                                            &subject,
                                            original_clause()?,
                                            fsl_replay::SmtQueryKind::InductionStep {
                                                depth: *depth,
                                            },
                                            &encoding,
                                            &mut *execute_exec,
                                        )
                                        .map_err(|refusal| {
                                            smt_encoding_failure(&*execute_exec, refusal)
                                        })?,
                                    ),
                                ],
                                _ => {
                                    return Err(
                                        TemporalSmtOutcomeRefusal::InvalidProofSettlement {
                                            request_index: index,
                                        }
                                        .into(),
                                    );
                                }
                            };
                            if settlement.query_digests() != Some(expected_digests.as_slice()) {
                                return Err(TemporalSmtOutcomeRefusal::InvalidProofSettlement {
                                    request_index: index,
                                }
                                .into());
                            }
                            checker_updates.insert(index);
                        } else if settlement.query_digests().is_some() {
                            return Err(TemporalSmtOutcomeRefusal::InvalidProofSettlement {
                                request_index: index,
                            }
                            .into());
                        }
                        <fsl_replay::TerminalRecord as TerminalRecordCrossCheck>::from_smt_settlement(
                            index,
                            backend.clone(),
                            settlement,
                        )
                        .map_err(|refused| {
                            TemporalSmtOutcomeRefusal::CrossCheckRefused {
                                request_index: index,
                                refusal: refused.refusal,
                            }
                        })?
                    } else {
                        match non_proof_status {
                            Some(SolverStatus::MemoryEnforcementUnavailable) => {
                                crate::provider::solver_unavailable_record(
                                    index,
                                    backend.clone(),
                                    "memory-enforcement-unavailable",
                                )
                            }
                            Some(
                                status @ (SolverStatus::StoppedAtStepLimit { .. }
                                | SolverStatus::StoppedAtQueryTimeLimit { .. }),
                            ) => {
                                let stop = status.request_limit_stop().ok_or_else(|| {
                                    TemporalSmtOutcomeRefusal::NonProofPrimaryMismatch {
                                        request_index: index,
                                        status,
                                    }
                                })?;
                                fsl_replay::TerminalRecord::incomplete(
                                    index,
                                    backend.clone(),
                                    fsl_replay::IncompleteCause::Stopped { stop: Box::new(stop) },
                                )
                            }
                            Some(SolverStatus::Unknown | SolverStatus::StoppedAtMemoryLimit) => {
                                fsl_replay::TerminalRecord::inconclusive(
                                    index,
                                    backend.clone(),
                                    InconclusiveCause::SolverInconclusive {
                                        trace: None,
                                        replay: None,
                                    },
                                )
                            }
                            Some(SolverStatus::Sat) => {
                                let has_reproduced_counterexample =
                                    outcome.counterexamples.iter().any(|counterexample| {
                                        counterexample.request_index == index
                                            && counterexample.backend == backend
                                    });
                                if !matches!(base_record.value(), TerminalValue::Refuted)
                                    || !has_reproduced_counterexample
                                {
                                    return Err(
                                        TemporalSmtOutcomeRefusal::NonProofPrimaryMismatch {
                                            request_index: index,
                                            status: SolverStatus::Sat,
                                        }
                                        .into(),
                                    );
                                }
                                base_record
                            }
                            Some(SolverStatus::Unsat) => {
                                return Err(TemporalSmtOutcomeRefusal::NonProofPrimaryMismatch {
                                    request_index: index,
                                    status: SolverStatus::Unsat,
                                }
                                .into());
                            }
                            Some(
                                status @ (SolverStatus::MissingTool
                                | SolverStatus::StoppedAtInputLimit
                                | SolverStatus::StoppedAtWallClockLimit
                                | SolverStatus::StoppedAtOutputLimit
                                | SolverStatus::MalformedResponse
                                | SolverStatus::ProcessFailed
                                | SolverStatus::Cancelled),
                            ) => {
                                // A stop status proves and refutes nothing: only a
                                // non-decisive record survives it.
                                if matches!(
                                    base_record.value(),
                                    TerminalValue::Proved { .. } | TerminalValue::Refuted
                                ) {
                                    return Err(
                                        TemporalSmtOutcomeRefusal::NonProofPrimaryMismatch {
                                            request_index: index,
                                            status,
                                        }
                                        .into(),
                                    );
                                }
                                base_record
                            }
                            None => base_record,
                        }
                    };
                    let run = cross_check_runs.into_iter().next()
                        .unwrap_or_else(|| CrossCheckRun::Absent {
                            tool: SmtCrossCheckTool::Z3.name().to_owned(),
                        });
                    record = TerminalRecordCrossCheck::with_cross_check(record, run).map_err(|refused| {
                        if let Some(status) = non_proof_status {
                            TemporalSmtOutcomeRefusal::NonProofCrossCheckRefused {
                                request_index: index,
                                status,
                                refusal: refused.refusal,
                            }
                        } else {
                            TemporalSmtOutcomeRefusal::CrossCheckRefused {
                                request_index: index,
                                refusal: refused.refusal,
                            }
                        }
                    })?;
                    records[base_position] = Some(record);
                }
                outcome.records = records.into_iter().collect::<Option<Vec<_>>>()
                    .ok_or(AnalyzeDocumentError::Fault)?;
                for index in checker_updates {
                    let detail = outcome.details.iter_mut()
                        .find(|detail| detail.request_index == index)
                        .ok_or(AnalyzeDocumentError::Fault)?;
                    detail.checker = Some(fsl_replay::CertificateChecker::SmtProof);
                }
                gate_compositions(&mut outcome.records, &gates);
                let (targets, routes) = negotiated_routes(negotiated, &unrouted_items, engines);
                // FR-634: each simulation item's document at its request index; it
                // settles no claim, so it is no aggregate gap, and its category ranks
                // in the exit code.
                let mut settled = ledger.take_records();
                settled.extend(placeholders);
                let mut simulated = Vec::new();
                for item in &simulations {
                    match super::simulation_item::simulate(
                        &source_input,
                        binding,
                        &limits,
                        item,
                        &execution_cancel,
                        &mut output_admission,
                        &mut walk,
                        phases,
                    ) {
                        Ok(written) => simulated.push(written),
                        Err(super::simulation_item::SimulationFault::NativeConstruction(
                            outcome,
                        )) => {
                            return Err(AnalyzeDocumentError::NativeConstruction(Box::new(outcome)));
                        }
                        Err(super::simulation_item::SimulationFault::NativeConstructionShared(
                            outcome,
                        )) => {
                            return Err(AnalyzeDocumentError::NativeConstructionShared(outcome));
                        }
                        Err(super::simulation_item::SimulationFault::Binding(failure)) => {
                            return Err(AnalyzeDocumentError::from(
                                super::AnalyzeRefusal::Binding(failure),
                            ));
                        }
                        Err(super::simulation_item::SimulationFault::AdmissionStopped(error)) => {
                            let Some(cause) = error.interruption() else {
                                return Err(*error);
                            };
                            settled.insert(item.index, interrupted_simulation(item.index, cause));
                        }
                        Err(super::simulation_item::SimulationFault::ReferenceOutput(cause)) => {
                            return Err(AnalyzeDocumentError::ReferenceOutput(cause));
                        }
                        Err(super::simulation_item::SimulationFault::OutputAdmission(failure)) => {
                            return Err(AnalyzeDocumentError::OutputAdmission(failure));
                        }
                        Err(super::simulation_item::SimulationFault::CauseCodec(error)) => {
                            return Err(AnalyzeDocumentError::CauseCodec(error));
                        }
                        Err(super::simulation_item::SimulationFault::IncompleteProjection(state)) => {
                            return Err(AnalyzeDocumentError::IncompleteProjection(state));
                        }
                        Err(super::simulation_item::SimulationFault::IncompleteProjectionAllocation { requested }) => {
                            return Err(AnalyzeDocumentError::IncompleteProjectionAllocation { requested });
                        }
                        Err(super::simulation_item::SimulationFault::IncompleteProjectionCapacity { requested }) => {
                            return Err(AnalyzeDocumentError::IncompleteProjectionCapacity { requested });
                        }
                        Err(super::simulation_item::SimulationFault::Fault) => {
                            return Err(AnalyzeDocumentError::Fault);
                        }
                    }
                }
                let _settlement = super::AnalyzePhase::Settlement.begin(phases);
                write_run(
                    SettledParts {
                        output_admission,
                        recording_settlements: outcome.recording_settlements,
                        shared_recording_outputs: outcome.shared_recording_outputs,
                        records: outcome.records,
                        diagnostic_items: outcome.diagnostic_items,
                        counterexamples: outcome.counterexamples,
                        details: outcome.details,
                        diagnostics: outcome.diagnostics,
                        item_diagnostics: outcome.item_diagnostics,
                        protocol_conformance: outcome.protocol_conformance,
                        precomputed_outcomes: outcome.precomputed_outcomes,
                        graphs: outcome.graphs.into(),
                    },
                    settled,
                    &echoes,
                    &targets,
                    &routes,
                    simulated,
                    registry_entries(engines),
                    operation,
                    &limits,
                    Some((fsl_replay_base::certificate::subject::vocabulary::SubjectPackage::Source {
                        package, read: source_input.source_read,
                    }, binding)),
                    source_input
                        .reference_budget()
                        .map(|(budget, limits)| (std::sync::Arc::clone(budget), limits))
                        .as_ref(),
                    Some(&*execute_exec),
                )
            });
            visit(
                facts.selected,
                facts.requests,
                facts.claim_names,
                admitted_routes,
                facts.required,
                source_read,
                source_authored_induction_handoff,
                reference_budget,
                execute,
            )
        },
    )
    .map_err(|failure| analysis_failure(&exec, failure))
}

#[implements("FR-620-AC-21")]
fn analysis_failure(
    exec: &EvalContext<'_>,
    failure: fsl_foundation::diagnostic::StageFailure<super::AnalyzeRefusal>,
) -> AnalyzeDocumentError {
    match failure {
        fsl_foundation::diagnostic::StageFailure::Refused(super::AnalyzeRefusal::Document(
            fsl_semantics::model::observation::AdmissionFailure::Recorded(record),
        )) => stopped_record(exec.adopt_record(record)),
        fsl_foundation::diagnostic::StageFailure::Refused(refusal) => {
            AnalyzeDocumentError::from(refusal)
        }
        fsl_foundation::diagnostic::StageFailure::Stopped(stop) => stopped(exec, stop),
        fsl_foundation::diagnostic::StageFailure::Cancelled(cause) => {
            stopped(exec, Stop::Cancelled { cause })
        }
        fsl_foundation::diagnostic::StageFailure::Fault(_) => AnalyzeDocumentError::Fault,
        _ => AnalyzeDocumentError::Fault,
    }
}

/// Keep source-emitter cancellation on the typed emission-refusal path so the
/// command boundary can retain its origin instead of treating it as analysis
/// cancellation.
#[implements("FR-531-AC-68")]
fn source_emitter_cancelled_error(cause: filament_exact::CancelCause) -> AnalyzeDocumentError {
    AnalyzeDocumentError::from(super::AnalyzeRefusal::Emission(
        super::GraphUnavailable::EmitRefused(Box::new(fsl_package::EmitRefusal::Cancelled {
            cause,
        })),
    ))
}

#[cfg(test)]
mod source_emitter_cancelled_error_tests {
    use super::super::{AnalyzeRefusal, GraphUnavailable};
    use super::{source_emitter_cancelled_error, AnalyzeDocumentError};
    use filament_exact::CancelCause;
    use fsl_package::EmitRefusal;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-531-AC-68")]
    fn source_emitter_cancel_stays_an_emission_refusal_across_document_bridge() {
        let AnalyzeDocumentError::Refused(refusal) =
            source_emitter_cancelled_error(CancelCause::Deadline)
        else {
            panic!("emitter cancellation remains a typed refusal");
        };
        assert!(matches!(
            refusal.as_ref(),
            AnalyzeRefusal::Emission(
                GraphUnavailable::EmitRefused(refusal)
            ) if matches!(
                refusal.as_ref(),
                EmitRefusal::Cancelled { cause: CancelCause::Deadline }
            )
        ));
    }
}

/// Observe a proof through its original basis while retaining the zero-check refusal.
#[implements("FR-069-AC-1", "FSpec-FR-331-AC-65")]
fn is_nonvacuous_proof(value: &TerminalValue) -> bool {
    value.proof_view().is_some() && value.vacuous_proof_cause().is_none()
}

/// FR-1044, FSpec FR-331 "Result entries": the producer's proof guard. A
/// routed composition's `proved` stands only when every `component-guarantee`
/// entry of its `premises` is held by the same request and settled `proved`.
/// Each entry is read by the request index of the item its typed slot key
/// (assumptions included) identifies, so a guarantee checked under other
/// peers is never read as this one; an item absent from `records` settled by
/// disposition, before any engine ran, and is not `proved`. A provider's
/// `proved` that fails the check settles `inconclusive` with
/// `provider-answer-unconfirmed` naming the first entry, in `premises` order,
/// that is not confirmed. A composition with no `component-guarantee` entry
/// has no premise to name, so the guard confirms nothing and the answer
/// stands. A `proved` record that names no backend is a broken invariant and
/// settles `failed`.
#[implements("FSpec-FR-331-AC-65")]
fn gate_compositions(
    records: &mut [TerminalRecord],
    gates: &BTreeMap<RequestIndex, Vec<composition_item::Guarantee>>,
) {
    let proved: std::collections::BTreeSet<RequestIndex> = records
        .iter()
        .filter(|record| is_nonvacuous_proof(record.value()))
        .map(TerminalRecord::request_index)
        .collect();
    for record in records.iter_mut() {
        let index = record.request_index();
        let Some(required) = gates.get(&index) else {
            continue;
        };
        if !is_nonvacuous_proof(record.value()) {
            continue;
        }
        let Some(unconfirmed) = required
            .iter()
            .find(|guarantee| !proved.contains(&guarantee.item))
        else {
            continue;
        };
        *record = match record.backend().cloned() {
            Some(backend) => TerminalRecord::inconclusive(
                index,
                backend,
                InconclusiveCause::ProviderAnswerUnconfirmed {
                    premise: unconfirmed.premise,
                },
            ),
            None => TerminalRecord::disposition_failed(
                index,
                filament_semantic_value::catalog::InternalFault::new(
                    "composition-gate",
                    "proved-without-backend",
                )
                .catalog_code(),
            ),
        };
    }
}

#[cfg(test)]
mod composition_gate_tests {
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay::{Certification, InconclusiveCause, TerminalRecord, TerminalValue};

    use super::composition_item::Guarantee;
    use super::gate_compositions;

    #[test]
    #[trace("FSpec-FR-331-AC-65", "FR-069-AC-1")]
    fn capped_proof_sources_preserve_composition_guards_and_zero_checks() {
        let route = crate::test_context::TestRoot::new();
        let exec = route.exec();

        for checks in [0, 1] {
            let inline = TerminalRecord::proved(index(1), BackendId::new("fixture"), checks);
            assert_eq!(super::is_nonvacuous_proof(inline.value()), checks > 0);
            let (shared, original) = inline
                .try_share_value(exec.bounds(), exec.builder())
                .expect("share proof");
            assert_eq!(super::is_nonvacuous_proof(shared.value()), checks > 0);
            let capped = shared.cap_certification_from_bytes();
            assert_eq!(super::is_nonvacuous_proof(capped.value()), checks > 0);
            let (basis, certification) = capped.value().proof_view().expect("original proof");
            assert!(std::ptr::eq(
                basis,
                original.proof_view().expect("original fixture proof").0
            ));
            assert!(
                matches!(basis, fsl_replay::ProofBasis::Checks { success_checks } if *success_checks == checks)
            );
            assert_eq!(certification, Certification::Uncertified);
            assert_eq!(original.certification(), Some(Certification::Certified));

            let composition = TerminalRecord::proved(index(0), BackendId::new("fixture"), 1);
            let (composition, composition_source) = composition
                .try_share_value(exec.bounds(), exec.builder())
                .expect("share composition");
            let composition = composition.cap_certification_from_bytes();
            let mut records = vec![composition, capped];
            gate_compositions(&mut records, &BTreeMap::from([(index(0), entries(&[1]))]));
            if checks > 0 {
                let (basis, certification) =
                    records[0].value().proof_view().expect("confirmed proof");
                assert!(std::ptr::eq(
                    basis,
                    composition_source
                        .proof_view()
                        .expect("original composition proof")
                        .0
                ));
                assert_eq!(certification, Certification::Uncertified);
            } else {
                assert!(matches!(
                    records[0].value(),
                    TerminalValue::Inconclusive(InconclusiveCause::ProviderAnswerUnconfirmed {
                        premise: 0
                    })
                ));
            }
        }
        assert!(!super::is_nonvacuous_proof(
            TerminalRecord::failed(index(2), BackendId::new("fixture")).value()
        ));
    }

    fn index(position: usize) -> RequestIndex {
        RequestIndex::new(position)
    }

    fn proved(position: usize) -> TerminalRecord {
        TerminalRecord::proved_by_provider(
            index(position),
            BackendId::new("provider"),
            Certification::Trusted,
        )
    }

    fn entries(items: &[usize]) -> Vec<Guarantee> {
        items
            .iter()
            .enumerate()
            .map(|(premise, item)| Guarantee {
                premise: u64::try_from(premise).unwrap_or(u64::MAX),
                item: index(*item),
                implementation: None,
            })
            .collect()
    }

    /// FSpec FR-331-AC-65: a composition's `proved` over component guarantees
    /// that all settled `proved` stands.
    #[test]
    fn a_proof_over_proved_guarantees_stands() {
        let mut records = vec![proved(0), proved(1), proved(2)];
        let gates = BTreeMap::from([(index(0), entries(&[1, 2]))]);
        gate_compositions(&mut records, &gates);
        assert!(matches!(records[0].value(), TerminalValue::Proved { .. }));
    }

    /// FSpec FR-331-AC-65: the first guarantee, in `premises` order, that is
    /// not `proved`, or that has no record because it settled by disposition,
    /// is the premise the cause names.
    #[test]
    fn a_proof_over_an_unproved_or_missing_guarantee_names_the_first_entry() {
        for (guarantees, expected) in [
            (entries(&[1, 2]), 1),
            (entries(&[2, 1]), 0),
            (entries(&[1, 5]), 1),
        ] {
            let mut records = vec![
                proved(0),
                proved(1),
                TerminalRecord::failed(index(2), BackendId::new("en-1")),
            ];
            let gates = BTreeMap::from([(index(0), guarantees)]);
            gate_compositions(&mut records, &gates);
            assert!(
                matches!(
                    records[0].value(),
                    TerminalValue::Inconclusive(InconclusiveCause::ProviderAnswerUnconfirmed {
                        premise
                    }) if *premise == expected
                ),
                "{:?}",
                records[0].value()
            );
        }
    }

    /// FSpec FR-331-AC-65: a composition with no component-guarantee entry
    /// has no premise to name, so the provider's `proved` stands.
    #[test]
    fn a_proof_with_no_guarantee_to_check_stands() {
        let mut records = vec![proved(0)];
        let gates = BTreeMap::from([(index(0), Vec::new())]);
        gate_compositions(&mut records, &gates);
        assert!(matches!(records[0].value(), TerminalValue::Proved { .. }));
    }

    /// A record of an item that is no composition is never read.
    #[test]
    fn a_record_with_no_gate_is_untouched() {
        let mut records = vec![proved(0)];
        gate_compositions(&mut records, &BTreeMap::new());
        assert!(matches!(records[0].value(), TerminalValue::Proved { .. }));
    }
}

/// The original checked requirement's extent, without deriving a new request.
#[implements("FSpec-FR-491-AC-11")]
#[implements("FR-940-AC-54")]
#[implements("FR-940-AC-28")]
#[implements("FR-335-AC-2")]
fn source_request_extent(
    package: &CheckedPackage,
    item: &ClaimItem,
) -> Result<Option<Value>, serde_json::Error> {
    let owner = if package.checked().package_name() == item.claim.node().package() {
        Some(package)
    } else {
        fsl_semantics::library::LibraryName::new(item.claim.node().package())
            .ok()
            .and_then(|name| package.dependencies().get(&name).map(AsRef::as_ref))
    };
    let Some(owner) = owner else {
        return Ok(None);
    };
    let Some(record) = owner
        .checker_record()
        .requirements()
        .get_kind(&item.claim, item.kind)
    else {
        return Ok(None);
    };
    let extent = record.requirements().extent();
    if item.kind == Capability::OperationContract {
        native_operation_contract_extent(extent).map(Some)
    } else {
        native_requirement_extent(extent).map(Some)
    }
}

/// The operation-contract request carries the bound-availability decision,
/// while its source-owned domain roots remain in the admitted requirement
/// record rather than being duplicated in the request extent.
#[implements("FR-335-AC-2", "FR-940-AC-28")]
fn native_operation_contract_extent(
    extent: &fsl_semantics::family::ClaimExtent,
) -> Result<Value, serde_json::Error> {
    use fsl_semantics::family::ClaimExtent;
    match extent {
        ClaimExtent::Bounded => Ok(json!({"classification": "bounded", "bounds": []})),
        ClaimExtent::Unbounded(domains) => Ok(json!({
            "classification": "unbounded",
            "finite_bound_available": domains.all_boundable(),
        })),
    }
}

/// Encode the domains of an admitted requirement using the native identity form.
#[implements("FSpec-FR-491-AC-11")]
fn native_requirement_extent(
    extent: &fsl_semantics::family::ClaimExtent,
) -> Result<Value, serde_json::Error> {
    use fsl_semantics::family::ClaimExtent;
    match extent {
        ClaimExtent::Bounded => Ok(json!({"classification": "bounded", "bounds": []})),
        ClaimExtent::Unbounded(domains) => crate::provider::unbounded_extent_wire(
            domains.iter(),
            domains.all_boundable(),
            |node| serde_json::to_value(fsl_foundation::node_wire::WireNodeId(node.clone())),
        ),
    }
}

/// What a run reads of its package while it negotiates its items: the
/// source route reads its checked package, the package route (FR-850) the
/// package forms of its items' claims.
struct ItemReads<'r> {
    /// FR-623's admission of an item's pending `reductions` under the route;
    /// a stop of the admission is the outer error.
    admit: &'r dyn Fn(
        &mut ClaimItem,
        &mut EvalContext<'_>,
    ) -> Result<
        Result<(), super::reduction_item::ReductionIssue>,
        AnalyzeDocumentError,
    >,
    /// Extent facts from this item's original checked requirement owner,
    /// read under the route; a stop of the read is the run's stop.
    extent: &'r dyn Fn(&ClaimItem, &EvalContext<'_>) -> Result<Option<Value>, AnalyzeDocumentError>,
    /// The model package owning an item's claim, which its certificate
    /// identity names.
    owner: &'r dyn Fn(&OccurrenceKey) -> Option<String>,
    /// The declaration family of an item's claim (FR-507).
    family: &'r dyn Fn(
        ItemKind,
        &OccurrenceKey,
    ) -> Option<filament_checked::model::capability::DeclarationFamily>,
    /// The engine bounds the caller set, put on each item after its echo.
    engines: super::EngineBounds,
    /// Registered engines whose published option tables are authoritative.
    registrations: &'r super::Engines,
    /// The operation whose item rules are being applied.
    operation: fsl_replay::Operation,
}

/// An item settled without running, as the writer takes it.
struct SettledItem {
    /// The declared name the item used, when it has no echo to name it.
    claim_name: Option<String>,
    /// Whether an item with no echo has an activation scope, so it carries
    /// FR-622's `axes`.
    scoped: bool,
    /// The settled record.
    record: TerminalRecord,
}

impl SettledItem {
    /// The record of an item whose echo names it and states its scope.
    fn echoed(record: TerminalRecord) -> Self {
        Self {
            claim_name: None,
            scoped: false,
            record,
        }
    }
}

/// The resolved items of a run, negotiated: the items to analyze, the
/// items negotiation ran for that no route reads, the items settled
/// without running, each claim item's echo and the simulation items.
struct Negotiation {
    /// The identity of the component package each component item is
    /// analyzed over (FR-1044).
    components: BTreeMap<RequestIndex, String>,
    /// Each routed composition's component-guarantee entries and their items
    /// (FR-1044): its provider's `proved` stands only when every one of them
    /// settled `proved`.
    gates: BTreeMap<RequestIndex, Vec<composition_item::Guarantee>>,
    negotiated: Vec<NegotiatedItem>,
    unrouted_items: Vec<RequestIndex>,
    /// The record each natively composed item holds until the engines run.
    /// It settles nothing, so the ledger does not keep it.
    placeholders: BTreeMap<RequestIndex, SettledItem>,
    echoes: BTreeMap<RequestIndex, Echo>,
    simulations: Vec<super::SimulationItem>,
}

/// Negotiate `items` with `negotiate`, reading the package through `reads`:
/// the one negotiation both routes share.
#[implements("FR-633-AC-1", "FR-633-AC-2", "FR-633-AC-3")]
#[implements("FR-224-AC-9")]
fn negotiate_items(
    mut items: Held<'_, ResolvedItem>,
    negotiate: &mut dyn Negotiate,
    reads: &ItemReads<'_>,
    exec: &mut EvalContext<'_>,
) -> Result<Negotiation, AnalyzeDocumentError> {
    let mut negotiated = Vec::new();
    // Items negotiation ran for but no route reads: settled by its
    // `unsupported` disposition.
    let mut unrouted_items: Vec<RequestIndex> = Vec::new();
    let ledger = items.ledger;
    let mut placeholders: BTreeMap<RequestIndex, SettledItem> = BTreeMap::new();
    let mut echoes: BTreeMap<RequestIndex, Echo> = BTreeMap::new();
    let mut simulations: Vec<super::SimulationItem> = Vec::new();
    let mut components = BTreeMap::new();
    let mut gates = BTreeMap::new();
    // Popped, so an early return leaves the rest held.
    items.reverse();
    while let Some(resolved) = items.pop() {
        let unavailable_input = matches!(&resolved, ResolvedItem::SettledClaim { .. });
        let (claim, owner, before, required, named, native) = match resolved {
            ResolvedItem::SelectionStopped(stop, bound) => {
                return Err(super::AnalyzeRefusal::ProtocolSelection { stop, bound }.into());
            }
            ResolvedItem::Simulation(item) => {
                simulations.push(*item);
                continue;
            }
            ResolvedItem::Settled {
                claim_name,
                scoped,
                record,
            } => {
                ledger.keep(SettledItem {
                    claim_name,
                    scoped,
                    record: *record,
                });
                continue;
            }
            ResolvedItem::Claim(claim) => {
                (*claim, None, None, Vec::new(), Default::default(), None)
            }
            ResolvedItem::SettledClaim { claim, record } => (
                *claim,
                None,
                Some(record),
                Vec::new(),
                Default::default(),
                None,
            ),
            ResolvedItem::Composition(derived) => {
                let CompositionClaim {
                    claim,
                    owner,
                    settled,
                    required,
                    components: named,
                    native,
                } = *derived;
                (claim, owner, settled, required, named, native)
            }
        };
        // Held before any interruptible work on the item.
        let settled_before = before.is_some();
        if let Some(record) = before {
            ledger.keep(SettledItem::echoed(*record));
        }
        let ResolvedClaim {
            mut item,
            claim_name,
            candidates,
            subject,
            unrouted,
        } = claim;
        let admitted = if unavailable_input {
            Ok(())
        } else {
            (reads.admit)(&mut item, exec)?
        };
        let mut echo = item
            .request_item_wire(&subject, exec.bounds(), exec.builder())
            .map_err(|error| match error {
                RequestItemWireError::Stopped(stop) => {
                    AnalyzeDocumentError::CauseCodec(fsl_replay::CauseCodecError::Stopped(stop))
                }
                RequestItemWireError::Json(_) => AnalyzeDocumentError::Fault,
            })?;
        if reads.operation == fsl_replay::Operation::Prove {
            if let Some(request) = echo.as_object_mut() {
                if let Some(authored) = item
                    .options
                    .prove_authored_options
                    .as_ref()
                    .and_then(|context| context.authored_options.as_ref())
                {
                    request.insert("options".to_owned(), json!(authored));
                } else {
                    request.remove("options");
                }
            }
        }
        // Schedulability extent was derived from the resolved candidates:
        // EN-7 is unbounded even when the original claim's generic extent is
        // bounded. Keep that route decision in both request echoes.
        if item.kind != Capability::Schedulability
            && !(item.kind == Capability::Composition
                && matches!(item.form, Some(ItemForm::Composition(_))))
        {
            if let Some(extent) = (reads.extent)(&item, exec)? {
                echo["extent"] = extent;
            }
        }
        let owning = match &owner {
            Some(owner) => owner.owning_model.clone(),
            None => (reads.owner)(&item.claim),
        };
        let identity = owning
            .map(|model| fsl_replay::certificate_identity_wire(&item.claim, &model))
            .transpose()
            .map_err(|_| AnalyzeDocumentError::Fault)?;
        let native = native.map(|mut plan| {
            // FR-1044: the native backend is no candidate, so the item has no
            // `candidates` member, and its premise items are bound here.
            if let Some(members) = echo.as_object_mut() {
                members.remove("candidates");
            }
            plan.bind_premises(required.clone());
            plan
        });
        let settles_natively = native.is_some();
        echoes.insert(
            item.request_index,
            Echo {
                claim_name,
                request: echo,
                locus: fsl_replay::claim_locus_wire(&item.claim).ok(),
                identity,
                required: item.options.required,
                scoped: has_activation_scope(item.kind),
                dependency: owner.as_ref().map(|owner| owner.identity.clone()),
                components: named,
                native,
            },
        );
        if settles_natively {
            echoes
                .get_mut(&item.request_index)
                .and_then(|echo| echo.native.as_mut())
                .ok_or(AnalyzeDocumentError::Fault)?
                .bind_claim(item.claim);
            placeholders.insert(
                item.request_index,
                SettledItem::echoed(composition_native::placeholder(item.request_index)),
            );
            continue;
        }
        // FR-1044: settled before negotiation, with its echo.
        if settled_before {
            continue;
        }
        reads
            .engines
            .apply_to(&mut item)
            .map_err(AnalyzeDocumentError::from)?;
        if let Err(refused) = admitted {
            let record = match refused {
                super::reduction_item::ReductionIssue::UnknownConstraint(name) => {
                    let mut detail = Map::new();
                    detail.insert("name".to_owned(), name);
                    TerminalRecord::disposition_invalid_request(
                        item.request_index,
                        CatalogCode::new("invalid_runtime_input", "invalid-value"),
                        detail,
                    )
                }
                super::reduction_item::ReductionIssue::Malformed(_) => {
                    TerminalRecord::disposition_declined(
                        item.request_index,
                        fsl_replay::ProofRefusalCause::InvalidInput,
                        fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                        CatalogCode::new("invalid_runtime_input", "invalid-value"),
                    )
                }
            };
            ledger.keep(SettledItem::echoed(record));
            continue;
        }
        let bounds = exec.bounds();
        let (disposition, diagnostic) = negotiate
            .negotiate(&item, &candidates, bounds, exec.builder(), bounds.cancel())
            .map_err(|stop| stopped(exec, stop))?;
        // A member no route reads settles `unsupported`, except where
        // negotiation refused the item as invalid first: a kind its
        // claim's family does not admit (FR-507, FR-627-AC-4).
        let temporal_kind = match &item.form {
            Some(ItemForm::Temporal(form)) => form.item_kind,
            _ => ItemKind::Formula,
        };
        let family = match &owner {
            Some(owner) => owner.family,
            None => (reads.family)(temporal_kind, &item.claim),
        };
        let inapplicable =
            family.is_none_or(|family| !capability_applies_to_declaration(item.kind, family));
        if reads.operation == fsl_replay::Operation::Prove && !inapplicable {
            if let Some(target) = disposition.target() {
                let backend = target.id();
                if let Some(descriptor) = reads
                    .registrations
                    .registrations()
                    .find(|descriptor| descriptor.id() == backend)
                {
                    if let Some(record) = prove_options_refusal(&mut item, descriptor) {
                        ledger.keep(SettledItem::echoed(record));
                        continue;
                    }
                }
            }
        }
        if unrouted
            && !inapplicable
            && !matches!(
                disposition,
                fsl_route::routing::RouteDisposition::InvalidRequest
            )
        {
            let mut detail = Map::new();
            detail.insert("kind".to_owned(), json!(capability_wire(item.kind)));
            unrouted_items.push(item.request_index);
            ledger.keep(SettledItem::echoed(
                TerminalRecord::disposition_unsupported(
                    item.request_index,
                    fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
                    detail,
                ),
            ));
            continue;
        }
        if let Some(owner) = owner {
            components.insert(item.request_index, owner.identity);
        }
        if item.kind == Capability::Composition {
            gates.insert(item.request_index, required);
        }
        negotiated.push(NegotiatedItem {
            item,
            disposition,
            diagnostic,
        });
    }
    Ok(Negotiation {
        components,
        gates,
        negotiated,
        unrouted_items,
        placeholders,
        echoes,
        simulations,
    })
}

/// FR-621: the backend each negotiated item was negotiated to, and each
/// item's route, which the document's `last_stage` reads.
fn negotiated_routes(
    negotiated: &[NegotiatedItem],
    unrouted_items: &[RequestIndex],
    engines: &Engines,
) -> (
    BTreeMap<RequestIndex, BackendId>,
    BTreeMap<RequestIndex, super::ItemRoute>,
) {
    // FR-621 "The record's `backend` member": the backend each item was
    // negotiated to, which produced its record when no disposition did.
    let targets: BTreeMap<RequestIndex, BackendId> = negotiated
        .iter()
        .filter_map(|item| {
            item.disposition
                .target()
                .map(|target| (item.item.request_index, target.id().clone()))
        })
        .collect();
    // FR-621 "Last stage": each negotiated item's route. An item negotiated
    // to an FSL engine settles at S6c, one negotiated to an outside provider
    // or settled by its negotiation's disposition at S6b.
    let mut routes: BTreeMap<RequestIndex, super::ItemRoute> = negotiated
        .iter()
        .map(|item| {
            let in_process = item.disposition.target().is_some_and(|target| {
                engines
                    .get(target.id())
                    .is_some_and(|engine| engine.provider.is_none())
            });
            let route = if in_process {
                super::ItemRoute::InProcess
            } else {
                super::ItemRoute::Negotiated
            };
            (item.item.request_index, route)
        })
        .collect();
    routes.extend(
        unrouted_items
            .iter()
            .map(|index| (*index, super::ItemRoute::Negotiated)),
    );
    (targets, routes)
}

/// What the engines settled for a run's negotiated items.
struct SettledParts<'a> {
    output_admission: fsl_foundation::budget::OutputAdmission,
    recording_settlements: Vec<super::RecordingSettlement>,
    shared_recording_outputs: BTreeMap<RequestIndex, fsl_replay::outcome::SharedRecordingOutput>,
    records: Vec<TerminalRecord>,
    diagnostic_items: Vec<fsl_replay::DiagnosticItemContext>,
    counterexamples: Vec<super::ItemCounterexample>,
    details: Vec<super::ItemDetail>,
    diagnostics: Vec<(RequestIndex, fsl_replay::OutcomeDiagnostic)>,
    item_diagnostics: BTreeMap<RequestIndex, Vec<fsl_replay::OutcomeDiagnostic>>,
    protocol_conformance: BTreeMap<RequestIndex, fsl_replay::outcome::ProtocolConformanceOutput>,
    precomputed_outcomes: super::PrecomputedOutcomes,
    graphs: SettlementGraphs<'a>,
}

struct SettlementGraphs<'a> {
    own: Result<std::borrow::Cow<'a, WireGraph>, super::GraphUnavailable>,
    dependencies: BTreeMap<String, Result<WireGraph, super::GraphUnavailable>>,
    unavailable_nodes: BTreeMap<Option<String>, BTreeMap<NodeKey, super::GraphUnavailable>>,
}

impl From<super::DocumentGraphs> for SettlementGraphs<'_> {
    fn from(graphs: super::DocumentGraphs) -> Self {
        Self {
            own: graphs.own.map(std::borrow::Cow::Owned),
            dependencies: graphs.dependencies,
            unavailable_nodes: graphs.unavailable_nodes,
        }
    }
}

/// Whether an item's conformance members, shared recording rows first, publish
/// a replay result; an item with neither is not held back.
fn replay_was_published(
    shared: Option<&fsl_replay::outcome::SharedRecordingOutput>,
    ordinary: Option<&fsl_replay::outcome::ProtocolConformanceOutput>,
) -> bool {
    match (shared, ordinary) {
        (Some(shared), _) => shared.output().replay.is_some(),
        (None, Some(ordinary)) => ordinary.replay.is_some(),
        (None, None) => true,
    }
}

/// The FR-621 document of a run: the engines' records beside the items
/// settled without running, each item's entry, the aggregate, the registry
/// and the exit code. The source route and the package route (FR-850)
/// write their documents through this one function.
#[implements("FR-621-AC-30", "FR-621-AC-31", "FR-621-AC-32")]
#[implements("FSpec-FR-833-AC-1")]
#[implements("FR-338-AC-13")]
#[allow(
    clippy::too_many_arguments,
    reason = "The single owning writer receives the existing settled, evidence and route contexts directly."
)]
#[implements("FR-621-AC-36")]
#[implements("FR-621-AC-18")]
#[implements("FR-622-AC-5")]
#[implements("FR-621-AC-42")]
#[implements("FR-237-AC-16")]
#[implements("FR-621-AC-11")]
#[implements("FR-276-AC-4", "FR-620-AC-6")]
fn write_run(
    mut outcome: SettledParts<'_>,
    settled: BTreeMap<RequestIndex, SettledItem>,
    echoes: &BTreeMap<RequestIndex, Echo>,
    targets: &BTreeMap<RequestIndex, BackendId>,
    routes: &BTreeMap<RequestIndex, super::ItemRoute>,
    simulated: Vec<(Value, Category)>,
    registry: impl Iterator<Item = RegistryEntry>,
    operation: fsl_replay::Operation,
    limits: &AnalyzeLimits,
    composition_subject: Option<(
        fsl_replay_base::certificate::subject::vocabulary::SubjectPackage<'_>,
        &fsl_replay_base::certificate::subject::vocabulary::SubjectBinding<'_>,
    )>,
    original: Option<&fsl_eval::simulation::model::ReferenceBudget>,
    exec: Option<&EvalContext<'_>>,
) -> Result<SettledRun, AnalyzeDocumentError> {
    let live = exec.ok_or(AnalyzeDocumentError::Fault)?;
    // Everything written here is already settled, so a tripped run handle
    // does not stop it. Only the recording-row preparation below still reads
    // the live handle.
    let projection = super::SettledProjection::of(live);
    let exec = &projection.exec();
    let mut output_admission = outcome.output_admission;
    let mut records: Vec<TerminalRecord> = outcome.records;
    let mut details: BTreeMap<_, _> = outcome
        .details
        .into_iter()
        .map(|detail| (detail.request_index, detail))
        .collect();
    let mut settled_names = BTreeMap::new();
    let mut settled_diagnostic_items = Vec::new();
    let mut settled_scoped = BTreeSet::new();
    for (
        index,
        SettledItem {
            claim_name,
            scoped,
            record,
        },
    ) in settled
    {
        settled_names.insert(index, claim_name);
        if scoped {
            settled_scoped.insert(index);
        }
        if limits.diagnostics.is_some() && operation == fsl_replay::Operation::Prove {
            settled_diagnostic_items.push(fsl_replay::DiagnosticItemContext {
                request_index: record.request_index(),
                applicable: false,
                disposition_settled: record.settled_by_disposition(),
            });
        }
        records.push(record);
    }
    records.sort_by_key(TerminalRecord::request_index);
    let native = composition_native::settle_natives(
        &mut records,
        &mut outcome.counterexamples,
        echoes,
        composition_subject,
        Some(exec),
        &mut output_admission,
    )?;
    // The base FR-621 writer turns an unlisted certificate-rejection pair
    // into an internal-failure document. Do not then overlay the original
    // inconclusive item or derive its exit code and aggregate from that stale
    // record: propagate the route fault before publishing any of them.
    if records
        .iter()
        .any(|record| record.value().is_unlisted_certificate_rejection())
    {
        return Err(AnalyzeDocumentError::Fault);
    }
    if let Some((request_index, source)) =
        outcome.recording_settlements.iter_mut().find_map(|slot| {
            slot.take_preparation_refusal()
                .map(|source| (slot.request_index(), source))
        })
    {
        return Err(AnalyzeDocumentError::RecordingPreparation(
            RecordingPreparationFailure {
                request_index,
                source: Box::new(RecordingPreparationSource::Recording(source)),
                records,
                recording_settlements: outcome.recording_settlements,
            },
        ));
    }
    // Inspect the original moved value before any JSON/accounting projection.
    if let Some(request_index) = outcome
        .recording_settlements
        .iter()
        .find(|slot| slot.accounting().is_err())
        .map(super::RecordingSettlement::request_index)
    {
        return Err(AnalyzeDocumentError::RecordingPreparation(
            RecordingPreparationFailure {
                request_index,
                source: Box::new(RecordingPreparationSource::Accounting),
                records,
                recording_settlements: outcome.recording_settlements,
            },
        ));
    }
    // Admit the original read-preparation phase BEFORE a stopped native
    // owner could trigger any output/row materialization. This is the SAME
    // original resource capability, not another engine pass or fresh ledger.
    if let Some(request_index) = outcome
        .recording_settlements
        .first()
        .map(super::RecordingSettlement::request_index)
    {
        let at = filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::PreparationOutput(
                request_index.get(),
            ),
            form: "recording_result_preparation",
        };
        let admitted = match original {
            Some(original) => {
                fsl_replay_base::proof_result::native_prefix_refusal::admit_recording_read_work(
                    original,
                    live.bounds().cancel(),
                    at,
                )
            }
            None => Err(fsl_replay::NativeProtocolPrefixRefusal::Fault(
                "original recording result preparation controls are unavailable",
            )),
        };
        if let Err(source) = admitted {
            return Err(AnalyzeDocumentError::RecordingPreparation(
                RecordingPreparationFailure {
                    request_index,
                    source: Box::new(RecordingPreparationSource::NativePrefix(source)),
                    records,
                    recording_settlements: outcome.recording_settlements,
                },
            ));
        }
    }
    let entered_stage = records
        .iter()
        .map(|record| {
            super::item_stage(
                record,
                &outcome.counterexamples,
                routes.get(&record.request_index()).copied(),
                details
                    .get(&record.request_index())
                    .is_some_and(|detail| detail.readmission_entered),
            )
        })
        .max_by_key(|stage| super::stage_rank(*stage))
        .unwrap_or(fsl_replay::OutcomeStage::S4);
    let base = super::analyze_document_routed_with_precomputed(
        super::RoutedRecordViews {
            records: &mut records,
            counterexamples: &outcome.counterexamples,
            routes,
        },
        &mut outcome.precomputed_outcomes,
        BTreeMap::new(),
        &outcome.shared_recording_outputs,
        &outcome.item_diagnostics,
        |index| details.get(&index),
        exec,
        &mut output_admission,
    )
    .map_err(outcome_item_document_error)?
    .with_diagnostics(
        outcome
            .diagnostics
            .into_iter()
            .map(|(_, diagnostic)| diagnostic)
            .collect(),
    );
    let mut category = base.category();
    let Value::Array(mut items) =
        serde_json::to_value(base.items()).map_err(|_| AnalyzeDocumentError::Fault)?
    else {
        return Err(AnalyzeDocumentError::Fault);
    };
    let mut document = outcome_document_header(&base, operation)?;
    drop(base);
    items.truncate(records.len());
    let mut unavailable = BTreeSet::new();
    let mut gaps = Vec::new();
    for (record, slot) in records.iter_mut().zip(&mut items) {
        let mut written = std::mem::take(slot);
        let index = record.request_index();
        if let Some(bytes) = record.exact_certificate_document() {
            if let Ok(document) = serde_json::from_slice::<Value>(bytes) {
                written["certificate"] = exact_certificate_member(
                    echoes.get(&index).and_then(|echo| echo.identity.clone()),
                    document,
                );
            }
        }
        if let Some(bytes) = record.exact_counterpart_document() {
            if let Ok(document) = serde_json::from_slice::<Value>(bytes) {
                written["counterpart"] = counterpart_member(document);
            }
        }
        let recording_payload = match outcome
            .recording_settlements
            .iter_mut()
            .find(|slot| slot.request_index() == index)
        {
            Some(slot) => slot.take_payload(),
            None => None,
        };
        // Ordinary exploration keeps its existing owner. Native recording rows
        // have already been materialized under the pre-prefix original scope.
        if recording_payload.is_none() {
            if let Some(Ok(Value::Object(members))) = outcome
                .protocol_conformance
                .get(&index)
                .map(serde_json::to_value)
            {
                if let Some(record) = written.as_object_mut() {
                    record.extend(members);
                }
            }
        }
        let detail = details.remove(&index);
        let echo = echoes.get(&index);
        if let Some(locus) = echo.and_then(|echo| echo.locus.as_ref()) {
            if let Some(verdict) = written.get_mut("verdict") {
                name_rejection_locus(verdict, locus);
            }
        }
        let claim_name = match echo {
            Some(echo) => Some(echo.claim_name.clone()),
            None => settled_names.get(&index).cloned().flatten(),
        };
        let required = echo.is_none_or(|echo| echo.required);
        let disposed = record.settled_by_disposition();
        let accounting = match &detail {
            Some(detail) => detail.accounting.clone(),
            None => fsl_replay::outcome::accounting::ItemAccounting::from_terminal_using(
                record,
                &mut output_admission,
                exec.bounds(),
                exec.builder(),
            ),
        }
        .map_err(|error| accounting_document_error(exec, error))?;
        let target = replay_was_published(
            outcome.shared_recording_outputs.get(&index),
            outcome.protocol_conformance.get(&index),
        )
        .then(|| {
            outcome
                .counterexamples
                .iter()
                .find(|found| found.request_index == index)
                .and_then(|found| {
                    native
                        .get(&index)
                        .and_then(|native| native.replay.as_deref())
                        .or(claim_name.as_deref())
                        .and_then(|name| replay_target(found, name))
                })
        })
        .flatten();
        let mut axes = OutcomeAxes::of_record(record.value(), disposed);
        if !disposed && detail.as_ref().is_some_and(|detail| detail.engine_finding) {
            axes.settlement = Some(fsl_replay::SettlementBasis::EngineFinding);
        }
        if !disposed {
            if let Some(settlement) = detail.as_ref().and_then(|detail| detail.model_settlement) {
                axes.settlement = Some(settlement);
            }
        }
        // FR-622: a natively settled composition states the basis FSpec FR-489
        // gives its label, not the table's `closed-scope` for a proof.
        if let Some(settlement) = native.get(&index).and_then(|native| native.settlement) {
            axes.settlement = Some(settlement);
        }
        if !disposed {
            if let Some(super::Counterexample::StateGraph(graph)) = outcome
                .counterexamples
                .iter()
                .find(|found| found.request_index == index)
                .map(|found| &found.counterexample)
            {
                axes.settlement = Some(graph.record.basis());
            }
        }
        let mut item = item_document(
            written,
            ItemMembers {
                recording_payload,
                accounting,
                claim_name,
                request: echo.map(|echo| echo.request.clone()),
                identity: echo.and_then(|echo| echo.identity.clone()),
                target,
                detail,
                scoped: echo.map_or_else(|| settled_scoped.contains(&index), |echo| echo.scoped),
                axes,
                producer: record
                    .producer(targets.get(&index))
                    .map(|backend| backend.as_str().to_owned()),
                disposed,
                smt_cross_check_disagreement: smt_cross_check_disagreement_note(record),
            },
            Some(&mut output_admission),
            Some(fsl_foundation::identity_text::WireLimits::new(
                exec.bounds(),
                exec.builder(),
            )),
        )?;
        if let Some(native) = native.get(&index) {
            native.write(&mut item);
        }
        if let Err(error) = hold_item(&mut item, &outcome.graphs, echo, exec) {
            let AnalyzeDocumentError::Identity(HeldIdentityError::NoGraph(cause)) = error else {
                return Err(error);
            };
            *record = unavailable_graph_record(index, &cause)?;
            item = unavailable_graph_item(
                record,
                item["claim_name"].clone(),
                exec,
                &mut output_admission,
            )?;
            unavailable.insert(index);
        }
        if required
            && !(is_nonvacuous_proof(record.value())
                || matches!(record.value(), TerminalValue::Measured(_)))
        {
            gaps.push(json!({"request_index": index.get(), "reason": "not-proved",
                "result": item["record"]["result"].as_str().unwrap_or("invalid-request")}));
        }
        *slot = item;
    }
    let mut simulated_categories = Vec::with_capacity(simulated.len());
    for (mut item, category) in simulated {
        if let Err(error) = hold_item(&mut item, &outcome.graphs, None, exec) {
            let AnalyzeDocumentError::Identity(HeldIdentityError::NoGraph(cause)) = error else {
                return Err(error);
            };
            let index = item["request_index"]
                .as_u64()
                .and_then(|index| usize::try_from(index).ok())
                .map(RequestIndex::new)
                .ok_or(AnalyzeDocumentError::Fault)?;
            let mut record = unavailable_graph_record(index, &cause)?;
            item = unavailable_graph_item(
                &mut record,
                item["claim_name"].clone(),
                exec,
                &mut output_admission,
            )?;
            gaps.push(json!({"request_index": index.get(), "reason": "not-proved",
                "result": item["record"]["result"].as_str().unwrap_or("invalid-request")}));
            unavailable.insert(index);
            records.push(record);
        } else {
            simulated_categories.push(category);
        }
        items.push(item);
    }
    records.sort_by_key(TerminalRecord::request_index);
    items.sort_by_key(|item| item["request_index"].as_u64().unwrap_or(u64::MAX));
    composition_native::bind_certificates(&mut items, &native)?;
    if operation == fsl_replay::Operation::Prove {
        project_prove_results(&mut items)?;
    }
    let counterexamples: Vec<_> = outcome
        .counterexamples
        .into_iter()
        .filter(|found| !unavailable.contains(&found.request_index))
        .collect();
    if !unavailable.is_empty() {
        category = demoted_run_category(&records, &items);
        let last_stage = if category == Category::InternalFailure {
            demoted_fault_stage(&records, &counterexamples, routes, &unavailable)
        } else {
            Some(entered_stage)
        };
        let base = fsl_replay::OutcomeDocument::new(operation, last_stage, category);
        document = outcome_document_header(&base, operation)?;
    }
    // FR-635 "Outputs": `{backend, tool}` of every registered backend,
    // sorted by backend.
    let mut registry: Vec<_> = registry.collect();
    registry.sort_unstable_by(|left, right| {
        (left.backend.as_str(), &left.tool).cmp(&(right.backend.as_str(), &right.tool))
    });
    attach_run_inventory(&mut document, items, gaps, &registry);
    let exit_code = Category::most_severe(
        records
            .iter()
            .map(|record| record.value().category().exit_code())
            .chain(
                simulated_categories
                    .iter()
                    .map(|category| category.exit_code()),
            ),
    )
    .unwrap_or(0);
    let mut diagnostic_items = outcome.diagnostic_items;
    if limits.diagnostics.is_some() && operation == fsl_replay::Operation::Prove {
        // These items settled before native dispatch. They own no diagnostic stream.
        diagnostic_items.extend(settled_diagnostic_items);
        // A graph refusal replaces the record with its final disposition.
        for item in &mut diagnostic_items {
            if unavailable.contains(&item.request_index) {
                item.applicable = false;
                item.disposition_settled = true;
            }
        }
    }
    let run = SettledRun {
        recording_settlements: outcome.recording_settlements,
        records,
        counterexamples,
        registry,
        document,
        category,
        exit_code,
        output_admission,
        replay: limits.replay,
        diagnostic_grant: limits.diagnostics,
        diagnostic_items,
    };
    Ok(run)
}

/// Recompute the base header from terminal records, in request order. The
/// ordinary writer uses the terminal category except when spelling a measured
/// verdict yields an internal-failure item, which is already present in `items`.
#[implements("FR-621-AC-4")]
fn demoted_run_category(records: &[TerminalRecord], items: &[Value]) -> Category {
    let item_index = |item: &Value| item["request_index"].as_u64().unwrap_or(u64::MAX);
    let mut categories = records.iter().map(|record| {
        let value = record.value();
        if matches!(value, TerminalValue::Measured(_)) {
            let index = u64::try_from(record.request_index().get()).unwrap_or(u64::MAX);
            if items
                .binary_search_by_key(&index, item_index)
                .is_ok_and(|position| {
                    items[position]["category"] == Category::InternalFailure.as_str()
                })
            {
                return Category::InternalFailure;
            }
        }
        value.category()
    });
    Category::most_severe(categories.clone().map(Category::exit_code))
        .and_then(|worst| categories.find(|category| category.exit_code() == worst))
        .unwrap_or(Category::Success)
}

/// A failed demoted run uses the final records' stage and interruption state.
#[implements("FR-621-AC-11")]
fn demoted_fault_stage(
    records: &[TerminalRecord],
    counterexamples: &[super::ItemCounterexample],
    routes: &BTreeMap<RequestIndex, super::ItemRoute>,
    unavailable: &BTreeSet<RequestIndex>,
) -> Option<fsl_replay::OutcomeStage> {
    let cancelled = records.iter().any(|record| {
        matches!(
            record.value().incomplete_cause(),
            Some(fsl_replay::IncompleteCause::Stopped { stop })
                if fsl_foundation::stop_record::is_interruption(stop)
        )
    });
    if cancelled {
        return None;
    }
    let stage = records
        .iter()
        .map(|record| {
            let index = record.request_index();
            let route = if unavailable.contains(&index) {
                None
            } else {
                routes.get(&index).copied()
            };
            super::item_stage(record, counterexamples, route, false)
        })
        .max_by_key(|stage| super::stage_rank(*stage))
        .unwrap_or(fsl_replay::OutcomeStage::S4);
    Some(stage)
}

fn attach_run_inventory(
    document: &mut Value,
    items: Vec<Value>,
    gaps: Vec<Value>,
    registry: &[RegistryEntry],
) {
    document["items"] = Value::Array(items);
    document["aggregate"] = json!({
        "status": if gaps.is_empty() { "complete" } else { "incomplete" },
        "gaps": gaps,
    });
    document["registry"] = Value::Array(registry.iter().map(RegistryEntry::wire).collect());
}

/// FR-833's prove result item exposes a result-settled terminal label at the
/// item level while keeping its complete FR-331 accounting record nested.
/// A disposition has no terminal result and therefore receives no such label.
#[implements("FSpec-FR-833-AC-1")]
fn project_prove_results(items: &mut [Value]) -> Result<(), AnalyzeDocumentError> {
    for item in items {
        let Some(record) = item.get("record").and_then(Value::as_object) else {
            return Err(AnalyzeDocumentError::Fault);
        };
        match record.get("settled_by").and_then(Value::as_str) {
            Some("result") => {
                let Some(result) = record.get("result") else {
                    return Err(AnalyzeDocumentError::Fault);
                };
                item["result"] = result.clone();
            }
            Some("disposition") => {
                item.as_object_mut()
                    .ok_or(AnalyzeDocumentError::Fault)?
                    .remove("result");
            }
            _ => return Err(AnalyzeDocumentError::Fault),
        }
    }
    Ok(())
}

/// Keep the emitter's typed stop on the item whose ids need its graph.
#[implements("FR-621-AC-30", "FR-621-AC-32")]
fn unavailable_graph_record(
    index: RequestIndex,
    cause: &super::GraphUnavailable,
) -> Result<TerminalRecord, AnalyzeDocumentError> {
    // A resource stop of the emitter is that item's incomplete result, not a
    // missing graph. A semantic stop is a fault like any other below.
    if let super::GraphUnavailable::EmitRefused(refusal) = cause {
        if let fsl_package_base::EmitRefusal::Stopped(stop) = refusal.as_ref() {
            if let Ok(record) = fsl_foundation::stop_record::StopRecord::from_kernel(
                (**stop).clone(),
                fsl_foundation::Setting::EmitUseLocationStorage.name(),
            ) {
                return Ok(TerminalRecord::open_item_stopped(index, record));
            }
        }
    }
    // A reached emit limit is that item's incomplete result, not a missing graph.
    if matches!(cause, super::GraphUnavailable::EmitRefused(refusal)
        if refusal.cause().is_none() && refusal.limit().is_none())
    {
        return Err(HeldIdentityError::NoGraph(cause.clone()).into());
    }
    Ok(unavailable_graph_terminal(index, cause))
}

/// The unavailable-graph disposition of the item at `index`: the stop's own
/// code decides its category, and its diagnostic keeps the stop's typed
/// cause and reason.
#[implements("FR-621-AC-30", "FR-621-AC-31")]
#[implements("FR-255-AC-1", "FR-621-AC-52")]
pub(super) fn unavailable_graph_terminal(
    index: RequestIndex,
    cause: &super::GraphUnavailable,
) -> TerminalRecord {
    let reason = match cause {
        super::GraphUnavailable::EmitRefused(refusal)
            if matches!(
                refusal.as_ref(),
                fsl_package_base::EmitRefusal::UseLocationLimit { .. }
            ) =>
        {
            refusal.limit().map_or_else(
                || "source-use location limit was reached".to_owned(),
                |limit| format!("{limit} was reached"),
            )
        }
        super::GraphUnavailable::EmitRefused(refusal) => refusal.to_string(),
        super::GraphUnavailable::NotEmitted => {
            "the package has no complete emitted node graph".to_owned()
        }
        super::GraphUnavailable::Unreadable(reason) => reason.clone(),
    };
    let diagnostic = match cause {
        super::GraphUnavailable::EmitRefused(refusal) => {
            refusal.limit().map(|limit| limit.catalog_code())
        }
        _ => None,
    }
    .unwrap_or_else(|| {
        CatalogCode::new(
            cause.code().as_str(),
            cause.cause().unwrap_or("invalid-value"),
        )
    });
    let detail = limit_detail(
        reason,
        match cause {
            super::GraphUnavailable::EmitRefused(refusal) => {
                refusal.limit().and_then(|limit| limit.catalog_fields())
            }
            _ => None,
        },
    );
    if let super::GraphUnavailable::EmitRefused(refusal) = cause {
        if let fsl_package_base::EmitRefusal::UseLocationLimit { limit, locus } = refusal.as_ref() {
            return TerminalRecord::disposition_unavailable_graph_stopped_at_producer(
                index,
                cause.code(),
                diagnostic,
                detail,
                crate::provider::source_use_limit_stop(limit.clone()),
                locus.clone(),
            );
        }
    }
    TerminalRecord::disposition_unavailable_graph(index, cause.code(), diagnostic, detail)
}

/// The detail of an unavailable-graph disposition: its reason and, for a
/// stage limit, the FR-255 catalog fields `kind`, `bound`, `actual` and
/// `setting`.
#[implements("FR-255-AC-1")]
pub(super) fn limit_detail(
    reason: String,
    fields: Option<std::collections::BTreeMap<&'static str, String>>,
) -> Map<String, serde_json::Value> {
    let mut detail = Map::from_iter([("reason".to_owned(), json!(reason))]);
    for (name, value) in fields.unwrap_or_default() {
        detail.insert(name.to_owned(), json!(value));
    }
    detail
}

#[implements("FR-621-AC-37", "FR-226-AC-6", "FSpec-FR-331-AC-87")]
fn accounting_document_error(
    exec: &EvalContext<'_>,
    error: fsl_replay::outcome::accounting::AccountingError,
) -> AnalyzeDocumentError {
    match error {
        fsl_replay::outcome::accounting::AccountingError::OutputAdmission(failure) => {
            AnalyzeDocumentError::OutputAdmission(failure)
        }
        fsl_replay::outcome::accounting::AccountingError::Stopped(stop) => stopped(exec, stop),
        original => AnalyzeDocumentError::Accounting(original),
    }
}

/// A graph stop carries no request locus or evidence requiring that graph.
#[implements("FR-621-AC-30")]
fn unavailable_graph_item(
    record: &mut TerminalRecord,
    claim_name: Value,
    exec: &fsl_eval::context::EvalContext<'_>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Value, AnalyzeDocumentError> {
    let base = super::analyze_document_routed(
        std::slice::from_mut(record),
        &[],
        &BTreeMap::new(),
        exec,
        output_owner,
    )
    .map_err(outcome_item_document_error)?;
    let item = base.items().first().ok_or(AnalyzeDocumentError::Fault)?;
    let written = serde_json::to_value(item).map_err(|_| AnalyzeDocumentError::Fault)?;
    item_document(
        written,
        ItemMembers {
            recording_payload: None,
            accounting: fsl_replay::outcome::accounting::ItemAccounting::from_terminal_using(
                record,
                output_owner,
                exec.bounds(),
                exec.builder(),
            )
            .map_err(|error| accounting_document_error(exec, error))?,
            claim_name: claim_name.as_str().map(str::to_owned),
            request: None,
            identity: None,
            target: None,
            detail: None,
            scoped: false,
            axes: OutcomeAxes::of_record(record.value(), true),
            producer: None,
            disposed: true,
            smt_cross_check_disagreement: None,
        },
        None,
        None,
    )
}

fn outcome_document_header(
    document: &fsl_replay::OutcomeDocument,
    operation: fsl_replay::Operation,
) -> Result<Value, AnalyzeDocumentError> {
    let diagnostics =
        serde_json::to_value(document.diagnostics()).map_err(|_| AnalyzeDocumentError::Fault)?;
    let result =
        serde_json::to_value(document.result_data()).map_err(|_| AnalyzeDocumentError::Fault)?;
    let mut value = json!({
        "format": fsl_replay::OUTCOME_FORMAT,
        "operation": operation,
        "last_stage": document.last_stage(),
        "category": document.category().as_str(),
        "artifacts": [],
    });
    value["diagnostics"] = diagnostics;
    value["result"] = result;
    if document.empty_lifecycle_members() {
        value["registry"] = json!([]);
        value["aggregate"] = json!({"status": "incomplete", "gaps": []});
    }
    Ok(value)
}

/// Whether an item of `kind` has an activation scope, so it carries
/// FR-622's `axes`.
#[implements("FSpec-FR-521-AC-2", "FR-622-AC-3")]
const fn has_activation_scope(kind: Capability) -> bool {
    !matches!(
        kind,
        Capability::ValueValidity
            | Capability::OperationContract
            | Capability::Schedulability
            | Capability::ProbabilisticSatisfaction
    )
}

/// A result writes each item's claim key against the package's graph, and
/// the package holds no node of a clock-reading claim's source key, so a run
/// naming one is refused before any item runs
/// ([`fsl_package::clock_claim_unnamed`]).
#[implements("FR-254-AC-17")]
fn refuse_clock_claim_items(
    package: &CheckedPackage,
    items: &[ResolvedItem],
) -> Result<(), AnalyzeDocumentError> {
    fn named(item: &ResolvedItem) -> Option<&str> {
        match item {
            ResolvedItem::Claim(claim) | ResolvedItem::SettledClaim { claim, .. } => {
                Some(claim.claim_name.as_str())
            }
            ResolvedItem::Settled { claim_name, .. } => claim_name.as_deref(),
            ResolvedItem::SelectionStopped(..)
            | ResolvedItem::Simulation(_)
            | ResolvedItem::Composition(_) => None,
        }
    }
    let claims = package.checked().probabilistic_model();
    if items.iter().filter_map(named).any(|name| {
        claims
            .claims()
            .iter()
            .any(|claim| claim.name() == name && fsl_semantics::check::claim_reads_clock(claim))
    }) {
        return Err(held_identity::HeldIdentityError::NoGraph(
            super::GraphUnavailable::EmitRefused(Box::new(fsl_package::clock_claim_unnamed())),
        )
        .into());
    }
    Ok(())
}

/// FSpec FR-322, FR-412, FSL FR-621: write every node id of `item` in the
/// document-held form of the package graph the item is analyzed over,
/// through [`held_identity::hold`]. An item over a dependency of the request
/// (a composition's component-guarantee premise) names that dependency in
/// its `package` member and indexes the dependency's graph.
#[ix_trace_rs::string_edge]
#[implements("FR-621-AC-17", "FR-621-AC-30", "FR-621-AC-31", "FR-1044-AC-15")]
fn hold_item(
    item: &mut Value,
    graphs: &SettlementGraphs<'_>,
    echo: Option<&Echo>,
    exec: &EvalContext<'_>,
) -> Result<(), AnalyzeDocumentError> {
    let dependency = echo.and_then(|echo| echo.dependency.as_deref());
    if let (Some(identity), Value::Object(members)) = (dependency, &mut *item) {
        members.insert("package".to_owned(), identity.into());
    }
    let model = echo
        .and_then(|echo| echo.identity.as_ref())
        .and_then(|identity| identity["model"].as_str());
    held_identity::complete_identity_models(item, model);
    if !held_identity::needs_hold(item) {
        return Ok(());
    }
    let graph = match dependency {
        Some(identity) => graphs
            .dependencies
            .get(identity)
            .unwrap_or(&Err(super::GraphUnavailable::NotEmitted))
            .as_ref(),
        None => graphs.own.as_deref(),
    }
    .map_err(|cause| held_identity::HeldIdentityError::NoGraph(cause.clone()))?;
    if let Some(unavailable) = graphs.unavailable_nodes.get(&dependency.map(str::to_owned)) {
        held_identity::ensure_available(item, unavailable, exec.bounds(), exec.builder()).map_err(
            |error| match error {
                held_identity::HeldIdentityError::Stopped(stop) => stopped(exec, stop),
                error => AnalyzeDocumentError::Identity(error),
            },
        )?;
    }
    // FSpec FR-322 "Scope": a composition item over the request's own
    // package writes the ids of a component slot in the component's graph
    // (FR-621 "Node ids in an item").
    let scope = echo
        .filter(|_| dependency.is_none() && item["request"]["kind"] == "composition")
        .map(|echo| -> Result<_, held_identity::HeldIdentityError> {
            Ok(held_identity::ComponentScope {
                components: &echo.components,
                assumptions: serde_json::from_value(echo.request["assumptions"].clone()).map_err(
                    |error| held_identity::HeldIdentityError::NotInGraph(error.to_string()),
                )?,
                graphs: &graphs.dependencies,
                unavailable: Some(&graphs.unavailable_nodes),
            })
        })
        .transpose()?;
    *item = held_identity::hold(
        item,
        graph,
        scope.as_ref(),
        model,
        exec.bounds(),
        exec.builder(),
    )
    .map_err(|error| match error {
        held_identity::HeldIdentityError::Stopped(stop) => stopped(exec, stop),
        error => AnalyzeDocumentError::Identity(error),
    })?;
    Ok(())
}

/// What the run knows of an item it resolved, beside its terminal record.
struct Echo {
    /// The declared name the item resolved to.
    claim_name: String,
    /// The admitted FSpec FR-331 request item.
    request: Value,
    /// The item's obligation identity (FSpec FR-412); `None` when no one
    /// domain package owns the claim. Statistical results publish it beside
    /// the verdict so FR-191 can reproduce identity across run settings.
    identity: Option<Value>,
    /// The `{node, occurrence}` of the item's claim, which FSpec FR-410's
    /// rejection `where` names as its `locus`.
    locus: Option<Value>,
    /// Whether the aggregate requires the item.
    required: bool,
    /// Whether the item has an activation scope (FR-622).
    scoped: bool,
    /// The identity of the dependency package the item is analyzed over
    /// (a composition's component-guarantee premise); `None` for an item
    /// over the request's own package.
    dependency: Option<String>,
    /// For a composition item, the package of each `components` entry by
    /// name (FSpec FR-322 "Scope"); empty for every other item.
    components: fsl_semantics::check::ComponentPackages,
    /// For a native `assume-guarantee` composition, what its settlement
    /// after the run reads (FR-1044); `None` for every other item.
    native: Option<Box<composition_native::NativePlan>>,
}

/// The FR-621 members [`item_document`] adds to an FR-286 item.
struct ItemMembers {
    recording_payload: Option<Value>,
    accounting: fsl_replay::outcome::accounting::ItemAccounting,
    claim_name: Option<String>,
    request: Option<Value>,
    identity: Option<Value>,
    target: Option<Value>,
    detail: Option<super::ItemDetail>,
    scoped: bool,
    axes: OutcomeAxes,
    /// The backend that produced the record, when a result settled it.
    producer: Option<String>,
    /// Whether a disposition settled the record.
    disposed: bool,
    /// The solver parity evidence not representable on an FR-331
    /// `certificate-rejected` record.
    smt_cross_check_disagreement: Option<Value>,
}

/// FR-621's note for the cvc5 proof claim and a disagreeing Z3 result when the
/// certificate checker rejection remains the item's one terminal cause.
#[implements("FR-621-AC-29")]
fn smt_cross_check_disagreement_note(record: &TerminalRecord) -> Option<Value> {
    if !matches!(
        record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { .. })
    ) {
        return None;
    }
    let cross_check = record.cross_check()?;
    if cross_check.verdict == fsl_replay::CrossCheckVerdict::Proved {
        return None;
    }
    Some(json!({
        "code": "smt-cross-check-disagreement",
        "details": {
            "tool": cross_check.tool,
            "primary": "proved",
            "cross_check": cross_check.verdict,
        }
    }))
}

/// FSpec FR-323's replay target member object for the reproduced
/// counterexample `found` of the claim declared `name`: a temporal clause
/// (over a model or a protocol subject, and a probabilistic one) and an
/// operation contract's violated state clause name their clause by
/// `state_clause`, and a value-validity assignment names the function its
/// parameters belong to by `function`. A refinement uses its selected declaration.
#[implements("FR-630-AC-14")]
fn replay_target(found: &super::ItemCounterexample, name: &str) -> Option<Value> {
    let qualified = name.split("::").collect::<Vec<_>>().join(".");
    Some(match &found.counterexample {
        super::Counterexample::Assignments(_) => json!({"function": qualified}),
        super::Counterexample::Refinement(_) => json!({"refinement": name}),
        super::Counterexample::Temporal { .. }
        | super::Counterexample::Hyper(_)
        | super::Counterexample::Protocol { .. }
        | super::Counterexample::Probabilistic(_)
        | super::Counterexample::Contract(_)
        | super::Counterexample::StateGraph(_)
        | super::Counterexample::GlobalConformance(_)
        | super::Counterexample::Hybrid(_)
        | super::Counterexample::TaskProduct(_) => json!({"state_clause": qualified}),
        super::Counterexample::FiniteHyper(_) => json!({"hyperproperty": qualified}),
        super::Counterexample::ScheduleMiss(_)
        | super::Counterexample::InterfaceMismatch(_)
        | super::Counterexample::ProbabilisticUnchecked(_)
        | super::Counterexample::ProtocolAnalysis(_) => return None,
    })
}

/// FR-621's `certificate` of a hybrid item (FSpec FR-652): `identity` and
/// `form`, and for a certificate FR-751 checked `checker`, `accepted` and,
/// when rejected, `rule` and `at`.
fn hybrid_certificate_member(identity: Value, recorded: &fsl_replay::CertificateRecord) -> Value {
    let mut member = Map::new();
    member.insert("identity".to_owned(), identity);
    member.insert("form".to_owned(), recorded.form.clone());
    match &recorded.outcome {
        fsl_replay::CertificateStatus::Unchecked => {}
        fsl_replay::CertificateStatus::Accepted => {
            member.insert(
                "checker".to_owned(),
                fsl_replay::HYBRID_CERTIFICATE_CHECKER.into(),
            );
            member.insert("accepted".to_owned(), true.into());
        }
        fsl_replay::CertificateStatus::Rejected { rule, at } => {
            member.insert(
                "checker".to_owned(),
                fsl_replay::HYBRID_CERTIFICATE_CHECKER.into(),
            );
            member.insert("accepted".to_owned(), false.into());
            member.insert("rule".to_owned(), rule.spelling().into());
            member.insert("at".to_owned(), at.as_str().into());
        }
    }
    Value::Object(member)
}

/// FR-621's `certificate` of an exact `proved` item (FR-741): `identity`,
/// `checker` and `accepted`, `kind` (`lower` or `upper` for a value-bounds
/// document, `long-run` for a long-run objective,
/// else `exact`) and the `document`.
fn exact_certificate_member(identity: Option<Value>, document: Value) -> Value {
    let mut member = Map::new();
    if let Some(identity) = identity {
        member.insert("identity".to_owned(), identity);
    }
    member.insert(
        "checker".to_owned(),
        fsl_replay::CertificateChecker::ProbabilityCertificate
            .as_str()
            .into(),
    );
    member.insert("accepted".to_owned(), true.into());
    member.insert("kind".to_owned(), certificate_kind(&document).into());
    member.insert("document".to_owned(), document);
    Value::Object(member)
}

fn checker_certificate_member(
    identity: Value,
    checker: fsl_replay::CertificateChecker,
    accepted: bool,
) -> Value {
    json!({
        "identity": identity,
        "checker": checker.as_str(),
        "accepted": accepted,
    })
}

/// FR-741's `counterpart` of a `ValueBounds` proof: the other side's
/// `{kind, document, accepted}`, its `document` a bare FSpec FR-331
/// `ProbabilityCertificate`.
fn counterpart_member(document: Value) -> Value {
    json!({
        "kind": certificate_kind(&document),
        "document": document,
        "accepted": true,
    })
}

/// The FR-741 `kind` a certificate `document` is reported under.
#[ix_trace_rs::string_edge]
fn certificate_kind(document: &Value) -> &'static str {
    let bound = document
        .get("kind")
        .and_then(Value::as_str)
        .filter(|_| {
            // FR-877's quantile `upper` keeps the exact certificate's kind.
            document
                .pointer("/objective/timed/form")
                .and_then(Value::as_str)
                != Some("elapsed-quantile")
        })
        .and_then(|kind| match kind {
            "lower" => Some("lower"),
            "upper" => Some("upper"),
            _ => None,
        });
    let profile = document
        .pointer("/objective/profile")
        .and_then(Value::as_str);
    if document.get("kind").and_then(Value::as_str) == Some("conditional")
        && profile.is_some_and(|profile| profile.contains("on-each"))
    {
        return "conditional";
    }
    let long_run = profile.is_some_and(|profile| profile.contains("long-run"));
    bound.unwrap_or(if long_run { "long-run" } else { "exact" })
}

/// Write `locus` into every `undefined-evaluation` rejection cause and
/// undefined witness value of a statistical `verdict`: the replay layer holds
/// no claim, and FSpec FR-410 gives each its expression locus.
fn name_rejection_locus(verdict: &mut Value, locus: &Value) {
    let fill = |decision: &mut Value| {
        if let Some(at) = decision
            .pointer_mut("/cause/where")
            .and_then(Value::as_object_mut)
        {
            at.insert("locus".to_owned(), locus.clone());
        }
    };
    fill(&mut verdict["decision"]);
    if let Some(tests) = verdict["tests"].as_array_mut() {
        for test in tests {
            fill(&mut test["decision"]);
        }
    }
    if let Some(witnesses) = verdict["witnesses"].as_array_mut() {
        for witness in witnesses {
            if let Some(at) = witness
                .pointer_mut("/value/where")
                .and_then(Value::as_object_mut)
            {
                at.insert("locus".to_owned(), locus.clone());
            }
        }
    }
}

#[ix_trace_rs::string_edge]
#[implements("FR-941-AC-8")]
fn generic_finite_replay_disposition(
    record: &Map<String, Value>,
    detail: Option<&super::ItemDetail>,
) -> Result<Option<Value>, AnalyzeDocumentError> {
    use fsl_replay::spine::ItemRunOutcome;

    let outcome = match record.get("result").and_then(Value::as_str) {
        Some("proved") => {
            if detail.and_then(|detail| detail.replayed_steps).is_none() {
                return Err(AnalyzeDocumentError::Fault);
            }
            ItemRunOutcome::Settled(true)
        }
        Some("declined") => {
            let diagnostic = record
                .get("diagnostic")
                .and_then(Value::as_object)
                .ok_or(AnalyzeDocumentError::Fault)?;
            let text = |member| {
                diagnostic
                    .get(member)
                    .and_then(Value::as_str)
                    .map(str::to_owned)
                    .ok_or(AnalyzeDocumentError::Fault)
            };
            let mut fields = BTreeMap::new();
            if let Some(details) = diagnostic.get("detail").and_then(Value::as_object) {
                if let Some(position) = details.get("position") {
                    fields.insert(
                        "position",
                        position
                            .as_u64()
                            .ok_or(AnalyzeDocumentError::Fault)?
                            .to_string(),
                    );
                }
                if let Some(path) = details.get("path") {
                    fields.insert(
                        "path",
                        path.as_str().ok_or(AnalyzeDocumentError::Fault)?.to_owned(),
                    );
                }
            }
            ItemRunOutcome::Unadmitted {
                code: text("code")?,
                cause: text("cause")?,
                fields,
            }
        }
        Some("refuted") => {
            let Some(finite) = detail.and_then(|detail| detail.finite_replay.as_ref()) else {
                return Ok(None);
            };
            if finite.undefined_where.is_none() {
                return Ok(None);
            }
            let cause = finite
                .undefined_cause
                .as_ref()
                .ok_or(AnalyzeDocumentError::Fault)?;
            return fsl_replay::spine::undefined_item_disposition_value(cause)
                .map(Some)
                .map_err(|_| AnalyzeDocumentError::Fault);
        }
        _ => return Ok(None),
    };
    fsl_replay::spine::item_run_disposition_value(&outcome)
        .map(Some)
        .map_err(|_| AnalyzeDocumentError::Fault)
}

/// One FR-621 item from the FR-286 item `written`.
#[ix_trace_rs::string_edge]
#[implements("FR-191-AC-3", "FR-191-AC-4", "FR-621-AC-24", "FR-621-AC-29")]
#[implements("FR-621-AC-37", "FR-628-AC-3", "FR-286-AC-32")]
#[implements("FR-941-AC-8", "FR-621-AC-42", "FR-990-AC-20")]
fn item_document(
    written: Value,
    members: ItemMembers,
    output_owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
    wire: Option<fsl_foundation::identity_text::WireLimits<'_>>,
) -> Result<Value, AnalyzeDocumentError> {
    let ItemMembers {
        recording_payload,
        accounting,
        claim_name,
        request,
        identity,
        target,
        mut detail,
        scoped,
        axes,
        producer,
        disposed,
        smt_cross_check_disagreement,
    } = members;
    let checking = detail.as_ref().map_or("not-checked", |detail| detail.checking);
    let Value::Object(mut record) = written else {
        return Err(AnalyzeDocumentError::Fault);
    };
    record.remove("accounting");
    if record.get("cause").is_some_and(Value::is_null) {
        record.remove("cause");
    }
    let terminal_record = record.remove("record");
    let record_diagnostic = terminal_record
        .as_ref()
        .and_then(|record| record.get("diagnostic").cloned());
    let producer_stop = terminal_record
        .as_ref()
        .and_then(|record| record.get("producer_stop").cloned());
    if let Some(Value::Object(terminal_record)) = terminal_record {
        for (name, value) in terminal_record {
            if matches!(name.as_str(), "seed" | "witness_samples") {
                record.insert(name, value);
            }
        }
    }
    let index = record.remove("request_index").unwrap_or(Value::Null);
    let category = record.remove("category").unwrap_or(Value::Null);
    let counterexample = record.remove("counterexample");
    let certificate_document = record.remove("certificate_document");
    let certificate = record.remove("certificate");
    let counterpart = record.remove("counterpart");
    let diagnostics = record.remove("diagnostics");
    // FR-621 "Item notes": one array holds the record's notes and the item's
    // own, ascending by `code`; the sort is stable, so the notes of one code
    // keep the order their writer gave them.
    let mut notes = match record.remove("notes") {
        Some(Value::Array(notes)) => notes,
        _ => Vec::new(),
    };
    notes.extend(smt_cross_check_disagreement);
    notes.sort_by(|a, b| a["code"].as_str().cmp(&b["code"].as_str()));
    let mut item = Map::new();
    let item_level_diagnostics = record.remove("load_buffering_diagnostics");
    item.insert(
        "accounting".to_owned(),
        serde_json::to_value(accounting).map_err(|_| AnalyzeDocumentError::Fault)?,
    );
    item.insert("request_index".to_owned(), index);
    item.insert("checking".to_owned(), Value::String(checking.to_owned()));
    item.insert(
        "claim_name".to_owned(),
        claim_name
            .as_ref()
            .map_or(Value::Null, |name| Value::String(name.clone())),
    );
    item.insert("request".to_owned(), request.unwrap_or(Value::Null));
    item.insert("category".to_owned(), category);
    let task_search_identity = identity.clone();
    if record.get("result").and_then(Value::as_str) == Some("measured") {
        if let Some(identity) = task_search_identity.clone() {
            item.insert("identity".to_owned(), identity);
        }
    }
    if let Some(authored) = detail
        .as_mut()
        .and_then(|detail| detail.authored_induction.take())
    {
        if record.get("result").and_then(Value::as_str) != Some("proved") {
            return Err(AnalyzeDocumentError::Fault);
        }
        let mut member = checker_certificate_member(
            authored.identity,
            fsl_replay::CertificateChecker::SmtProof,
            true,
        );
        member["document"] =
            serde_json::to_value(&authored.document).map_err(|_| AnalyzeDocumentError::Fault)?;
        item.insert("certificate".to_owned(), member);
    } else if let Some(certificate) = certificate {
        item.insert("certificate".to_owned(), certificate);
    } else if let (Some(recorded), Some(identity)) = (
        detail
            .as_ref()
            .and_then(|detail| detail.hybrid_certificate.as_ref()),
        identity.clone(),
    ) {
        item.insert(
            "certificate".to_owned(),
            hybrid_certificate_member(identity, recorded),
        );
    } else if let (Some(checker), Some(identity), Some(result)) = (
        detail.as_ref().and_then(|detail| detail.checker),
        identity,
        record.get("result").and_then(Value::as_str),
    ) {
        if matches!(result, "proved" | "refuted") {
            let mut certificate = checker_certificate_member(identity, checker, result == "proved");
            if let Some(document) = certificate_document {
                if let Some(certificate) = certificate.as_object_mut() {
                    certificate.insert("document".to_owned(), document);
                }
            }
            // FSpec FR-418: a proved task-product item carries the certificate's
            // `task_product` part beside FR-621's `{identity, checker, accepted}`.
            if let Some(part) = detail
                .as_ref()
                .and_then(|detail| detail.task_certificate.clone())
            {
                if let Some(certificate) = certificate.as_object_mut() {
                    certificate.insert("task_product".to_owned(), part);
                }
            }
            item.insert("certificate".to_owned(), certificate);
        }
    }
    let refinement_replay = detail
        .as_ref()
        .and_then(|detail| detail.refinement_replay.as_ref());
    if let Some(replay) = refinement_replay {
        let name = claim_name.as_deref().ok_or(AnalyzeDocumentError::Fault)?;
        let replay = fsl_replay::outcome::RefinementReplayOutput::from_settlement(
            name,
            replay.borrowed_settlement(),
        )
        .map_err(|_| AnalyzeDocumentError::Fault)?;
        item.insert(
            "replay".to_owned(),
            serde_json::to_value(replay).map_err(|_| AnalyzeDocumentError::Fault)?,
        );
    }
    if let Some(counterexample) = counterexample {
        if let Some(target) = target.filter(|_| {
            refinement_replay.is_none()
                && detail.as_ref().is_some_and(|detail| detail.replay_completed)
        }) {
            item.insert(
                "replay".to_owned(),
                json!({"target": target, "reproduced": true}),
            );
        }
        item.insert("counterexample".to_owned(), counterexample);
    }
    for member in [
        "instance",
        "obligations",
        "closure",
        "global",
        "projections",
        "prefixes",
        "instance_recovery",
        "recording",
        "verdict",
    ] {
        if let Some(value) = record.get(member) {
            item.insert(member.to_owned(), value.clone());
        }
    }
    if let Some(payload) = recording_payload {
        let Value::Object(members) = payload else {
            return Err(AnalyzeDocumentError::Fault);
        };
        // MOVE one funded row payload into the item. It is intentionally not
        // copied into the terminal record as a second recording payload.
        item.extend(members);
    }
    if !disposed {
        if let Some(identity) = detail
            .as_ref()
            .and_then(|detail| detail.recording_identity.as_ref())
        {
            item.insert(
                "recording".to_owned(),
                serde_json::to_value(identity).map_err(|_| AnalyzeDocumentError::Fault)?,
            );
        }
    }
    // FR-290, FR-621 "diagnostics": an unusable provider counterexample
    // writes exactly one item diagnostic naming its typed reason.
    if let Some(reason) = detail
        .as_ref()
        .and_then(|detail| detail.unusable_counterexample)
    {
        item.insert(
            "diagnostics".to_owned(),
            Value::Array(vec![reason.item_diagnostic()]),
        );
    }
    if let Some(stats) = detail.as_ref().and_then(|detail| detail.exploration) {
        item.insert(
            "exploration".to_owned(),
            json!({
                "states": stats.product_states.to_string(),
                "transitions": stats
                    .product_edges
                    .saturating_sub(stats.stutter_edges)
                    .to_string(),
                "automaton_states": stats.automaton_states.to_string(),
            }),
        );
    }
    if let Some(non_zeno) = detail.as_ref().and_then(|detail| detail.non_zeno) {
        record.insert("non_zeno".to_owned(), json!(non_zeno.as_str()));
    }
    // FSpec FR-439: the record states the memory budget the run used and
    // whether it reached it.
    let memory_bound = detail
        .as_ref()
        .and_then(|detail| detail.memory_bound)
        .map(|stated| {
            json!({
                "bound": stated.bound.member.as_str(),
                "value": stated.bound.value,
                "reached": stated.reached,
            })
        });
    if scoped {
        item.insert(
            "axes".to_owned(),
            serde_json::to_value(axes).unwrap_or(Value::Null),
        );
    }
    // FR-941 "Bare claim": a proof over a supplied trace names the trace and
    // the steps it replayed; it is about that trace only.
    if let Some(steps) = detail.as_ref().and_then(|detail| detail.replayed_steps) {
        if let Some(trace) = item.get("request").and_then(|request| request.get("trace")) {
            record.insert("trace".to_owned(), trace.clone());
        }
        record.insert("steps".to_owned(), json!(steps));
    }
    // FR-941: a claim's required clauses are read by the temporal evaluator,
    // whose reading is the item's FSpec FR-352 `disposition.temporal`; a
    // protocol expression undefined at a replayed state names where.
    let had_finite_evaluation = detail
        .as_ref()
        .and_then(|detail| detail.finite_replay.as_ref())
        .is_some_and(|finite| finite.evaluation.is_some());
    if let Some(finite) = detail
        .as_mut()
        .and_then(|detail| detail.finite_replay.as_mut())
    {
        if let Some(evaluation) = finite.evaluation.take() {
            let owner =
                output_owner.ok_or(fsl_replay::CauseCodecError::OutputAdmissionUnavailable)?;
            let wire = wire.ok_or(fsl_replay::CauseCodecError::OutputAdmissionUnavailable)?;
            let disposition = match fsl_replay::temporal_disposition_json(
                evaluation,
                item.get("counterexample").cloned(),
                owner,
                wire,
            ) {
                Ok(disposition) => Some(disposition),
                Err(fsl_replay::NativeRunResultError::Witness(error)) => return Err(error.into()),
                Err(_) => None,
            };
            if let Some(disposition) = disposition {
                if let (Some(axes), Some(basis)) = (item.get_mut("axes"), disposition.get("basis"))
                {
                    axes["settlement"] = basis.clone();
                }
                item.insert("disposition".to_owned(), disposition);
            }
        }
        if let (Some(at), Some(Value::Object(cause))) =
            (&finite.undefined_where, record.get_mut("cause"))
        {
            cause.insert("where".to_owned(), at.clone());
        }
    }
    if !disposed
        && item
            .get("request")
            .and_then(|request| request.get("kind"))
            .and_then(Value::as_str)
            == Some("finite-replay")
        && !had_finite_evaluation
    {
        if let Some(disposition) = generic_finite_replay_disposition(&record, detail.as_ref())? {
            if let (Some(axes), Some(basis)) = (item.get_mut("axes"), disposition.get("basis")) {
                axes["settlement"] = basis.clone();
            }
            item.insert("disposition".to_owned(), disposition);
        }
    }
    // FR-450 "Settlement": a `hybrid-trace` disagreement retains the complete
    // counterexample replay did not agree with.
    if let Some(found) = detail
        .as_ref()
        .and_then(|detail| detail.hybrid_disagreement.as_ref())
    {
        if let Some(Value::Object(disagreement)) = record
            .get_mut("cause")
            .and_then(|cause| cause.get_mut("parity"))
            .and_then(|parity| parity.get_mut("disagreement"))
        {
            disagreement.insert("counterexample".to_owned(), found.clone());
        }
    }
    // FSpec FR-331: a bounded task search's frontier evidence rides on its
    // incomplete result, bound to the item's certificate identity.
    if let (Some(Value::Object(mut evidence)), Some(identity)) = (
        detail
            .as_ref()
            .and_then(|detail| detail.task_search.clone()),
        task_search_identity,
    ) {
        evidence.insert("identity".to_owned(), identity);
        record.insert("task_search".to_owned(), Value::Object(evidence));
    }
    // FR-621: `settled_by`, and `backend` exactly when a result settled
    // the record.
    if let Some(stated) = memory_bound {
        record.insert("memory_bound".to_owned(), stated);
    }
    record.insert(
        "settled_by".to_owned(),
        json!(if disposed { "disposition" } else { "result" }),
    );
    if let Some(diagnostic) = record_diagnostic {
        record.insert("diagnostic".to_owned(), diagnostic);
    }
    if let Some(producer_stop) = producer_stop {
        record.insert("producer_stop".to_owned(), producer_stop);
    }
    if let Some(backend) = producer {
        record.insert("backend".to_owned(), json!(backend));
    }
    item.insert("record".to_owned(), Value::Object(record));
    if let Some(diagnostics) = item_level_diagnostics {
        item.insert("load_buffering_diagnostics".to_owned(), diagnostics);
    }
    if !notes.is_empty() {
        item.insert("notes".to_owned(), Value::Array(notes));
    }
    if let Some(counterpart) = counterpart {
        item.insert("counterpart".to_owned(), counterpart);
    }
    if let Some(diagnostics) = diagnostics {
        item.insert("diagnostics".to_owned(), diagnostics);
    }
    Ok(Value::Object(item))
}

/// Put the fixture's actual terminal and prepared item through the canonical
/// item writer so the test can supply its original diagnostic read context.
///
/// # Errors
/// Returns the original item writer or outcome encoding refusal.
#[cfg(feature = "test-support")]
pub fn test_support_prove_item(
    record: &TerminalRecord,
    item: &fsl_replay::OutcomeItem,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Vec<u8>, AnalyzeDocumentError> {
    let disposed = record.settled_by_disposition();
    let cancel = Cancel::new();
    let root = super::RouteRoot::new(fsl_replay_base::test_support::scalar_limits(), &cancel);
    let exec = root.exec();
    let accounting = fsl_replay::outcome::accounting::ItemAccounting::from_terminal_using(
        record,
        output_owner,
        exec.bounds(),
        exec.builder(),
    )
    .map_err(|error| accounting_document_error(&exec, error))?;
    let entry = item_document(
        serde_json::to_value(item).map_err(|_| AnalyzeDocumentError::Fault)?,
        ItemMembers {
            recording_payload: None,
            accounting,
            claim_name: None,
            request: None,
            identity: None,
            target: None,
            detail: None,
            scoped: false,
            axes: OutcomeAxes::of_record(record.value(), disposed),
            producer: record
                .producer(None)
                .map(|backend| backend.as_str().to_owned()),
            disposed,
            smt_cross_check_disagreement: None,
        },
        None,
        None,
    )?;
    let mut items = [entry];
    project_prove_results(&mut items)?;
    let mut document = json!({
        "format": fsl_replay::OUTCOME_FORMAT,
        "operation": "prove",
        "last_stage": "S6c",
        "category": record.value().category().as_str(),
        "items": [],
        "diagnostics": [],
        "artifacts": [],
        "aggregate": {"status": "incomplete", "gaps": []},
        "registry": [],
        "result": null,
    });
    let gaps = if is_nonvacuous_proof(record.value())
        || matches!(record.value(), TerminalValue::Measured(_))
    {
        Vec::new()
    } else {
        vec![json!({
            "request_index": record.request_index().get(),
            "reason": "not-proved",
            "result": items[0]["record"]["result"].as_str().unwrap_or("invalid-request"),
        })]
    };
    document["aggregate"] = json!({
        "status": if gaps.is_empty() { "complete" } else { "incomplete" },
        "gaps": gaps,
    });
    document["items"] = Value::Array(Vec::from(items));
    fsl_foundation::canonical_json::encode(&document).map_err(|_| AnalyzeDocumentError::Fault)
}

include!("document_unlisted_rejection_tests.rs");

#[cfg(test)]
mod graph_failure_tests;
#[cfg(test)]
mod item_notes_tests;
#[cfg(test)]
mod verdict_locus_tests;

#[cfg(test)]
mod funded_projection_error_tests {
    use super::*;
    use filament_exact::{Needed, PhysicalStop, Stop, StorageClass};
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-621-AC-37")]
    fn graph_stop_projection_preserves_the_original_builder_stop_and_disposition() {
        let route_root = crate::test_context::TestRoot::new();
        let ordinary = route_root.exec();
        let exec = fsl_replay_spine::route::route_ctx(
            ordinary.bounds(),
            filament_eval::StorageLimits {
                builder_bytes: 0,
                ..filament_eval::StorageLimits::default()
            },
        );
        let unavailable = super::super::GraphUnavailable::EmitRefused(Box::new(
            fsl_package_base::EmitRefusal::OutputLimit(
                fsl_foundation::diagnostic::LimitExceeded::new(
                    fsl_foundation::Setting::EmitOutputBytes,
                    0,
                    1,
                ),
            ),
        ));
        let mut record = unavailable_graph_record(RequestIndex::new(3), &unavailable)
            .expect("bounded emission establishes an unavailable-graph disposition");
        let original_category = record.value().category();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 0 });
        let error = unavailable_graph_item(
            &mut record,
            Value::String("claim".into()),
            &exec,
            &mut owner,
        )
        .expect_err("zero builder capacity cannot retain the incomplete cause");
        let AnalyzeDocumentError::CauseCodec(fsl_replay::CauseCodecError::Stopped(stop)) = &error
        else {
            panic!("projection preserves the original kernel stop: {error:?}");
        };
        let Stop::Physical(PhysicalStop::WorkspaceLimit {
            class: StorageClass::Builder,
            bound: 0,
            requested: Needed::Exact(requested),
        }) = stop
        else {
            panic!("the item retains its exact builder refusal: {stop:?}");
        };
        assert!(*requested > 0);
        assert_eq!(stop, &exec.builder().reserve(*requested).unwrap_err());
        assert_eq!(exec.builder().live(), 0);
        assert_eq!(record.request_index(), RequestIndex::new(3));
        assert!(record.backend().is_none());
        assert!(record.settled_by_disposition());
        assert_eq!(record.value().category(), original_category);
    }

    #[test]
    #[trace("FR-621-AC-37")]
    fn graph_stop_projection_succeeds_with_its_declared_owner_and_keeps_malformed_faults_distinct()
    {
        let route_root = crate::test_context::TestRoot::new();
        let exec = route_root.exec();
        let mut record = unavailable_graph_record(
            RequestIndex::new(3),
            &super::super::GraphUnavailable::NotEmitted,
        )
        .expect("the native unavailable-graph disposition is well formed");
        let original_category = record.value().category();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 0 });
        let item = unavailable_graph_item(
            &mut record,
            Value::String("claim".into()),
            &exec,
            &mut owner,
        )
        .expect("the declared sufficient owner admits the same native projection");
        assert_eq!(item["request_index"], 3);
        assert_eq!(owner.projected_nodes(), 0);
        assert_eq!(item["accounting"]["request_index"], 3);
        assert_eq!(item["record"]["settled_by"], "disposition");
        assert!(record.settled_by_disposition());
        assert_eq!(record.value().category(), original_category);
        assert!(matches!(
            outcome_item_document_error(fsl_replay::OutcomeItemError::MissingCounterexample),
            AnalyzeDocumentError::Fault
        ));
    }
}

#[cfg(test)]
mod producer_use_readback_tests {
    use super::*;
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
    use ix_trace_rs::trace;

    fn checked_source_package(source: &str, identity: &str) -> fsl_package::CheckedPackage {
        let documents = crate::shared_world::ModelDocuments::without_models();
        let graph = crate::shared_world::declarations(
            source,
            &crate::shared_world::UnitSource {
                authority: "test",
                identity,
                path: "source-use-emission.native",
            },
            identity,
            &documents.packages,
            crate::shared_world::OperationClauses::Unparsed,
            Vec::new(),
        )
        .expect("source package declarations assemble")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|error| panic!("source package checks: {error:?}"));
        fsl_package::CheckedPackage::link(graph)
    }

    fn package_with_source_declaration() -> fsl_package::CheckedPackage {
        checked_source_package(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile P = \"filament.model.complete/v1\";\n\
             record W { payload: Text[0, 8; nfc]; }\n\
             object Order { w: W; }\n",
            "source-use-declaration",
        )
    }

    fn package_with_composite_aliases() -> fsl_package::CheckedPackage {
        let fixture = crate::test_context::TestRoot::new();
        let exec = fixture.exec();
        let model = crate::counter::document(false);
        let packages =
            fsl_model_intake::package_input([model.as_slice()], exec.bounds(), exec.builder())
                .expect("the Counter model package compiles");
        let mut source = String::from(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             profile t = \"filament.temporal.infinite-trace/v1\";\n\
             model M = \"test/counter\";\n",
        );
        source.push_str(
            "record LocalRecord { payload: Text[0, 8; nfc]; }\n\
             object LocalObject { item: LocalRecord; }\n",
        );
        source.push_str(
            "type Lengths = Int[0,0];\n\
             temporal C0 using t over (c: M::Counter) clock \"model-steps\" on origin { eventually holds(c.value = 3) }\n",
        );
        for index in 0..16 {
            source.push_str(&format!(
                "synthesis Reach{index} using t grammar M::Counter domain Lengths satisfies {{ true }};\n"
            ));
        }
        let declarations = crate::shared_world::declarations(
            &source,
            &crate::shared_world::UnitSource {
                authority: "test",
                identity: "source-use-composites",
                path: "source-use-composites.native",
            },
            "source-use-composites",
            &packages,
            crate::shared_world::OperationClauses::Parsed,
            Vec::new(),
        )
        .expect("the Counter source declarations assemble");
        let graph = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap_or_else(|error| panic!("Counter synthesis source checks: {error:?}"));
        fsl_package::CheckedPackage::link(graph)
    }

    fn read_emitter_refusal(refusal: fsl_package::EmitRefusal) {
        let expected_locus = match &refusal {
            fsl_package::EmitRefusal::UseLocationLimit {
                locus: fsl_semantics::check::SourceUseLocus::SourceDeclaration(index),
                ..
            } => json!({"type": "source_declaration", "index": index.to_string()}),
            fsl_package::EmitRefusal::UseLocationLimit {
                locus: fsl_semantics::check::SourceUseLocus::CompositeAlias(index),
                ..
            } => json!({"type": "composite_alias", "index": index.to_string()}),
            other => panic!("expected a source-use refusal, got {other:?}"),
        };
        let cause = super::super::GraphUnavailable::EmitRefused(Box::new(refusal));
        let mut terminal = unavailable_graph_terminal(RequestIndex::new(0), &cause);
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let mut output = OutputAdmission::new(OutputAdmissionLimits {
            projected_nodes: 64,
        });
        let item = unavailable_graph_item(&mut terminal, Value::Null, &exec, &mut output)
            .expect("the analyzer writes the producer stop to its item");
        assert_eq!(item["record"]["producer_stop"], "source-use");
        assert_eq!(
            item["record"]["cause"]["producer_locus"], expected_locus,
            "analyze preserves the exact producer locus kind and index"
        );
        let document = json!({
            "format": fsl_replay::OUTCOME_FORMAT,
            "operation": "analyze",
            "last_stage": "S4",
            "category": "incomplete",
            "items": [item],
            "diagnostics": [],
            "artifacts": [],
            "result": null,
            "registry": [],
            "aggregate": {"status": "incomplete", "gaps": []}
        });
        fsl_replay::outcome::read_outcome_document_owned(document)
            .expect("the final analyzer item reads with its producer stop");
    }

    #[test]
    #[trace("FR-621-AC-52")]
    fn source_storage_emitter_denials_keep_the_locus_through_analyze_readback() {
        let package = package_with_source_declaration();
        let source_refusal = fsl_package::emit(
            &package,
            &fsl_package::EmitRequest::new(
                fsl_package::EmitLimits::fixture().with_use_location_limits(u64::MAX, 63),
            ),
        )
        .expect_err("the 63-byte source-use storage ceiling denies the first 64-byte item");
        let fsl_package::EmitRefusal::UseLocationLimit { limit, locus } = source_refusal else {
            panic!("expected an emitter source-use denial, got {source_refusal:?}");
        };
        assert_eq!(
            limit.setting(),
            fsl_foundation::Setting::EmitUseLocationStorage
        );
        assert_eq!(limit.configured_bound(), 63);
        assert_eq!(limit.actual(), 64);
        assert!(matches!(
            &locus,
            fsl_semantics::check::SourceUseLocus::SourceDeclaration(_)
        ));
        read_emitter_refusal(fsl_package::EmitRefusal::UseLocationLimit { limit, locus });

        let composite_package = package_with_composite_aliases();
        let graph = composite_package.checker_record();
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let mut composites: Vec<_> = graph
            .scope()
            .types()
            .composites()
            .filter(|declaration| {
                fsl_semantics::source::step_identity_kind(&declaration.key()).is_none()
            })
            .collect();
        let mut seen: std::collections::BTreeSet<_> = composites
            .iter()
            .map(|declaration| declaration.key())
            .collect();
        for synthesis in graph.syntheses() {
            let Some((plan, facts)) = synthesis.plan().zip(synthesis.plan_facts()) else {
                continue;
            };
            let shape = plan.shape();
            for declaration in facts.scope().types().composites() {
                let key = declaration.key();
                if (key == *shape.plan()
                    || key == *shape.state()
                    || key == *shape.step()
                    || key == *shape.arguments()
                    || shape.receiver_union() == Some(&key)
                    || shape.objects().values().any(|object| object == &key))
                    && seen.insert(key)
                {
                    composites.push(declaration);
                }
            }
        }
        let source_facts =
            fsl_semantics::check::source_declarations_from_graph_with_composites_located(
                graph,
                composites.iter().copied(),
                exec.bounds(),
                exec.builder(),
            )
            .expect("selected declaration facts fit the diagnostic context")
            .expect("selected declaration facts have source provenance");
        let mut fact_nodes: Vec<_> = graph
            .semantic_graph()
            .nodes()
            .filter(|node| {
                matches!(
                    node.owner(),
                    Some(fsl_semantics::value::identity::Owner::Source(_))
                ) && node.declaration().is_some()
            })
            .map(|node| node.key())
            .collect();
        for declaration in &composites {
            let Some(node_key) = graph.semantic_graph().composite_node(&declaration.key()) else {
                continue;
            };
            let Some(node) = graph.semantic_graph().node(node_key.clone()) else {
                continue;
            };
            if matches!(
                node.owner(),
                Some(fsl_semantics::value::identity::Owner::Source(_))
            ) && node.declaration().is_some()
            {
                fact_nodes.push(node_key.clone());
            }
        }
        let maximum_fact_bound = fact_nodes
            .iter()
            .map(|node| minimum_node_render_bound(node, exec.bounds()))
            .max()
            .expect("the fixture has source declaration facts");
        let alias_bounds: Vec<_> = composites
            .iter()
            .enumerate()
            .filter_map(|(index, declaration)| {
                let handle = declaration.key();
                let node = graph.semantic_graph().composite_node(&handle)?;
                source_facts.node_scope(node)?;
                let handle_bound = minimum_node_render_bound(&handle, exec.bounds());
                Some((index, handle_bound))
            })
            .collect();
        let largest_alias_bound = alias_bounds
            .iter()
            .map(|(_, bound)| *bound)
            .max()
            .expect("the fixture has eligible composite aliases");
        eprintln!(
            "CompositeAlias storage calibration: source_fact_max={maximum_fact_bound}, eligible_handle_max={largest_alias_bound}, eligible_handles={}",
            alias_bounds.len()
        );
        if let Some((composite_index, handle_bound)) = alias_bounds
            .iter()
            .copied()
            .find(|(_, handle_bound)| *handle_bound > maximum_fact_bound)
        {
            let use_location_storage = handle_bound - 1;
            let composite_refusal = fsl_package::emit(
                &composite_package,
                &fsl_package::EmitRequest::new(
                    fsl_package::EmitLimits::fixture()
                        .with_use_location_limits(u64::MAX, use_location_storage),
                ),
            )
            .expect_err("the actual emitter denies the calibrated composite alias");
            assert!(
                matches!(
                    &composite_refusal,
                    fsl_package::EmitRefusal::UseLocationLimit {
                        locus: fsl_semantics::check::SourceUseLocus::CompositeAlias(index),
                        ..
                    } if *index == composite_index
                ),
                "expected the calibrated CompositeAlias({composite_index}) denial; got {composite_refusal:?}"
            );
            read_emitter_refusal(composite_refusal);
        } else {
            // Every source fact needs at most `maximum_fact_bound` bytes,
            // while every eligible alias handle needs at most
            // `largest_alias_bound`. Since the alias maximum is smaller, a
            // cap cannot deny an alias before denying a source fact.
            assert!(
                largest_alias_bound <= maximum_fact_bound,
                "no alias render threshold separates from source facts"
            );
            let refusal = fsl_package::EmitRefusal::UseLocationLimit {
                limit: fsl_foundation::diagnostic::LimitExceeded::new(
                    fsl_foundation::Setting::EmitUseLocationStorage,
                    largest_alias_bound.saturating_sub(1),
                    u128::from(largest_alias_bound),
                ),
                locus: fsl_semantics::check::SourceUseLocus::CompositeAlias(alias_bounds[0].0),
            };
            read_emitter_refusal(refusal);
        }
    }

    fn minimum_node_render_bound(
        node: &filament_exact::NodeKey,
        bounds: &filament_exact::Bounds,
    ) -> u64 {
        let renders = |bound| {
            node.to_identity_text(
                bounds,
                &filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, bound),
            )
            .is_ok()
        };
        let mut high = 1_u64;
        while !renders(high) {
            high = high.checked_mul(2).expect("node rendering bound fits u64");
        }
        let mut low = 0_u64;
        while high - low > 1 {
            let middle = low + (high - low) / 2;
            if renders(middle) {
                high = middle;
            } else {
                low = middle;
            }
        }
        high
    }
}

#[cfg(test)]
mod front_end_stop_adapter_tests {
    use super::{analysis_failure, AnalyzeDocumentError};
    use filament_exact::{CancelCause, PhysicalStop, Stop};
    use fsl_foundation::diagnostic::StageFailure;
    use fsl_foundation::stop_record::StopCause;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-276-AC-5", "FR-286-AC-5")]
    fn cancelled_front_end_failure_keeps_its_interruption_cause() {
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let error = analysis_failure(&exec, StageFailure::Cancelled(CancelCause::Deadline));

        assert!(matches!(
            error,
            AnalyzeDocumentError::Stopped { record, stop }
                if record.cause == StopCause::Deadline
                    && stop
                        == Some(filament_exact::Stop::Cancelled {
                            cause: filament_exact::CancelCause::Deadline,
                        })
        ));
    }

    #[test]
    #[trace("FR-277-AC-4")]
    fn unrecordable_physical_stop_remains_the_exact_kernel_stop() {
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let stop = Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: 19,
        });
        let error = analysis_failure(
            &exec,
            StageFailure::Stopped(Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: 19,
            })),
        );

        assert!(matches!(error, AnalyzeDocumentError::Kernel(actual) if actual == stop));
    }

    #[test]
    fn front_end_fault_remains_a_fault() {
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let error = analysis_failure(
            &exec,
            StageFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
                "analyze-test",
                "front-end-fault",
            )),
        );

        assert!(matches!(error, AnalyzeDocumentError::Fault));
    }
}

#[cfg(test)]
#[path = "document/probabilistic_input_tests.rs"]
mod probabilistic_input_tests;
