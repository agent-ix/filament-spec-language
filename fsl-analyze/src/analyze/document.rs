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
use std::collections::{BTreeMap, BTreeSet};
use std::num::{NonZeroU32, NonZeroU64};

use crate::protocol_analysis::recording_workflow_bindings::RecordingWorkflowBindings;
use filament_checked::key::DeclarationKey;
use filament_checked::model::capability::Capability;
use filament_exact::Cancel;
use filament_semantic_value::catalog::{CatalogCode, Category};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::model_subject::CapacityBinding;
use fsl_eval::simulation::protocol::{capacity_value, CapacityRefusal};
use fsl_foundation::ident::PopulationName;
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::{BackendId, RequestIndex, WorkflowInstanceKey};
use fsl_package::CheckedPackage;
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

pub use crate::engine_kernel::document_selection::DocumentSelection;
pub use crate::protocol_analysis::recording_request::{
    ActivatedRoleMember, ActivatedRolePopulation,
};

use super::request::ProtocolAnalysisSelection;
use super::{
    AnalyzeLimits, ClaimItem, DispositionDiagnostic, Engines, ItemForm, ItemOptions,
    NegotiatedItem, Payload, SourceProvision, SubjectBinding, TemporalItem,
};
pub use crate::model_check::smt::{SolverStatus, TemporalSmtOutcomeEvidence};
use fsl_eval::simulation::model::PopulationUniverse;

mod admitted;
pub mod effect_decision;
pub use admitted::{AdmittedAnalyze, AnalyzeSelection, CompositionSettlementRefusal};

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

#[implements("FR-480-AC-2")]
fn unique_source_population(
    population: &str,
    declarations: impl IntoIterator<Item = DeclarationKey>,
) -> Result<Option<DeclarationKey>, AmbiguousSourcePopulation> {
    let declarations: BTreeSet<_> = declarations.into_iter().collect();
    if declarations.len() > 1 {
        return Err(AmbiguousSourcePopulation {
            population: PopulationName::decode(population.to_owned()),
            declarations: declarations.into_iter().collect(),
        });
    }
    Ok(declarations.into_iter().next())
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
    pub fn check_universes(&self, documents: &DocumentProvision) -> Result<(), UniverseRefusal> {
        for (position, selection) in self.universes.iter().enumerate() {
            let Some(read) = documents
                .get(&selection.reference())
                .and_then(|bytes| snapshot(bytes))
            else {
                return Err(UniverseRefusal::Unprovisioned {
                    position,
                    entry: selection.clone(),
                });
            };
            if let Some(population) = read
                .populations
                .iter()
                .find(|population| !population.complete)
            {
                return Err(UniverseRefusal::Incomplete {
                    population: population.population.clone(),
                });
            }
        }
        Ok(())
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
    #[implements("FR-569-AC-9", "FR-480-AC-2")]
    #[ix_trace_rs::string_edge]
    pub fn binding_with_source_packages<'a>(
        &self,
        packages: &'a fsl_semantics::model::intake::ModelPackageInput,
        documents: &'a DocumentProvision,
        source_packages: &[fsl_semantics::model::domain_package::DomainPackage],
    ) -> Result<SubjectBinding<'a>, AmbiguousSourcePopulation> {
        let mut universes: BTreeMap<DeclarationKey, (Vec<String>, BTreeSet<String>)> =
            BTreeMap::new();
        for read in self.universes.iter().filter_map(|selection| {
            documents
                .get(&selection.reference())
                .and_then(|bytes| snapshot(bytes))
        }) {
            for population in read
                .populations
                .iter()
                .filter(|population| population.complete)
            {
                // A hyper subject can share one snapshot across selected
                // models. Its `model` header names one model, while each
                // population identity names its own declaring package.
                let source_declaration = if population.population.as_str().starts_with("ix://") {
                    None
                } else {
                    unique_source_population(
                        population.population.as_str(),
                        source_packages
                            .iter()
                            .flat_map(|source| &source.records)
                            .filter_map(|record| match record {
                                fsl_semantics::model::domain_package::DomainPackageRecord::Population(
                                    source_population,
                                ) if source_population.key.node.rsplit('/').next()
                                    == Some(population.population.as_str()) =>
                                {
                                    Some(source_population.key.clone())
                                }
                                _ => None,
                            }),
                    )?
                };
                let declaration = population
                    .population
                    .as_str()
                    .strip_prefix("ix://")
                    .and_then(|identity| identity.rsplit_once('/'))
                    .map(|(package, _)| DeclarationKey {
                        package: package.to_owned(),
                        node: population.population.to_string(),
                    })
                    .or(source_declaration)
                    .unwrap_or_else(|| DeclarationKey {
                        package: read.model.identity.clone(),
                        node: population.population.to_string(),
                    });
                let (keys, seen) = universes.entry(declaration).or_default();
                for object in &population.objects {
                    if seen.insert(object.key.clone()) {
                        keys.push(object.key.clone());
                    }
                }
            }
        }
        Ok(SubjectBinding {
            packages,
            snapshots: documents,
            initial: self
                .initial_states
                .iter()
                .map(DocumentSelection::reference)
                .collect(),
            universes: universes
                .into_iter()
                .map(|(population, (keys, _))| PopulationUniverse { population, keys })
                .collect(),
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
            ]),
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
    model: SnapshotModel,
    anchor: SnapshotAnchor,
    #[serde(default)]
    populations: Vec<SnapshotPopulation>,
}

impl SnapshotRead {
    #[ix_trace_rs::string_edge]
    fn initialization(&self) -> bool {
        self.anchor.kind == "initialization"
    }
}

#[derive(Deserialize)]
struct SnapshotModel {
    identity: String,
}

#[derive(Deserialize)]
struct SnapshotAnchor {
    kind: String,
}

#[derive(Deserialize)]
struct SnapshotPopulation {
    population: PopulationKey,
    complete: bool,
    #[serde(default)]
    objects: Vec<SnapshotObject>,
}

#[derive(Deserialize)]
struct SnapshotObject {
    key: String,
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
    read_max_task_product_work => "temporal.limits.max_task_product_work",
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
    /// `max_task_product_work` (FSpec FR-415).
    #[serde(default, deserialize_with = "read_max_task_product_work")]
    pub max_task_product_work: Option<NonZeroU64>,
    /// `max_check_work`, FSpec FR-418's checker work limit (setting
    /// `zone_check.max_check_work`, FR-461).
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
                    // EN-6's task-product search reads `max_task_product_work`
                    // for a schedulability item; no other item does.
                    || (self
                        .kind
                        .as_deref()
                        .is_some_and(|kind| kind != capability_wire(Capability::Schedulability))
                        && temporal
                            .limits
                            .is_some_and(|limits| {
                                limits.max_task_product_work.is_some()
                                    || limits.max_check_work.is_some()
                            }))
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
    let input = match decoded_probabilistic_input(index, name, selection) {
        Ok(input) => input,
        Err(refused) => return Err(refused),
    };
    if input.is_some() && kind != Capability::ProbabilisticSatisfaction {
        return Err(invalid_value(index, name, "probabilistic"));
    }
    let default = ProbabilisticSelectionInput {
        selection: Ok(ProbabilisticSelection::default()),
        stated_limits: Vec::new(),
    };
    let Some(input) =
        input.or((kind == Capability::ProbabilisticSatisfaction).then_some(&default))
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
    /// An item `analyze` runs once it is negotiated.
    Claim(Box<ResolvedClaim>),
    /// A `simulation` item (FR-634), which settles no claim and is not
    /// negotiated.
    Simulation(Box<super::SimulationItem>),
    /// A composition item or one of its premise items (FSL FR-1044).
    Composition(Box<CompositionClaim>),
    /// An item settled without running: its terminal record.
    Settled {
        /// The declared name the item used, when it named one.
        claim_name: Option<String>,
        /// The settled record.
        record: Box<TerminalRecord>,
    },
}

/// A resolved claim item with its declared name and its candidate outcome.
#[derive(Clone)]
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
    /// The disposition and its diagnostic for `item` over `candidates`.
    fn negotiate(
        &self,
        item: &ClaimItem,
        candidates: &CandidateOutcome,
    ) -> (RouteDisposition, Option<DispositionDiagnostic>);
}

fn unknown_claim(index: RequestIndex, name: &str) -> ResolvedItem {
    let mut detail = Map::new();
    detail.insert("name".to_owned(), json!(name));
    ResolvedItem::Settled {
        claim_name: Some(name.to_owned()),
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
) -> Option<ResolvedItem> {
    let backend = named?;
    let option = registry
        .descriptor(backend)?
        .unpublished_option(options.keys())?;
    let mut detail = Map::new();
    detail.insert("request_index".to_owned(), json!(index.get()));
    detail.insert("backend".to_owned(), json!(backend.as_str()));
    detail.insert("option".to_owned(), json!(option));
    Some(ResolvedItem::Settled {
        claim_name: name.map(str::to_owned),
        record: Box::new(TerminalRecord::disposition_invalid_request(
            index,
            CatalogCode::new("invalid_capability", "unknown-option"),
            detail,
        )),
    })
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
fn claim_occurrence(
    package: &CheckedPackage,
    records: &[fsl_route::request::RequirementItem],
    node: &filament_exact::NodeKey,
    name: Option<&str>,
) -> Option<OccurrenceKey> {
    let graph = package.checker_record();
    if let Some(clause) = graph.checked().state_clauses().iter().find(|clause| {
        clause.identity() == node
            && clause.operation().is_some()
            && name.is_none_or(|name| clause.name() == name)
    }) {
        return Some(OccurrenceKey::new(
            clause.identity().clone(),
            clause.claim().clone(),
        ));
    }
    if let Some(record) = records.iter().find(|record| record.node() == node) {
        return Some(record.occurrence().clone());
    }
    if let Some(occurrence) = graph
        .checked()
        .hyper_clauses()
        .iter()
        .filter_map(|clause| clause.occurrence())
        .find(|occurrence| occurrence.node() == node)
    {
        return Some(occurrence.clone());
    }
    if let Some(clause) = graph
        .checked()
        .temporal_clauses()
        .iter()
        .find(|clause| clause.identity() == node)
    {
        return Some(OccurrenceKey::new(
            clause.identity().clone(),
            clause.claim().clone(),
        ));
    }
    if let Some(site) = graph
        .hybrid_claim_sites()
        .iter()
        .find(|site| &site.identity == node)
    {
        return Some(OccurrenceKey::new(
            site.identity.clone(),
            site.claim.clone(),
        ));
    }
    if let Some(clause) = graph.checked().state_clauses().iter().find(|clause| {
        clause.identity() == node && (clause.is_invariant() || clause.operation().is_some())
    }) {
        return Some(OccurrenceKey::new(
            clause.identity().clone(),
            clause.claim().clone(),
        ));
    }
    if let Some(clause) = graph
        .finite_hyper_clauses()
        .iter()
        .find(|clause| clause.identity() == Some(node))
    {
        return clause.occurrence().cloned();
    }
    let body = graph
        .semantic_graph()
        .node(node.clone())
        .and_then(|declaration| declaration.function_body());
    if let Some(body) = body {
        let clause = graph
            .occurrences()
            .filter(|(key, origin, _)| {
                *key == body && matches!(origin.role().as_str(), "claim" | "declaration")
            })
            .map(|(key, origin, _)| OccurrenceKey::new(key, origin))
            .find(|clause| crate::claim_family::boolean_expression(graph, clause));
        if clause.is_some() {
            return clause;
        }
    }
    graph
        .occurrences()
        .find(|(key, _, _)| key == node)
        .map(|(key, origin, _)| OccurrenceKey::new(key, origin))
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
) -> ExtentClassification {
    value_clause_claim_extent(package, name, node, claim)
        .map_or(ExtentClassification::Bounded, |extent| {
            ExtentClassification::of(&extent)
        })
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
/// classify.
fn value_clause_claim_extent(
    package: &CheckedPackage,
    name: &str,
    node: &filament_exact::NodeKey,
    claim: &OccurrenceKey,
) -> Option<fsl_semantics::family::ClaimExtent> {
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
        return None;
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
    fsl_semantics::family::requirements::classify_extent(&roots, graph.scope().types(), u64::MAX)
        .ok()
}

/// The extent of the Boolean value clause at `claim`, found through the
/// declared function whose body it is (FSpec FR-290, FR-484 "Forms");
/// `None` when no declared function's body is `claim`'s node or its
/// parameter types do not classify.
pub(crate) fn boolean_value_clause_extent(
    package: &CheckedPackage,
    claim: &OccurrenceKey,
) -> Option<fsl_semantics::family::ClaimExtent> {
    let graph = package.checker_record();
    declarations(package).into_iter().find_map(|(name, node)| {
        let body = graph
            .semantic_graph()
            .node(node.clone())
            .and_then(|declaration| declaration.function_body());
        if body.as_ref() == Some(claim.node()) {
            value_clause_claim_extent(package, &name, &node, claim)
        } else {
            None
        }
    })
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
) -> Vec<ResolvedItem> {
    resolve_items_with_protocol_ordinals(
        package, subject, selections, registry, units, binding, limits, &BTreeMap::new(),
    )
}

/// Resolve items while retaining physical protocol control ordinals from the
/// emitted package used by a source-fallback route.
#[implements("FR-940-AC-54", "FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
pub fn resolve_items_with_protocol_ordinals(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    selections: Option<&[ItemSelection]>,
    registry: &Registry,
    units: &[RawSourceRef],
    binding: &SubjectBinding<'_>,
    limits: &AnalyzeLimits,
    protocol_ordinals: &BTreeMap<filament_exact::NodeKey, Option<u64>>,
) -> Vec<ResolvedItem> {
    match selections {
        Some(selections) => {
            let mut compositions = composition_item::Context {
                package,
                subject,
                registry,
                binding,
                limits,
            };
            let mut resolved = Vec::with_capacity(selections.len());
            let mut premises = Vec::new();
            for selection in selections {
                let on_each = selection.claim.as_deref().and_then(|name| {
                    package.checked().protocol(name).map(|protocol| {
                        matches!(
                            protocol.obligations().activation(),
                            filament_checked::model::protocol::CheckedActivation::OnEach { .. }
                        )
                    })
                });
                if let Some((member, cause)) = selection.recording_selection_member(on_each) {
                    resolved.push(invalid_member_cause(
                        RequestIndex::new(resolved.len()),
                        selection.claim.as_deref().unwrap_or_default(),
                        member,
                        cause,
                    ));
                    continue;
                }
                if let Some(occurrences) =
                    refinement_operation_contract_occurrences(package, selection)
                {
                    for occurrence in occurrences {
                        let index = RequestIndex::new(resolved.len());
                        resolved.push(resolve_one_at_occurrence_with_protocol_ordinals(
                            package,
                            subject,
                            index,
                            selection,
                            registry,
                            binding,
                            Some(occurrence),
                            protocol_ordinals,
                        ));
                    }
                    continue;
                }
                let index = RequestIndex::new(resolved.len());
                match composition_item::resolve(&compositions, index, selection) {
                    Some(selected) => {
                        resolved.push(selected.item);
                        premises.push((index, selected.premises));
                    }
                    None => resolved.push(resolve_one_at_occurrence_with_protocol_ordinals(
                        package,
                        subject,
                        index,
                        selection,
                        registry,
                        binding,
                        None,
                        protocol_ordinals,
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
            append_hyper_subject_items(package, subject, registry, &mut resolved);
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
) -> Option<Vec<OccurrenceKey>> {
    if selection.kind.as_deref() != Some(capability_wire(Capability::OperationContract)) {
        return None;
    }
    let name = selection.claim.as_deref()?;
    let declarations = declarations(package);
    let node = declarations.get(name)?;
    let graph = package.checker_record();
    let (refinement, facts) = graph
        .checked()
        .refinements()
        .iter()
        .zip(graph.refinement_facts())
        .find(|(_, facts)| {
            facts
                .requirement_occurrence()
                .is_some_and(|occurrence| occurrence.node() == node)
        })?;
    if facts.proof_eligible() {
        Some(operation_contract_simulation_occurrences(
            node,
            &fsl_replay::SourceRefinement::new(refinement, facts),
        ))
    } else {
        facts
            .requirement_occurrence()
            .cloned()
            .map(|occurrence| vec![occurrence])
    }
}

/// The exact generated operation-contract occurrences owned by a refinement,
/// in ordinal order, shared by source and admitted-package selection.
#[implements("FR-940-AC-54")]
fn operation_contract_simulation_occurrences(
    owner: &filament_exact::NodeKey,
    refinement: &dyn fsl_replay::RefinementRead,
) -> Vec<OccurrenceKey> {
    generated_operation_contract_occurrences(
        owner,
        (0..=refinement.steps().count()).filter_map(|ordinal| u64::try_from(ordinal).ok()),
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
) -> Option<Vec<OccurrenceKey>> {
    let owner = package.node_key(declaration)?;
    let checked_node = package
        .package()
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.node_id == *declaration)?;
    let declaration_ordinal = checked_node
        .occurrences
        .iter()
        .find(|occurrence| {
            occurrence.role == filament_contract_model::CheckedOccurrenceRole::Declaration
        })?
        .ordinal;
    if !matches!(
        package.package().term(declaration),
        Some(filament_contract_model::CheckedTerm::Refinement { .. })
    ) {
        return None;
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
        return Some(vec![OccurrenceKey::new(
            owner,
            filament_exact::Origin::new(
                filament_exact::Role::new("declaration"),
                declaration_ordinal,
            ),
        )]);
    }
    let filament_contract_model::CheckedTerm::Refinement { steps, .. } =
        package.package().term(declaration)?
    else {
        return None;
    };
    let expected: Vec<_> = (0..=steps.len())
        .filter_map(|ordinal| u64::try_from(ordinal).ok())
        .collect();
    if generated != expected {
        return None;
    }
    Some(generated_operation_contract_occurrences(&owner, generated))
}

#[implements("FR-940-AC-54")]
fn generated_operation_contract_occurrences(
    owner: &filament_exact::NodeKey,
    ordinals: impl IntoIterator<Item = u64>,
) -> Vec<OccurrenceKey> {
    let mut generated: Vec<_> = ordinals
        .into_iter()
        .map(|ordinal| {
            OccurrenceKey::new(
                owner.clone(),
                filament_exact::Origin::new(filament_exact::Role::new("generated"), ordinal),
            )
        })
        .collect();
    generated.sort_by_key(|occurrence| occurrence.origin().ordinal());
    generated
}

mod composition_item;
mod held_identity;
mod package_run;
#[cfg(feature = "test-support")]
pub use package_run::simulation_extents;
pub use package_run::OperationContractFact;
pub(crate) use package_run::PackageSimulationInput;
mod quire_assignment;
pub(crate) use quire_assignment::QuireAssignmentError;
pub(crate) mod package_value;
pub use package_value::{clause_target, not_a_form, package_value_claim, ClauseTarget, ValueClaim};

pub use composition_item::{ComponentOwner, CompositionClaim};
pub use held_identity::HeldIdentityError;

pub use package_run::{
    settle_package_call, settle_package_run, settle_prove_package_run,
    with_admitted_package_analyze, with_admitted_package_prove, PackageRun, PackageRunError,
    PendingFamily, PendingPackageFamily,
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
) -> Vec<ResolvedItem> {
    items
        .iter()
        .map(|call_item| resolve_call_item(package, function, call_item, registry))
        .collect()
}

fn resolve_call_item(
    package: &CheckedPackage,
    function: &str,
    call_item: &CallItem,
    registry: &Registry,
) -> ResolvedItem {
    let index = call_item.request_index;
    let named = call_item.backend.as_ref();
    if let Some(refused) =
        unknown_option(index, Some(function), registry, named, &call_item.options)
    {
        return refused;
    }
    let Some(record) = requirement_items(package, registry, named)
        .into_iter()
        .find(|record| record.occurrence() == &call_item.claim)
    else {
        return ResolvedItem::Settled {
            claim_name: Some(function.to_owned()),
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
    let candidates = crate::tie_rule::resolve_tie(
        package,
        &call_item.claim,
        kind,
        named,
        false,
        record.candidates().clone(),
    );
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
            max_task_product_work: None,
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
) -> ResolvedItem {
    resolve_one_at_occurrence(package, subject, index, selection, registry, binding, None)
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

#[implements("FR-940-AC-54")]
#[implements("FR-940-AC-55")]
#[implements("FR-940-AC-57")]
#[implements("FR-1048-AC-5", "FR-1048-AC-6", "FSpec-FR-785-AC-3")]
#[implements("FR-636-AC-8", "FR-636-AC-9", "FR-636-AC-10")]
#[implements("FR-507-AC-1")]
#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
#[implements("FR-896-AC-12", "FSpec-FR-331-AC-52", "FSpec-FR-331-AC-53")]
fn resolve_one_at_occurrence(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    index: RequestIndex,
    selection: &ItemSelection,
    registry: &Registry,
    binding: &SubjectBinding<'_>,
    occurrence: Option<OccurrenceKey>,
) -> ResolvedItem {
    resolve_one_at_occurrence_with_protocol_ordinals(
        package,
        subject,
        index,
        selection,
        registry,
        binding,
        occurrence,
        &BTreeMap::new(),
    )
}

#[implements("FR-940-AC-54")]
#[implements("FR-940-AC-55")]
#[implements("FR-940-AC-57")]
#[implements("FR-1048-AC-5", "FR-1048-AC-6", "FSpec-FR-785-AC-3")]
#[implements("FR-636-AC-8", "FR-636-AC-9", "FR-636-AC-10")]
#[implements("FR-507-AC-1")]
#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
#[implements("FR-896-AC-12", "FSpec-FR-331-AC-52", "FSpec-FR-331-AC-53")]
fn resolve_one_at_occurrence_with_protocol_ordinals(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    index: RequestIndex,
    selection: &ItemSelection,
    registry: &Registry,
    binding: &SubjectBinding<'_>,
    occurrence: Option<OccurrenceKey>,
    protocol_ordinals: &BTreeMap<filament_exact::NodeKey, Option<u64>>,
) -> ResolvedItem {
    let name = selection.claim.as_deref();
    let Some(name) = name else {
        // FR-634: a claimless `simulation` item runs on the in-process
        // simulator over the request's subject.
        if let (Some(SIMULATION_KIND), Some(settings)) =
            (selection.kind.as_deref(), selection.simulation.as_ref())
        {
            return ResolvedItem::Simulation(Box::new(super::SimulationItem {
                index,
                settings: settings.clone(),
                subject: selection
                    .temporal
                    .as_ref()
                    .and_then(|temporal| temporal.subject.clone()),
            }));
        }
        return ResolvedItem::Settled {
            claim_name: None,
            record: Box::new(TerminalRecord::disposition_unsupported(
                index,
                fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
                Map::new(),
            )),
        };
    };
    if let Some(resolved) =
        resolve_protocol_freedom(
            package,
            subject,
            index,
            selection,
            registry,
            name,
            protocol_ordinals,
        )
    {
        return resolved;
    }
    if let Some(resolved) =
        resolve_schedule_claim(package, subject, index, selection, registry, name)
    {
        return resolved;
    }
    // A model-derived item names its model alias, even when a declaration
    // happens to have the requested name. Protocol deadlock items instead
    // retain their authored protocol anchor.
    if selection
        .temporal
        .as_ref()
        .and_then(|temporal| temporal.item_kind)
        .is_some_and(|kind| {
            matches!(
                kind.kind(),
                ItemKind::DeadlockFreedom | ItemKind::TimeLockFreedom
            )
        })
        && package.checked().protocol(name).is_none()
    {
        return resolve_derived(package, subject, index, selection, registry, binding, name)
            .unwrap_or_else(|| unknown_claim(index, name));
    }
    let Some(node) = declarations(package).get(name).cloned() else {
        return resolve_derived(package, subject, index, selection, registry, binding, name)
            .unwrap_or_else(|| unknown_claim(index, name));
    };
    let state_graph = named_state_graph(package, name, &node);
    let named = selection.backend.as_deref().map(BackendId::new);
    let records = requirement_items(package, registry, named.as_ref());
    // FR-940 "Claim occurrence ordinals": an authored temporal clause is its
    // own `claim` occurrence of a node structurally equal clauses share, so
    // the name keys the whole occurrence, never the node's first.
    let Some(claim) = occurrence.or_else(|| {
        package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|clause| clause.clause().name() == name)
            .map(|clause| OccurrenceKey::new(clause.identity().clone(), clause.claim().clone()))
            .or_else(|| claim_occurrence(package, &records, &node, Some(name)))
    }) else {
        return unknown_claim(index, name);
    };
    // A record keys the declaration, or the value clause a `Boolean`
    // function's name resolves to.
    let own: Vec<&fsl_route::request::RequirementItem> = records
        .iter()
        .filter(|record| record.node() == &node || record.occurrence() == &claim)
        .collect();
    let kind = match selection.kind.as_deref() {
        // FR-630 "Request item": a refinement item names kind `refinement`,
        // the `temporal-satisfaction` record S3 writes for the declaration
        // (FR-144).
        Some(REFINEMENT_KIND)
            if super::refinement_item::refinement_at(package, &claim).is_some() =>
        {
            Capability::TemporalSatisfaction
        }
        Some(label) => match capability_from_wire(label) {
            Ok(kind) => kind,
            Err(_) => return invalid_kind(index, Some(name), "unknown-kind"),
        },
        None => {
            let mut kinds: Vec<Capability> = Vec::new();
            for record in &own {
                if !kinds.contains(&record.kind()) {
                    kinds.push(record.kind());
                }
            }
            match kinds.as_slice() {
                [kind] => *kind,
                [] if selection.probabilistic_input.is_some()
                    || package
                        .checked()
                        .probabilistic_model()
                        .claims()
                        .iter()
                        .any(|claim| claim.name() == name) =>
                {
                    Capability::ProbabilisticSatisfaction
                }
                [] if state_graph.is_some()
                    || package
                        .checked()
                        .hyper_clauses()
                        .iter()
                        .any(|clause| clause.occurrence() == Some(&claim)) =>
                {
                    Capability::TemporalSatisfaction
                }
                _ => return invalid_kind(index, Some(name), "absent-kind"),
            }
        }
    };
    // A `composition` request cannot be serialized as a typed composition
    // item when its name resolves to an ordinary claim. Settle that
    // inapplicable kind before constructing the typed request echo.
    if kind == Capability::Composition {
        let item_kind = selection
            .temporal
            .as_ref()
            .and_then(|temporal| temporal.item_kind)
            .map_or(ItemKind::Formula, |item_kind| item_kind.kind());
        let family = crate::claim_family::claim_family(package, item_kind, &claim);
        if family.is_none_or(|family| !capability_applies_to_declaration(kind, family)) {
            return inapplicable_kind(index, Some(name), kind, family);
        }
    }
    // FSpec FR-368: a refinement item's `abstract_subject.identity` names
    // the refinement's abstract model package.
    if let (Some(abstract_subject), Some(refinement)) = (
        selection
            .temporal
            .as_ref()
            .and_then(|temporal| temporal.abstract_subject.as_ref()),
        super::refinement_item::refinement_at(package, &claim),
    ) {
        if abstract_subject.identity != refinement.facts().abstract_model_selection().identity {
            let mut detail = Map::new();
            detail.insert(
                "member".to_owned(),
                json!("temporal.abstract_subject.identity"),
            );
            return ResolvedItem::Settled {
                claim_name: Some(name.to_owned()),
                record: Box::new(TerminalRecord::disposition_invalid_request(
                    index,
                    CatalogCode::new("invalid_runtime_input", "invalid-value"),
                    detail,
                )),
            };
        }
    }
    let protocol_analysis_kind = matches!(
        kind,
        Capability::LocalProjection | Capability::Realizability
    );
    let protocol_global_kind = kind == Capability::GlobalConformance;
    let assessed_root_draft = match recording_assessed_root(index, name, selection, kind) {
        Ok(root) => root,
        Err(refused) => return refused,
    };
    let record = own.iter().find(|record| record.kind() == kind);
    let probabilistic = match
        resolve_probabilistic_selection(index, name, selection, package, &claim, kind)
    {
        Ok(item) => item,
        Err(refused) => return refused,
    };
    // FR-967: options are checked after kind admission and the
    // inapplicable-kind rule, which `analyze` applies to an item whose kind
    // does not apply to its claim's family, and before candidates.
    let item_kind = selection
        .temporal
        .as_ref()
        .and_then(|temporal| temporal.item_kind)
        .map_or(ItemKind::Formula, |item_kind| item_kind.kind());
    let protocol_claim = protocol_of_clause(package, claim.node()).is_some();
    let protocol_deadlock = protocol_claim
        && kind == Capability::GlobalConformance
        && item_kind == ItemKind::DeadlockFreedom;
    let protocol_temporal_deadlock = protocol_claim
        && kind == Capability::TemporalSatisfaction
        && item_kind == ItemKind::DeadlockFreedom;
    let applies = protocol_deadlock
        || crate::claim_family::claim_family(package, item_kind, &claim)
            .is_some_and(|family| capability_applies_to_declaration(kind, family));
    let mut backend_options = selection.options.clone().unwrap_or_default();
    let projection_role = if kind == Capability::LocalProjection {
        backend_options.remove("role")
    } else {
        None
    };
    if applies {
        let published_options = backend_options
            .iter()
            .filter(|(key, _)| {
                !protocol_analysis_kind || !matches!(key.as_str(), "role_knowledge" | "environment")
            })
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect();
        if let Some(refused) = unknown_option(
            index,
            Some(name),
            registry,
            named.as_ref(),
            &published_options,
        ) {
            return refused;
        }
    }
    let extent = match record {
        Some(record) => record.extent(),
        None if protocol_analysis_kind => ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        None if kind == Capability::ProbabilisticSatisfaction => package
            .checker_record()
            .probabilistic_claim_at(&claim)
            .map(|checked| {
                ExtentClassification::of(
                    fsl_semantics::check::probabilistic_claim_requirements(
                        checked.claim(),
                        claim.node().clone(),
                    )
                    .extent(),
                )
            })
            .unwrap_or(ExtentClassification::Bounded),
        None if kind == Capability::ValueValidity => {
            value_clause_extent(package, name, &node, &claim)
        }
        None => match hyper_clause_extent(package, &claim) {
            Ok(extent) => extent.unwrap_or(ExtentClassification::Bounded),
            Err(()) => {
                return ResolvedItem::Settled {
                    claim_name: Some(name.to_owned()),
                    record: Box::new(TerminalRecord::disposition_failed(
                        index,
                        filament_semantic_value::catalog::InternalFault::new(
                            "hyper-requirements",
                            "requirement-record-reads",
                        )
                        .catalog_code(),
                    )),
                };
            }
        },
    };
    let candidates = match &probabilistic {
        Some(item) => registry.candidates_for_evidence(
            kind,
            &ItemEvidence::Kind(item.evidence),
            named.as_ref(),
        ),
        None => record.map_or_else(
            || registry.candidates(kind, named.as_ref()),
            |record| record.candidates().clone(),
        ),
    };
    let candidates = if let Some(claim) = state_graph {
        registry.restrict_to_state_graph_form(
            registry.restrict_to_options_and_timing(candidates, &backend_options, timed(package)),
            fsl_route::StateGraphFormKind::of(claim.form()),
        )
    } else if kind == Capability::TemporalSatisfaction {
        // FR-243, FR-635: `options.method` is negotiated against each
        // candidate's published values, so `digital-clocks` over a timed
        // subject reaches EN-1's digital-clock route and `zones` EN-6.
        registry.restrict_to_options_and_timing(
            candidates,
            &backend_options,
            claim_timed(package, &claim, binding),
        )
    } else {
        candidates
    };
    // FR-962: an unnamed item the linked tie decides reaches the negotiator
    // with the one provider FR-489's claim-form rule selects.
    let model_subject = !selection
        .temporal
        .as_ref()
        .and_then(|temporal| temporal.subject.as_ref())
        .unwrap_or(subject)
        .initial_states
        .is_empty();
    let candidates = crate::tie_rule::resolve_tie(
        package,
        &claim,
        kind,
        named.as_ref(),
        model_subject,
        candidates,
    );
    // FR-173: no provider advertises an HP-4 form, so its item reaches the
    // negotiator with no candidate.
    let candidates = match package
        .checked()
        .hyper_clauses()
        .iter()
        .find(|clause| clause.occurrence() == Some(&claim))
        .filter(|_| kind == Capability::TemporalSatisfaction)
    {
        Some(clause)
            if clause.profile()
                != filament_checked::model::temporal::TemporalProfile::InfiniteTrace
                && clause.form().is_none() =>
        {
            // FR-173-AC-3 / FR-182 V-8: a profile with no decided form
            // has no engine route, just like an explicitly classified HP-4
            // form.
            CandidateOutcome::Candidates(fsl_route::CandidateSet::none(kind, named.as_ref()))
        }
        Some(clause) => match clause
            .form()
            .filter(|form| fsl_semantics::check::hyper_unsupported_reason(form).is_some())
        {
            Some(form) => fsl_route::request::requirement_candidates(
                &fsl_semantics::family::Requirements::hyper_form(
                    fsl_semantics::family::ClaimExtent::Bounded,
                    &form,
                ),
                registry,
                named.as_ref(),
            ),
            None => candidates,
        },
        None => candidates,
    };
    let temporal = selection.temporal.clone().unwrap_or_default();
    let protocol_analysis = if protocol_analysis_kind {
        match protocol_analysis_selection(index, name, selection, kind, projection_role.clone()) {
            Ok(selection) => Some(selection),
            Err(refused) => return refused,
        }
    } else {
        None
    };
    let own_subject = temporal
        .subject
        .clone()
        .map_or_else(|| subject.clone(), |own| own.completed_by(subject));
    let protocol = if protocol_deadlock
        || protocol_temporal_deadlock
        || protocol_analysis_kind
        || protocol_global_kind
    {
        let owner = protocol_of_clause(package, claim.node());
        match (owner, own_subject.protocol.as_ref()) {
            (Some(owner), Some(selected)) if selected.protocol == owner.name() => {
                match selected.binding(package, &own_subject.memory) {
                    Ok(binding) => Some(binding),
                    Err(refusal) => return refusal.settled(index, name),
                }
            }
            // FR-896-AC-10: the deadlock-freedom item declines without a subject.protocol.
            (Some(_), None) if protocol_global_kind && !protocol_deadlock => None,
            (Some(_), _) if protocol_analysis_kind => {
                return invalid_member(index, name, "temporal.subject.protocol");
            }
            (Some(_), _) => return invalid_value(index, name, "temporal.subject.protocol"),
            (None, _) => None,
        }
    } else if kind == Capability::TemporalSatisfaction
        && temporal
            .item_kind
            .is_none_or(|item_kind| item_kind.kind() == ItemKind::Formula)
        && package
            .checked()
            .temporal_clauses()
            .iter()
            .any(|clause| clause.identity() == claim.node())
    {
        match own_subject.protocol.as_ref() {
            Some(selected) => match selected.binding(package, &own_subject.memory) {
                Ok(binding) => Some(binding),
                Err(refusal) => return refusal.settled(index, name),
            },
            None => None,
        }
    } else {
        None
    };
    if let Some(claim) = state_graph {
        if let Some(refused) = sampling_refusal(index, name, claim, &temporal) {
            return refused;
        }
    }
    let protocol_bound =
        protocol.is_some() || (kind == Capability::GlobalConformance && protocol_claim);
    let hybrid_claim = kind == Capability::TemporalSatisfaction
        && package
            .checker_record()
            .hybrid_claim_sites()
            .iter()
            .any(|site| &site.identity == claim.node() && &site.claim == claim.origin());
    let refinement_operation_contract = kind == Capability::OperationContract
        && package
            .checker_record()
            .refinement_emitting(claim.node())
            .is_some();
    let hybrid_limits = match selection.hybrid.as_ref().filter(|_| hybrid_claim) {
        Some(member) => match fsl_replay::SolverBudget::read_hybrid(member) {
            Ok(limits) => limits,
            Err(_) => return invalid_member_cause(index, name, "hybrid", "invalid-value"),
        },
        None => fsl_replay::SolverBudget::default(),
    };
    let form = if hybrid_claim {
        Some(ItemForm::Hybrid(super::HybridItem {
            proof_bounds: Vec::new(),
            limits: hybrid_limits,
            options: backend_options.clone(),
        }))
    } else if let Some(probabilistic) = probabilistic {
        Some(ItemForm::Probabilistic(probabilistic))
    } else if let Some(clause) = (kind == Capability::TemporalSatisfaction)
        .then(|| {
            package
                .checker_record()
                .finite_hyper_clauses()
                .iter()
                .find(|clause| clause.identity() == Some(claim.node()))
                .cloned()
        })
        .flatten()
    {
        Some(ItemForm::FiniteHyper(super::request::FiniteHyperItem {
            clause,
        }))
    } else if kind == Capability::TemporalSatisfaction
        || kind == Capability::GlobalConformance
        || protocol_analysis_kind
    {
        let mut form = temporal_item(package, &claim, &temporal);
        form.pending_reductions.clone_from(&selection.reductions);
        form.protocol = protocol.clone();
        if let Some(refinement) = super::refinement_item::refinement_at(package, &claim) {
            match refinement.facts().abstract_side() {
                fsl_semantics::check::AbstractSide::Model => {
                    if form.abstract_protocol_selection.is_some() {
                        return invalid_member(index, name, "temporal.abstract_subject.protocol");
                    }
                }
                fsl_semantics::check::AbstractSide::Protocol { clause, dependency } => {
                    let Some(selection) = form.abstract_protocol_selection.as_ref() else {
                        return invalid_member(index, name, "temporal.abstract_subject.protocol");
                    };
                    let owner = match dependency {
                        Some(identity) => package.dependencies().get(identity).map(AsRef::as_ref),
                        None => Some(package),
                    };
                    let Some(owner) = owner else {
                        return invalid_member(index, name, "temporal.abstract_subject.identity");
                    };
                    let Some(protocol) = owner.checked().protocol(clause) else {
                        return invalid_member(index, name, "temporal.abstract_subject.protocol");
                    };
                    if selection.protocol != *clause
                        || selection.roles.len() != protocol.roles().len()
                        || protocol.roles().iter().any(|role| {
                            selection.roles.get(role.name()).is_none_or(|selected| {
                                selected.kind != "model-binding"
                                    || role.model_selection().or_else(|| {
                                        role.context()
                                            .as_ref()
                                            .map(|context| context.original().package())
                                    }) != Some(selected.selection.as_str())
                            })
                        })
                    {
                        return invalid_member(
                            index,
                            name,
                            "temporal.abstract_subject.protocol.roles",
                        );
                    }
                    let selected = match selection.binding(owner, &[]) {
                        Ok(selected) => selected,
                        Err(refusal) => return refusal.settled(index, name),
                    };
                    let Some(over) = selected.over else {
                        return invalid_member(
                            index,
                            name,
                            "temporal.abstract_subject.protocol.over",
                        );
                    };
                    form.abstract_protocol_binding = Some(fsl_replay::AbstractProtocolBinding {
                        over: super::protocol_item::over_instance(binding, &over),
                        capacities: selected.capacities,
                    });
                }
            }
        }
        Some(ItemForm::Temporal(form))
    } else if refinement_operation_contract {
        Some(ItemForm::Temporal(temporal_item(
            package, &claim, &temporal,
        )))
    } else {
        None
    };
    let mut routing_selection = selection.clone();
    if refinement_operation_contract {
        if let Some(temporal) = routing_selection.temporal.as_mut() {
            temporal.abstract_subject = None;
        }
    }
    let claim_reads_time = claim_timed(package, &claim, binding);
    let single_existential = package.checked().hyper_clauses().iter().any(|clause| {
        clause.occurrence() == Some(&claim)
            && matches!(
                clause.form(),
                Some(filament_checked::model::hyper::HyperForm::SingleExistential)
            )
    });
    let item = ClaimItem {
        request_index: index,
        claim,
        kind,
        extent,
        backend: named,
        candidates: candidate_list(&candidates),
        options: ItemOptions {
            required: selection.required.unwrap_or(true),
            max_cases: selection.check.map(|check| check.limits.max_cases),
            max_task_product_work: temporal
                .limits
                .and_then(|limits| limits.max_task_product_work),
            max_check_work: temporal.limits.and_then(|limits| limits.max_check_work),
            max_states: temporal.limits.and_then(|limits| limits.max_states),
            max_transitions: temporal.limits.and_then(|limits| limits.max_transitions),
            trace: selection.trace.as_ref().map(DocumentSelection::reference),
            traces: selection.traces.as_ref().map(DocumentSelection::reference),
            recording: selection
                .recording
                .as_ref()
                .map(DocumentSelection::reference),
            assessed_root: assessed_root_draft
                .as_ref()
                .and(selection.assessed_root.as_ref())
                .cloned(),
            assessed_root_draft,
            execution_instance: selection.execution_instance.clone(),
            workflow_bindings: selection.workflow_bindings.clone(),
            population: selection.population.clone(),
            assessment: selection.assessment,
            backend_options,
            protocol_analysis: protocol_analysis.map(|mut selection| {
                selection.protocol = protocol.clone();
                selection
            }),
        },
        form,
    };
    ResolvedItem::Claim(Box::new(ResolvedClaim {
        item,
        claim_name: name.to_owned(),
        candidates,
        unrouted: (if state_graph.is_some() {
            selection.unrouted_beyond_sampling()
        } else if hybrid_claim {
            // The `hybrid` member is read by the hybrid item itself.
            ItemSelection {
                hybrid: None,
                ..selection.clone()
            }
            .unrouted_routing_options(true, false)
        } else {
            routing_selection.unrouted_routing_options(
                kind == Capability::TemporalSatisfaction,
                single_existential,
            )
        } || (routing_selection.reductions.is_some()
            && kind != Capability::TemporalSatisfaction)
            || reads_no_clocks(claim_reads_time, &temporal)
            || (!protocol_bound
                && temporal
                    .limits
                    .is_some_and(|limits| limits.sets_protocol_limits()))
            || !own_subject.same_model(subject)),
        subject: own_subject,
    }))
}

/// FR-623: admit the item's pending `reductions` over what the unit declares,
/// so the item runs under FSpec FR-382's wire form and its echo states it. A
/// subject the binding refuses is left for the run to refuse.
fn admit_reductions<'a>(
    input: &fsl_eval::simulation::model::ModelCheckInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: &AnalyzeLimits,
    item: &mut ClaimItem,
) -> Result<(), super::reduction_item::ReductionIssue> {
    let Some(ItemForm::Temporal(form)) = &mut item.form else {
        return Ok(());
    };
    let Some(selection) = form.pending_reductions.take() else {
        return Ok(());
    };
    let simulation = super::request::simulation(input, binding, limits);
    let Ok(system) = fsl_eval::simulation::model::ModelSystem::new(simulation) else {
        form.pending_reductions = Some(selection);
        return Ok(());
    };
    form.reductions = super::reduction_item::admit(&selection, &system, &binding.universes)?;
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
            record: Box::new(TerminalRecord::disposition_invalid_request(
                index,
                CatalogCode::new("invalid_runtime_input", "invalid-value"),
                detail,
            )),
        });
    }
    // FSpec FR-368-AC-22: a subject that reads several selections has no
    // anchor for its derived items, so the producer settles the item
    // `unsupported` and writes no request item for it.
    let reads = read_identities(package, binding);
    if fsl_route::deadlock::SubjectReading::read(graph, |identity| reads.contains(identity))
        .anchor()
        .is_err()
    {
        return Some(ResolvedItem::Settled {
            claim_name: Some(name.to_owned()),
            record: Box::new(TerminalRecord::disposition_unsupported(
                index,
                fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
                Map::new(),
            )),
        });
    }
    // A named derived item is anchored at the selected model alias, even when
    // authored temporal items route the request subject through another read.
    let selected = BTreeSet::from([identity]);
    let derived = derived_items_for_selections(package, subject, registry, &[], 0, &selected)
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
            ResolvedItem::Claim(_)
            | ResolvedItem::Composition(_)
            | ResolvedItem::Settled { .. }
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
    let backend_options = selection.options.clone().unwrap_or_default();
    if let Some(refused) = unknown_option(
        index,
        Some(name),
        registry,
        named.as_ref(),
        &backend_options,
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
        max_task_product_work: None,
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
) -> Option<ResolvedItem> {
    let claim = package
        .checked()
        .task_sets()
        .claims()
        .iter()
        .find(|checked| checked.name() == name)
        .and_then(fsl_semantics::source::schedule_claim_occurrence)?;
    if selection
        .kind
        .as_deref()
        .is_some_and(|label| label != capability_wire(Capability::Schedulability))
    {
        return Some(invalid_kind(index, Some(name), "inapplicable-kind"));
    }
    let named = selection.backend.as_deref().map(BackendId::new);
    let backend_options = selection.options.clone().unwrap_or_default();
    if let Some(refused) = unknown_option(
        index,
        Some(name),
        registry,
        named.as_ref(),
        &backend_options,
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
    let candidates = crate::tie_rule::resolve_tie(
        package,
        &claim,
        Capability::Schedulability,
        named.as_ref(),
        false,
        candidates,
    );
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
                max_task_product_work: selection
                    .temporal
                    .as_ref()
                    .and_then(|temporal| temporal.limits)
                    .and_then(|limits| limits.max_task_product_work),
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
        fsl_replay::protocol_analysis::read_assessed_root(root_wire)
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
    fsl_replay::protocol_analysis::read_assessed_root(root)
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
            Some((
                repeat.node(),
                u64::try_from(control.node().index()).ok()?,
            ))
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
    let backend_options = selection.options.clone().unwrap_or_default();
    if let Some(refused) = unknown_option(
        index,
        Some(name),
        registry,
        named.as_ref(),
        &backend_options,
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
            OccurrenceKey::new(
                repeat_node.clone(),
                filament_exact::Origin::new(
                    filament_exact::Role::new("declaration"),
                    match protocol_ordinals.get(repeat_node).copied() {
                        Some(Some(ordinal)) => ordinal,
                        Some(None) => return Some(invalid_value(index, name, "claim")),
                        None => source_ordinal,
                    },
                ),
            )
        }
        None => OccurrenceKey::declaration(node.clone()),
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
                max_task_product_work: None,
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
fn default_items(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    registry: &Registry,
    units: &[RawSourceRef],
    binding: &SubjectBinding<'_>,
    limits: &AnalyzeLimits,
    protocol_ordinals: &BTreeMap<filament_exact::NodeKey, Option<u64>>,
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
    let position = |node: &filament_exact::NodeKey| -> (usize, u64) {
        if let Some(composition) = composition_item::composition_at(package, node) {
            let unit = units
                .iter()
                .position(|candidate| candidate == graph.source())
                .unwrap_or(usize::MAX);
            let start = u64::try_from(composition.spans().declaration.start).unwrap_or(u64::MAX);
            return (unit, start);
        }
        let region = claim_occurrence(package, &records, node, None)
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
    let mut resolved = Vec::new();
    let mut compositions = composition_item::Context {
        package,
        subject,
        registry,
        binding,
        limits,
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
        ));
    }
    let derived = if subject.protocol.is_some() {
        protocol_derived_items(
            package,
            subject,
            registry,
            (binding, limits),
            &resolved,
            resolved.len(),
            protocol_ordinals,
        )
    } else {
        derived_items(
            package,
            subject,
            registry,
            binding,
            &resolved,
            resolved.len(),
        )
    };
    resolved.extend(derived);
    let first = resolved.len();
    let written =
        match composition_item::premise_items(&mut compositions, premises, &mut resolved, first) {
            Ok(written) => written,
            Err(never) => match never {},
        };
    resolved.extend(written);
    append_hyper_subject_items(package, subject, registry, &mut resolved);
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
) -> Vec<ResolvedItem> {
    // FR-124-AC-12: the subject's items are over the models its universes
    // read, not over every model the unit selects.
    let selections = read_identities(package, binding);
    derived_items_for_selections(package, subject, registry, authored, first, &selections)
}

/// The model subjects named by hyper aliases, each of which contributes its
/// own derived items after the caller's authored items (FR-173, ADR-023 HM-6).
fn append_hyper_subject_items(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    registry: &Registry,
    resolved: &mut Vec<ResolvedItem>,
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
            derived_items_for_selections(package, subject, registry, &[], first, &selections);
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
            ResolvedItem::Claim(_)
            | ResolvedItem::Composition(_)
            | ResolvedItem::Settled { .. }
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
    let written = request.derived(
        registry,
        None,
        &fsl_route::request::DerivedLimits::default(),
    );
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
                max_task_product_work: None,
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
fn protocol_derived_items(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    registry: &Registry,
    (admission, limits): (&SubjectBinding<'_>, &AnalyzeLimits),
    authored: &[ResolvedItem],
    first: usize,
    protocol_ordinals: &BTreeMap<filament_exact::NodeKey, Option<u64>>,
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
    let non_atomic =
        super::protocol_item::has_non_atomic_access(package, admission, limits, &binding);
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
            ResolvedItem::Claim(_)
            | ResolvedItem::Composition(_)
            | ResolvedItem::Settled { .. }
            | ResolvedItem::Simulation(_) => None,
        })
        .collect();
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
    let written = request.derived(
        registry,
        None,
        &fsl_route::request::DerivedLimits::default(),
    );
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
                            );
                        }
                        None => u64::try_from(repeat.index()).unwrap_or(0),
                    };
                    Some(OccurrenceKey::new(
                        node.clone(),
                        filament_exact::Origin::new(
                            filament_exact::Role::new("declaration"),
                            source_ordinal,
                        ),
                    ))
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
    ) -> Result<Value, serde_json::Error> {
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
            if let Some(max_work) = self.options.max_task_product_work {
                limits.insert("max_task_product_work".to_owned(), json!(max_work.get()));
            }
            if let Some(max_work) = self.options.max_check_work {
                limits.insert("max_check_work".to_owned(), json!(max_work.get()));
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
    /// Caller-selected function invocation identity for generated replay.
    pub invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
    /// Caller-selected source observation identity for generated replay.
    pub source_observation: Option<fsl_semantics::model::observation::DocumentRef>,
    /// The items as the caller stated them, in request order: the run
    /// refuses an item that states a limit the caller also set (FR-255
    /// "Caller limits and item limits"). Empty states no item members.
    pub selections: &'a [ItemSelection],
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
    RecordingOwner,
    NativePrefix(fsl_replay::NativeProtocolPrefixRefusal),
    Recording(crate::protocol_analysis::recording::RecordingRefusal),
}
impl std::fmt::Display for RecordingPreparationFailure {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &*self.source {
            RecordingPreparationSource::Accounting => {
                formatter.write_str("original recording accounting projection was refused")
            }
            RecordingPreparationSource::RecordingOwner => std::fmt::Display::fmt(
                self.original_preparation_source()
                    .expect("original owner source was retained before writer transfer"),
                formatter,
            ),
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
            RecordingPreparationSource::RecordingOwner => {
                return self
                    .original_preparation_source()
                    .map(|source| source as &(dyn std::error::Error + 'static));
            }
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
    fn original_preparation_source(
        &self,
    ) -> Option<&crate::protocol_analysis::recording::RecordingRefusal> {
        self.recording_settlements
            .iter()
            .find(|slot| slot.request_index() == self.request_index)
            .and_then(super::RecordingSettlement::preparation_source)
    }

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
            RecordingPreparationSource::RecordingOwner => {
                self.original_preparation_source()?.native_prefix()
            }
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

/// Negotiate `run`'s items with `negotiate`, analyze them under `cancel`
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
    negotiate: &dyn Negotiate,
    cancel: &Cancel,
) -> Result<(Value, u8), AnalyzeDocumentError> {
    settle_run(run, negotiate, cancel).map(|settled| (settled.document, settled.exit_code))
}

/// Write an FR-621 document with cvc5 temporal SMT outcomes.
///
/// Outcomes are joined to the run by request index. FSL keeps its own primary
/// record for non-certificate outcomes; a supplied certificate settlement
/// adds checker metadata. The writer applies each outcome's Z3 run, or an
/// explicit absent run when the list is empty, through FR-290-AC-16.
///
/// # Errors
///
/// As [`analyze_document`], and [`AnalyzeDocumentError::TemporalSmtOutcome`]
/// when an outcome duplicates or does not match a negotiated temporal item,
/// carries multiple cross-check runs, or the FR-290 table refuses the run.
#[implements("FR-290-AC-16")]
pub fn analyze_document_with_temporal_smt_outcomes(
    run: AnalyzeRun<'_>,
    negotiate: &dyn Negotiate,
    cancel: &Cancel,
    evidence: Vec<TemporalSmtOutcomeEvidence>,
) -> Result<(Value, u8), AnalyzeDocumentError> {
    settle_run_with_temporal_smt_outcomes(run, negotiate, cancel, evidence)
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
    /// Each item's FR-621 entry, in [`Self::records`] order.
    pub items: Vec<Value>,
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

/// Negotiate `run`'s items with `negotiate`, run them under `cancel`
/// (sending each external provider its one request after every item is
/// negotiated, FR-950) and settle each as one record: the one settlement
/// path `analyze` and `run` share (FR-961, FR-963).
///
/// # Errors
///
/// As [`analyze_document`].
pub fn settle_run(
    run: AnalyzeRun<'_>,
    negotiate: &dyn Negotiate,
    cancel: &Cancel,
) -> Result<SettledRun, AnalyzeDocumentError> {
    settle_run_for_operation(
        run,
        negotiate,
        cancel,
        Vec::new(),
        fsl_replay::Operation::Analyze,
    )
}

/// [`settle_run`] with the `prove` operation identity and its shared
/// `aggregate`/`registry` outcome members.
#[implements("FSpec-FR-833-AC-1")]
pub fn settle_prove_run(
    run: AnalyzeRun<'_>,
    negotiate: &dyn Negotiate,
    cancel: &Cancel,
) -> Result<SettledRun, AnalyzeDocumentError> {
    settle_run_for_operation(
        run,
        negotiate,
        cancel,
        Vec::new(),
        fsl_replay::Operation::Prove,
    )
}

/// [`settle_run`] with cvc5 temporal SMT outcomes supplied by request index.
/// The request-indexed entries are the exact temporal SMT outcomes the caller
/// received; ordinary temporal engine results are absent from this slice.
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
    negotiate: &dyn Negotiate,
    cancel: &Cancel,
    evidence: Vec<TemporalSmtOutcomeEvidence>,
) -> Result<SettledRun, AnalyzeDocumentError> {
    settle_run_for_operation(
        run,
        negotiate,
        cancel,
        evidence,
        fsl_replay::Operation::Analyze,
    )
}

#[implements("FR-620-AC-18")]
fn settle_run_for_operation<'a>(
    run: AnalyzeRun<'a>,
    negotiate: &dyn Negotiate,
    cancel: &'a Cancel,
    evidence: Vec<TemporalSmtOutcomeEvidence>,
    operation: fsl_replay::Operation,
) -> Result<SettledRun, AnalyzeDocumentError> {
    with_settlement(
        run,
        negotiate,
        cancel,
        evidence,
        operation,
        |_, _, _, _, _, _, _, execute| execute(),
    )?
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
    negotiate: &dyn Negotiate,
    cancel: &'a Cancel,
    visit: impl FnOnce(AdmittedAnalyze<'_, AnalyzeDocumentError>) -> R,
) -> Result<R, AnalyzeDocumentError> {
    let source_owner = run.package;
    let certification = run.certification;
    with_settlement(
        run,
        negotiate,
        cancel,
        Vec::new(),
        fsl_replay::Operation::Analyze,
        |selected, requests, claim_names, routes, required, emission, reference_budget, execute| {
            visit(AdmittedAnalyze::new(
                AnalyzeSelection {
                    registry,
                    emission,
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
fn with_settlement<'a, R>(
    run: AnalyzeRun<'a>,
    negotiate: &dyn Negotiate,
    cancel: &'a Cancel,
    evidence: Vec<TemporalSmtOutcomeEvidence>,
    operation: fsl_replay::Operation,
    visit: impl FnOnce(
        Vec<(RequestIndex, BackendId)>,
        Vec<Value>,
        Vec<String>,
        BTreeMap<RequestIndex, super::ItemRoute>,
        BTreeMap<RequestIndex, bool>,
        Option<&fsl_package::Emission>,
        fsl_eval::simulation::model::ReferenceBudget,
        Box<dyn FnOnce() -> Result<SettledRun, AnalyzeDocumentError> + '_>,
    ) -> R,
) -> Result<R, AnalyzeDocumentError> {
    let AnalyzeRun {
        package,
        binding,
        provision,
        items,
        engines,
        limits,
        certification,
        selections,
        invocation,
        source_observation,
    } = run;
    limits
        .engines
        .admit_source_items(package, &binding, selections, &items)
        .map_err(AnalyzeDocumentError::from)?;
    refuse_clock_claim_items(package, &items)?;
    let source_read = crate::provider::read_package_with_graph(
        package,
        binding.packages,
        limits.emit,
        limits.read,
        &super::clause_item::clock_selections(package, &provision),
    );
    let source_read = match source_read {
        (Err(crate::provider::NotAdmitted::Refused(refusal)), _) => {
            return Err(AnalyzeDocumentError::from(super::AnalyzeRefusal::Package(
                refusal,
            )));
        }
        (Err(crate::provider::NotAdmitted::HostAllocationFailed(failure)), _) => {
            return Err(AnalyzeDocumentError::from(
                super::AnalyzeRefusal::HostAllocationFailed(failure),
            ));
        }
        read => read,
    };
    // Reduction admission and later settlement share the original prepared
    // owners and native-join allowance, after the native package admission.
    let mut analysis = super::RunInput::source(package);
    analysis.invocation = invocation.clone();
    analysis.source_observation = source_observation.clone();
    let reference_budget = (
        std::sync::Arc::new(std::sync::Mutex::new(limits.read.native_join_budget())),
        super::reference_output::identity_limits(&limits),
    );
    analysis.model = analysis
        .model
        .with_reference_budget(reference_budget.0.clone(), reference_budget.1);
    analysis
        .model
        .prepare_normalized_models(binding.packages, limits.normalization)
        .map_err(|failure| AnalyzeDocumentError::from(super::AnalyzeRefusal::Binding(failure)))?;
    let requires_function_invocation = items.iter().any(|item| match item {
        ResolvedItem::Claim(claim) => super::claim_requires_function_invocation(
            &analysis.model,
            &binding,
            &claim.item,
            super::claim_item_family(package, &claim.item),
        ),
        ResolvedItem::Simulation(_)
        | ResolvedItem::Composition(_)
        | ResolvedItem::Settled { .. } => false,
    });
    if requires_function_invocation {
        match invocation.as_ref() {
            None => {
                return Err(AnalyzeDocumentError::from(
                    super::AnalyzeRefusal::InvocationRequired,
                ));
            }
            Some(reference) if !reference.is_named() => {
                return Err(AnalyzeDocumentError::from(
                    super::AnalyzeRefusal::InvocationInvalid,
                ));
            }
            _ => {}
        }
        match source_observation.as_ref() {
            None => {
                return Err(AnalyzeDocumentError::from(
                    super::AnalyzeRefusal::SourceObservationRequired,
                ));
            }
            Some(reference) if reference.authority.is_empty() || reference.identity.is_empty() => {
                return Err(AnalyzeDocumentError::from(
                    super::AnalyzeRefusal::SourceObservationInvalid,
                ));
            }
            _ => {}
        }
    }
    let Negotiation {
        components,
        gates,
        negotiated,
        unrouted_items,
        settled,
        echoes,
        simulations,
    } = negotiate_items(
        items,
        negotiate,
        &ItemReads {
            admit: &|item| admit_reductions(&analysis.model, &binding, &limits, item),
            extent: &|item| source_request_extent(package, item),
            owner: &|claim| {
                package
                    .checker_record()
                    .owning_model(claim.node())
                    .map(str::to_owned)
            },
            family: &|kind, claim| crate::claim_family::claim_family(package, kind, claim),
            engines: limits.engines,
        },
    )?;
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
    let selected = negotiated
        .iter()
        .filter_map(|item| {
            item.disposition
                .target()
                .map(|target| (item.item.request_index, target.id().clone()))
        })
        .collect();
    let requests = echoes.values().map(|echo| echo.request.clone()).collect();
    let required = echoes
        .iter()
        .map(|(index, echo)| (*index, echo.required))
        .collect();
    let claim_names = echoes
        .values()
        .map(|echo| echo.claim_name.clone())
        .collect();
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
            cancel,
            certification,
            source_read: Some(source_read),
        },
        |emission, source_input, analyze| {
            let execute = Box::new(move || {
                let mut outcome = analyze().map_err(analysis_failure)?.into_value();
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
                    if settled.contains_key(&index)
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
                    let subject = fsl_eval::model_subject::ModelSubject {
                        simulation: super::request::simulation(&source_input, binding, &limits),
                        proof_bounds: temporal.proof_bounds.clone(),
                    };
                    if fsl_replay::SubjectIdentity::of(&subject) != *evidence.subject() {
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
                        if settlement.checker() == Some(fsl_replay::CertificateChecker::SmtProof) {
                            let clause_node = package
                                .checked()
                                .temporal_clauses()
                                .iter()
                                .find(|node| {
                                    node.identity() == matching_item.item.claim.node()
                                        && node.claim() == matching_item.item.claim.origin()
                                })
                                .ok_or(AnalyzeDocumentError::Fault)?;
                            let expected_digests = match settlement.value() {
                                TerminalValue::Proved {
                                    basis: fsl_replay::ProofBasis::BoundedComplete { depth },
                                    certification: fsl_replay::Certification::Certified,
                                } => {
                                    vec![fsl_replay::smt_query_digest(
                                        &fsl_replay::encode_temporal_smt_query(
                                            &subject,
                                            clause_node.clause(),
                                            fsl_replay::SmtQueryKind::Unrolling { depth: *depth },
                                            &encoding,
                                        )
                                        .map_err(|_| AnalyzeDocumentError::Fault)?,
                                    )]
                                }
                                TerminalValue::Proved {
                                    basis: fsl_replay::ProofBasis::Inductive { depth },
                                    certification: fsl_replay::Certification::Certified,
                                } => vec![
                                    fsl_replay::smt_query_digest(
                                        &fsl_replay::encode_temporal_smt_query(
                                            &subject,
                                            clause_node.clause(),
                                            fsl_replay::SmtQueryKind::InductionBase {
                                                depth: *depth,
                                            },
                                            &encoding,
                                        )
                                        .map_err(|_| AnalyzeDocumentError::Fault)?,
                                    ),
                                    fsl_replay::smt_query_digest(
                                        &fsl_replay::encode_temporal_smt_query(
                                            &subject,
                                            clause_node.clause(),
                                            fsl_replay::SmtQueryKind::InductionStep {
                                                depth: *depth,
                                            },
                                            &encoding,
                                        )
                                        .map_err(|_| AnalyzeDocumentError::Fault)?,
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
                let mut simulated = Vec::new();
                for item in &simulations {
                    match super::simulation_item::simulate(
                        &source_input,
                        binding,
                        &limits,
                        item,
                        cancel,
                        &mut output_admission,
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
                        graphs: outcome.graphs,
                    },
                    settled,
                    &echoes,
                    &targets,
                    &routes,
                    &simulated,
                    engines,
                    operation,
                    &limits,
                    source_input
                        .reference_budget()
                        .map(|(budget, limits)| (std::sync::Arc::clone(budget), limits))
                        .as_ref(),
                    Some(cancel),
                )
            });
            visit(
                selected,
                requests,
                claim_names,
                admitted_routes,
                required,
                emission,
                reference_budget,
                execute,
            )
        },
    )
    .map_err(analysis_failure)
}

#[implements("FR-620-AC-21")]
fn analysis_failure(
    failure: fsl_foundation::diagnostic::StageFailure<super::AnalyzeRefusal>,
) -> AnalyzeDocumentError {
    match failure {
        fsl_foundation::diagnostic::StageFailure::Refused(refusal) => {
            AnalyzeDocumentError::from(refusal)
        }
        _ => AnalyzeDocumentError::Fault,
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
        use std::sync::Arc;

        for checks in [0, 1] {
            let inline = TerminalRecord::proved(index(1), BackendId::new("fixture"), checks);
            assert_eq!(super::is_nonvacuous_proof(inline.value()), checks > 0);
            let (parts, value) = inline.into_parts();
            let original = Arc::new(value);
            let shared = parts.with_value(TerminalValue::Shared(Arc::clone(&original)));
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
            let (parts, value) = composition.into_parts();
            let composition_source = Arc::new(value);
            let composition = parts
                .with_value(TerminalValue::Shared(Arc::clone(&composition_source)))
                .cap_certification_from_bytes();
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
    /// FR-623's admission of an item's pending `reductions`.
    admit: &'r dyn Fn(&mut ClaimItem) -> Result<(), super::reduction_item::ReductionIssue>,
    /// Extent facts from this item's original checked requirement owner.
    extent: &'r dyn Fn(&ClaimItem) -> Result<Option<Value>, serde_json::Error>,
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
    settled: BTreeMap<RequestIndex, (Option<String>, TerminalRecord)>,
    echoes: BTreeMap<RequestIndex, Echo>,
    simulations: Vec<super::SimulationItem>,
}

/// Negotiate `items` with `negotiate`, reading the package through `reads`:
/// the one negotiation both routes share.
#[implements("FR-633-AC-1", "FR-633-AC-2", "FR-633-AC-3")]
fn negotiate_items(
    items: Vec<ResolvedItem>,
    negotiate: &dyn Negotiate,
    reads: &ItemReads<'_>,
) -> Result<Negotiation, AnalyzeDocumentError> {
    let mut negotiated = Vec::new();
    // Items negotiation ran for but no route reads: settled by its
    // `unsupported` disposition.
    let mut unrouted_items: Vec<RequestIndex> = Vec::new();
    let mut settled: BTreeMap<RequestIndex, (Option<String>, TerminalRecord)> = BTreeMap::new();
    let mut echoes: BTreeMap<RequestIndex, Echo> = BTreeMap::new();
    let mut simulations: Vec<super::SimulationItem> = Vec::new();
    let mut components = BTreeMap::new();
    let mut gates = BTreeMap::new();
    for resolved in items {
        let (claim, owner, before, required, named) = match resolved {
            ResolvedItem::Simulation(item) => {
                simulations.push(*item);
                continue;
            }
            ResolvedItem::Settled { claim_name, record } => {
                settled.insert(record.request_index(), (claim_name, *record));
                continue;
            }
            ResolvedItem::Claim(claim) => (*claim, None, None, Vec::new(), Default::default()),
            ResolvedItem::Composition(derived) => {
                let CompositionClaim {
                    claim,
                    owner,
                    settled,
                    required,
                    components: named,
                } = *derived;
                (claim, owner, settled, required, named)
            }
        };
        let ResolvedClaim {
            mut item,
            claim_name,
            candidates,
            subject,
            unrouted,
        } = claim;
        let admitted = (reads.admit)(&mut item);
        let mut echo = item
            .request_item_wire(&subject)
            .map_err(|_| AnalyzeDocumentError::Fault)?;
        // Schedulability extent was derived from the resolved candidates:
        // EN-7 is unbounded even when the original claim's generic extent is
        // bounded. Keep that route decision in both request echoes.
        if item.kind != Capability::Schedulability
            && !(item.kind == Capability::Composition
                && matches!(item.form, Some(ItemForm::Composition(_))))
        {
            if let Some(extent) = (reads.extent)(&item).map_err(|_| AnalyzeDocumentError::Fault)? {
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
            },
        );
        if let Some(record) = before {
            // FR-1044: settled before negotiation, with its echo.
            settled.insert(item.request_index, (None, *record));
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
            settled.insert(item.request_index, (None, record));
            continue;
        }
        let (disposition, diagnostic) = negotiate.negotiate(&item, &candidates);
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
            settled.insert(
                item.request_index,
                (
                    None,
                    TerminalRecord::disposition_unsupported(
                        item.request_index,
                        fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
                        detail,
                    ),
                ),
            );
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
        settled,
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
struct SettledParts {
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
    graphs: super::DocumentGraphs,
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
#[implements("FR-621-AC-42")]
fn write_run(
    mut outcome: SettledParts,
    settled: BTreeMap<RequestIndex, (Option<String>, TerminalRecord)>,
    echoes: &BTreeMap<RequestIndex, Echo>,
    targets: &BTreeMap<RequestIndex, BackendId>,
    routes: &BTreeMap<RequestIndex, super::ItemRoute>,
    simulated: &[(Value, Category)],
    engines: &Engines,
    operation: fsl_replay::Operation,
    limits: &AnalyzeLimits,
    original: Option<&fsl_eval::simulation::model::ReferenceBudget>,
    cancel: Option<&Cancel>,
) -> Result<SettledRun, AnalyzeDocumentError> {
    let mut output_admission = outcome.output_admission;
    let mut records: Vec<TerminalRecord> = outcome.records;
    let mut details: BTreeMap<_, _> = outcome
        .details
        .into_iter()
        .map(|detail| (detail.request_index, detail))
        .collect();
    let mut settled_names = BTreeMap::new();
    let mut settled_diagnostic_items = Vec::new();
    for (index, (name, record)) in settled {
        settled_names.insert(index, name);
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
    if let Some(request_index) = outcome
        .recording_settlements
        .iter()
        .find(|slot| slot.preparation_source().is_some())
        .map(super::RecordingSettlement::request_index)
    {
        return Err(AnalyzeDocumentError::RecordingPreparation(
            RecordingPreparationFailure {
                request_index,
                source: Box::new(RecordingPreparationSource::RecordingOwner),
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
        let admitted = match (original, cancel) {
            (Some(original), Some(cancel)) => {
                fsl_replay::protocol_analysis::admit_recording_read_charge(
                    original,
                    cancel,
                    filament_contract_model::NativeJoinChargeKind::Work,
                    0,
                    at,
                )
            }
            _ => Err(fsl_replay::NativeProtocolPrefixRefusal::Fault(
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
            )
        })
        .max_by_key(|stage| super::stage_rank(*stage))
        .unwrap_or(fsl_replay::OutcomeStage::S4);
    let base = super::analyze_document_routed_with_conformance(
        &mut records,
        &outcome.counterexamples,
        routes,
        BTreeMap::new(),
        &outcome.shared_recording_outputs,
        &outcome.item_diagnostics,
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
    let mut document = outcome_document_data_value(&base, operation)?;
    let written: Vec<Value> = document["items"].as_array().cloned().unwrap_or_default();
    let mut items = Vec::with_capacity(records.len());
    let mut unavailable = BTreeSet::new();
    let mut gaps = Vec::new();
    for (record, mut written) in records.iter_mut().zip(written) {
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
            Some(slot) => Some(slot.take_payload().ok_or(AnalyzeDocumentError::Fault)?),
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
            ),
        }
        .map_err(accounting_document_error)?;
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
                    claim_name
                        .as_deref()
                        .and_then(|name| replay_target(found, name))
                })
        })
        .flatten();
        let mut axes = OutcomeAxes::of_record(record.value(), disposed);
        if !disposed {
            if let Some(super::Counterexample::StateGraph(graph)) = outcome
                .counterexamples
                .iter()
                .find(|found| found.request_index == index)
                .map(|found| &found.counterexample)
            {
                axes.settlement = Some(graph.record.basis);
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
                scoped: echo.is_some_and(|echo| echo.scoped),
                axes,
                producer: record
                    .producer(targets.get(&index))
                    .map(|backend| backend.as_str().to_owned()),
                disposed,
                smt_cross_check_disagreement: smt_cross_check_disagreement_note(record),
            },
            Some(&mut output_admission),
        )?;
        if let Err(error) = hold_item(&mut item, &outcome.graphs, echo) {
            let AnalyzeDocumentError::Identity(HeldIdentityError::NoGraph(cause)) = error else {
                return Err(error);
            };
            *record = unavailable_graph_record(index, &cause)?;
            item =
                unavailable_graph_item(record, item["claim_name"].clone(), &mut output_admission)?;
            unavailable.insert(index);
        }
        if required
            && !(is_nonvacuous_proof(record.value())
                || matches!(record.value(), TerminalValue::Measured(_)))
        {
            gaps.push(json!({"request_index": index.get(), "reason": "not-proved",
                "result": item["record"]["result"].as_str().unwrap_or("invalid-request")}));
        }
        items.push(item);
    }
    let mut simulated_categories = Vec::with_capacity(simulated.len());
    for (written, category) in simulated {
        let mut item = written.clone();
        if let Err(error) = hold_item(&mut item, &outcome.graphs, None) {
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
                &mut output_admission,
            )?;
            gaps.push(json!({"request_index": index.get(), "reason": "not-proved",
                "result": item["record"]["result"].as_str().unwrap_or("invalid-request")}));
            unavailable.insert(index);
            records.push(record);
        } else {
            simulated_categories.push(*category);
        }
        items.push(item);
    }
    records.sort_by_key(TerminalRecord::request_index);
    items.sort_by_key(|item| item["request_index"].as_u64().unwrap_or(u64::MAX));
    if operation == fsl_replay::Operation::Prove {
        project_prove_results(&mut items)?;
    }
    let counterexamples: Vec<_> = outcome
        .counterexamples
        .into_iter()
        .filter(|found| !unavailable.contains(&found.request_index))
        .collect();
    if !unavailable.is_empty() {
        let routes = routes
            .iter()
            .filter(|(index, _)| !unavailable.contains(index))
            .map(|(index, route)| (*index, *route))
            .collect();
        let base = super::analyze_document_routed(
            &mut records,
            &counterexamples,
            &routes,
            &mut output_admission,
        )
        .map_err(outcome_item_document_error)?;
        category = base.category();
        document = outcome_document_data_value(&base, operation)?;
        if document["category"] != "internal-failure" {
            document["last_stage"] =
                serde_json::to_value(entered_stage).map_err(|_| AnalyzeDocumentError::Fault)?;
        }
    }
    document["items"] = Value::Array(items.clone());
    document["aggregate"] = json!({
        "status": if gaps.is_empty() { "complete" } else { "incomplete" },
        "gaps": gaps,
    });
    // FR-635 "Outputs": `{backend, tool}` of every registered backend,
    // sorted by backend.
    let mut registry: Vec<RegistryEntry> = engines
        .tools()
        .map(|(descriptor, tool)| RegistryEntry {
            backend: descriptor.id().clone(),
            tool: tool.clone(),
        })
        .collect();
    registry.sort_unstable_by(|left, right| {
        (left.backend.as_str(), &left.tool).cmp(&(right.backend.as_str(), &right.tool))
    });
    document["registry"] = Value::Array(registry.iter().map(RegistryEntry::wire).collect());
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
        items,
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
    if matches!(cause, super::GraphUnavailable::EmitRefused(refusal) if refusal.cause().is_none()) {
        return Err(HeldIdentityError::NoGraph(cause.clone()).into());
    }
    let reason = match cause {
        super::GraphUnavailable::EmitRefused(refusal) => refusal.to_string(),
        super::GraphUnavailable::NotEmitted => {
            "the package has no complete emitted node graph".to_owned()
        }
        super::GraphUnavailable::Unreadable(reason) => reason.clone(),
    };
    Ok(TerminalRecord::disposition_unavailable_graph(
        index,
        cause.code(),
        CatalogCode::new(
            cause.code().as_str(),
            cause.cause().unwrap_or("invalid-value"),
        ),
        Map::from_iter([("reason".to_owned(), json!(reason))]),
    ))
}

#[implements("FR-621-AC-37", "FR-226-AC-6", "FSpec-FR-331-AC-87")]
fn accounting_document_error(
    error: fsl_replay::outcome::accounting::AccountingError,
) -> AnalyzeDocumentError {
    match error {
        fsl_replay::outcome::accounting::AccountingError::OutputAdmission(failure) => {
            AnalyzeDocumentError::OutputAdmission(failure)
        }
        original => AnalyzeDocumentError::Accounting(original),
    }
}

/// A graph stop carries no request locus or evidence requiring that graph.
#[implements("FR-621-AC-30")]
fn unavailable_graph_item(
    record: &mut TerminalRecord,
    claim_name: Value,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Value, AnalyzeDocumentError> {
    let base = super::analyze_document_routed(
        std::slice::from_mut(record),
        &[],
        &BTreeMap::new(),
        output_owner,
    )
    .map_err(outcome_item_document_error)?;
    let written = serde_json::to_value(base.items())
        .map_err(|_| AnalyzeDocumentError::Fault)?
        .as_array()
        .and_then(|items| items.first())
        .cloned()
        .ok_or(AnalyzeDocumentError::Fault)?;
    item_document(
        written,
        ItemMembers {
            recording_payload: None,
            accounting: fsl_replay::outcome::accounting::ItemAccounting::from_terminal_using(
                record,
                output_owner,
            )
            .map_err(accounting_document_error)?,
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
    )
}

fn outcome_document_data_value(
    document: &fsl_replay::OutcomeDocument,
    operation: fsl_replay::Operation,
) -> Result<Value, AnalyzeDocumentError> {
    let items = serde_json::to_value(document.items()).map_err(|_| AnalyzeDocumentError::Fault)?;
    let diagnostics =
        serde_json::to_value(document.diagnostics()).map_err(|_| AnalyzeDocumentError::Fault)?;
    let result =
        serde_json::to_value(document.result_data()).map_err(|_| AnalyzeDocumentError::Fault)?;
    let mut value = json!({
        "format": fsl_replay::OUTCOME_FORMAT,
        "operation": operation,
        "last_stage": document.last_stage(),
        "category": document.category().as_str(),
        "items": items,
        "diagnostics": diagnostics,
        "artifacts": [],
        "result": result,
    });
    if document.empty_lifecycle_members() {
        value["registry"] = json!([]);
        value["aggregate"] = json!({"status": "incomplete", "gaps": []});
    }
    Ok(value)
}

/// Whether an item of `kind` has an activation scope, so it carries
/// FR-622's `axes`.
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
            ResolvedItem::Claim(claim) => Some(claim.claim_name.as_str()),
            ResolvedItem::Settled { claim_name, .. } => claim_name.as_deref(),
            ResolvedItem::Simulation(_) | ResolvedItem::Composition(_) => None,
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
    graphs: &super::DocumentGraphs,
    echo: Option<&Echo>,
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
            .unwrap_or(&Err(super::GraphUnavailable::NotEmitted)),
        None => &graphs.own,
    }
    .as_ref()
    .map_err(|cause| held_identity::HeldIdentityError::NoGraph(cause.clone()))?;
    if let Some(unavailable) = graphs.unavailable_nodes.get(&dependency.map(str::to_owned)) {
        held_identity::ensure_available(item, unavailable)?;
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
    *item = held_identity::hold(item, graph, scope.as_ref(), model)?;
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
/// parameters belong to by `function`. The in-process engines produce no
/// protocol-refinement counterexample, so FR-071's `protocol_refinement`
/// target has no variant to come from here.
fn replay_target(found: &super::ItemCounterexample, name: &str) -> Option<Value> {
    let qualified = name.split("::").collect::<Vec<_>>().join(".");
    Some(match &found.counterexample {
        super::Counterexample::Assignments(_) => json!({"function": qualified}),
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
            member.insert("at".to_owned(), at.clone().into());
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
            return fsl_replay::spine::undefined_item_disposition_value(
                fsl_replay::undefined_reason(cause),
            )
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
    let Value::Object(mut record) = written else {
        return Err(AnalyzeDocumentError::Fault);
    };
    record.remove("accounting");
    let terminal_record = record.remove("record");
    let record_diagnostic = terminal_record
        .as_ref()
        .and_then(|record| record.get("diagnostic").cloned());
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
    item.insert(
        "accounting".to_owned(),
        serde_json::to_value(accounting).map_err(|_| AnalyzeDocumentError::Fault)?,
    );
    item.insert("request_index".to_owned(), index);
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
    if let Some(certificate) = certificate {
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
    let mut spelled = None;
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
        spelled = Some(counterexample.clone());
        if let Some(target) = target.filter(|_| refinement_replay.is_none()) {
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
            let disposition =
                match fsl_replay::temporal_disposition_json(evaluation, spelled.clone(), owner) {
                    Ok(disposition) => Some(disposition),
                    Err(fsl_replay::NativeRunResultError::Witness(error)) => {
                        return Err(error.into())
                    }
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
    if let Some(backend) = producer {
        record.insert("backend".to_owned(), json!(backend));
    }
    item.insert("record".to_owned(), Value::Object(record));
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
    let accounting =
        fsl_replay::outcome::accounting::ItemAccounting::from_terminal_using(record, output_owner)
            .map_err(accounting_document_error)?;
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
mod graph_failure_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-621-AC-32")]
    #[test]
    fn a_cause_less_emission_failure_keeps_its_original_typed_representation() {
        let cause = super::super::GraphUnavailable::EmitRefused(Box::new(
            fsl_package::EmitRefusal::SourceMapInvariant,
        ));
        let error = unavailable_graph_record(RequestIndex::new(0), &cause)
            .expect_err("there is no published item catalog cause to invent");
        assert!(
            matches!(error, AnalyzeDocumentError::Identity(HeldIdentityError::NoGraph(original)) if original == cause)
        );
    }
}

#[cfg(test)]
mod verdict_locus_tests {
    use ix_trace_rs::trace;
    use serde_json::json;

    /// An undefined witness's `where` takes the claim locus, as the
    /// rejection cause does; any other witness value is left as written.
    #[trace("FSpec-TC-359", "FSpec-FR-408-AC-11")]
    #[test]
    fn an_undefined_witness_value_takes_the_claim_locus() {
        let locus = json!({"unit": "claim"});
        let at = json!({"test": 0, "trace_index": "3"});
        let mut verdict = json!({
            "decision": {"type": "rejected"},
            "witnesses": [
                {"value": {"type": "undefined-evaluation", "where": at}},
                {"value": {"type": "event", "value": false}},
            ],
        });

        super::name_rejection_locus(&mut verdict, &locus);

        assert_eq!(
            verdict["witnesses"],
            json!([
                {"value": {"type": "undefined-evaluation",
                    "where": {"test": 0, "trace_index": "3", "locus": {"unit": "claim"}}}},
                {"value": {"type": "event", "value": false}},
            ])
        );
    }
}

#[cfg(test)]
mod item_notes_tests {
    use ix_trace_rs::trace;
    use serde_json::json;

    /// FR-621 "Item notes": an item holding notes from both sources writes
    /// every one, ascending by `code` in byte order, then each
    /// `witness-omitted` by `test` as a number.
    #[trace("TC-3136", "FR-621-AC-15")]
    #[test]
    fn an_item_keeps_every_note_in_code_order() {
        let omitted = |test: &str| {
            json!({"code": "witness-omitted",
                "details": {"test": test, "trace": "3", "at": "/value"}})
        };
        let disagreement = json!({"code": "smt-cross-check-disagreement",
            "details": {"tool": "z3", "primary": "proved", "cross_check": "refuted"}});
        let written = json!({"request_index": 0, "category": "success",
            "result": "measured", "notes": [omitted("9"), omitted("10")]});

        let item = super::item_document(
            written,
            super::ItemMembers {
                recording_payload: None,
                accounting: fsl_replay::outcome::accounting::ItemAccounting::new(
                    fsl_foundation::RequestIndex::new(0),
                    fsl_replay::outcome::accounting::AccountingSettlement::Result,
                )
                .expect("safe request index"),
                claim_name: None,
                request: None,
                identity: None,
                target: None,
                detail: None,
                scoped: false,
                axes: fsl_replay::OutcomeAxes::of_record(&fsl_replay::TerminalValue::Failed, false),
                producer: None,
                disposed: false,
                smt_cross_check_disagreement: Some(disagreement.clone()),
            },
            None,
        )
        .expect("complete item");

        assert_eq!(
            item["notes"],
            json!([disagreement, omitted("9"), omitted("10")]),
            "{item}"
        );
        assert!(item["record"].get("notes").is_none(), "{item}");
    }
}

#[cfg(test)]
mod funded_projection_error_tests {
    use super::*;
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-621-AC-37", "FSpec-FR-331-AC-87")]
    #[ignore = "QSL-4360: replace the zero-budget synthetic projection fixture with a current admitted output owner"]
    fn graph_stop_projection_retains_the_original_output_owner_denial() {
        let mut record = unavailable_graph_record(
            RequestIndex::new(3),
            &super::super::GraphUnavailable::NotEmitted,
        )
        .expect("the native unavailable-graph disposition is well formed");
        let original_category = record.value().category();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 10_000,
            output_bytes: 0,
        });
        let error = unavailable_graph_item(&mut record, Value::String("claim".into()), &mut owner)
            .expect_err("the original request owner refuses item wire materialization");
        let AnalyzeDocumentError::CauseCodec(original) = &error else {
            panic!("the item boundary must retain its exact codec error: {error:?}");
        };
        let failure = original
            .output_admission_failure()
            .expect("original output denial");
        assert!(matches!(failure, OutputAdmissionFailure::OutputBytes {
            limit: 0, consumed: 0, requested,
        } if *requested > 0));
        let original_failure = std::ptr::from_ref(failure);
        let diagnostic = fsl_replay::OutcomeDiagnostic::from_cause_codec_error(original);
        let diagnostic = serde_json::to_value(diagnostic).expect("canonical typed diagnostic");
        assert_eq!(diagnostic["code"], "stage_limit_exceeded");
        assert_eq!(diagnostic["cause"], "output-bytes-exceeded");
        assert_eq!(
            diagnostic["details"],
            serde_json::json!({
                "limit_kind": "output_bytes", "limit": 0, "consumed": 0,
            })
        );
        let AnalyzeDocumentError::CauseCodec(original) = &error else {
            panic!("diagnostic projection retains its original error");
        };
        assert!(std::ptr::eq(
            original.output_admission_failure().unwrap(),
            original_failure
        ));
        assert_eq!(owner.output_bytes(), 0);
        assert_eq!(record.request_index(), RequestIndex::new(3));
        assert!(record.backend().is_none());
        assert!(record.settled_by_disposition());
        assert_eq!(record.value().category(), original_category);
    }

    #[test]
    #[trace("FR-621-AC-37", "FSpec-FR-331-AC-87")]
    fn graph_stop_projection_succeeds_with_its_declared_owner_and_keeps_malformed_faults_distinct()
    {
        let mut record = unavailable_graph_record(
            RequestIndex::new(3),
            &super::super::GraphUnavailable::NotEmitted,
        )
        .expect("the native unavailable-graph disposition is well formed");
        let original_category = record.value().category();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 10_000,
            output_bytes: 4096,
        });
        let item = unavailable_graph_item(&mut record, Value::String("claim".into()), &mut owner)
            .expect("the declared sufficient owner admits the same native projection");
        assert_eq!(item["request_index"], 3);
        assert!(owner.output_bytes() > 0);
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
mod probabilistic_input_tests {
    use super::*;
    use ix_trace_rs::trace;

    pub(super) fn checked_package() -> CheckedPackage {
        use filament_semantic_value::checking::{CheckMode, CheckingLimits};
        let documents = crate::shared_world::ModelDocuments::without_models();
        let graph = crate::shared_world::declarations(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function noop using v(): Boolean pure { true }",
            &crate::shared_world::UnitSource {
                authority: "test",
                identity: "raw-only-probabilistic",
                path: "raw-only-probabilistic.native",
            },
            "raw-only-probabilistic",
            &documents.packages,
            crate::shared_world::OperationClauses::Unparsed,
            Vec::new(),
        )
        .expect("the empty model package fixture assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("the empty model package fixture checks");
        CheckedPackage::link(graph)
    }

    #[test]
    fn source_selection_does_not_treat_raw_only_probabilistic_input_as_absent() {
        let package = checked_package();
        let selection = ItemSelection {
            probabilistic: Some(serde_json::json!({"evidence": "exact"})),
            ..ItemSelection::default()
        };
        let claim = OccurrenceKey::new(
            crate::test_ids::node_key("raw-only-probabilistic"),
            filament_exact::Origin::new(filament_exact::Role::new("claim"), 0),
        );
        let refused = match resolve_probabilistic_selection(
            RequestIndex::new(0),
            "P",
            &selection,
            &package,
            &claim,
            Capability::ProbabilisticSatisfaction,
        ) {
            Err(refused) => refused,
            Ok(_) => panic!("the source route must reject a raw-only member"),
        };
        let ResolvedItem::Settled { record, .. } = refused else {
            panic!("raw-only probabilistic input settles as an invalid item");
        };
        assert_eq!(record.value().category(), Category::Refusal);
    }

    /// A malformed edge value follows the same item-level resolution path as
    /// a malformed probabilistic selection from the request.
    #[test]
    fn invalid_typed_probabilistic_input_keeps_the_item_level_invalid_value() {
        let resolved = resolve_probabilistic_input(
            RequestIndex::new(3),
            "P95",
            &ProbabilisticSelectionInput {
                selection: Err(()),
                stated_limits: Vec::new(),
            },
            EvidenceKind::Statistical,
            false,
        );
        let Err(ResolvedItem::Settled { claim_name, record }) = resolved else {
            panic!("a malformed item member settles instead of entering analysis");
        };
        assert_eq!(claim_name.as_deref(), Some("P95"));
        assert_eq!(record.value().category(), Category::Refusal);
        assert!(record.settled_by_disposition());
        assert_eq!(
            record.diagnostic().map(|code| code.to_string()).as_deref(),
            Some("invalid_runtime_input/invalid-value")
        );
        assert_eq!(
            record
                .diagnostic_detail()
                .and_then(|detail| detail.get("member"))
                .and_then(Value::as_str),
            Some("probabilistic")
        );
    }

    #[test]
    #[trace("FR-741-AC-2")]
    fn empty_typed_selection_keeps_claim_dependent_evidence_and_long_run_defaults() {
        let empty = ProbabilisticSelectionInput {
            selection: Ok(ProbabilisticSelection::default()),
            stated_limits: Vec::new(),
        };
        let exact = probabilistic_item(&empty, EvidenceKind::Exact, false)
            .expect("an omitted selection uses exact evidence for an exact-only claim");
        assert_eq!(exact.evidence, EvidenceKind::Exact);

        let long_run = probabilistic_item(&empty, EvidenceKind::Statistical, true)
            .expect("the claim supplies the evidence default for a long-run form");
        assert_eq!(long_run.evidence, EvidenceKind::Statistical);
        assert!(matches!(
            long_run.method,
            Some(fsl_replay::statistical::StatisticalMethod::Regenerative {
                min_cycles: DEFAULT_MIN_CYCLES
            })
        ));
    }
}
