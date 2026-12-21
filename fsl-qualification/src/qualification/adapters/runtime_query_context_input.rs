// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1063 primitive constructor recipe, never a serialized trusted context.

use filament_observation::authority::{self, AuthoritySelection, SubjectSelection};
use filament_observation::{
    AdmissionRequest, AdmittedRecord, Anchor, ClockRange, Digest, Identity, Member,
    ObservationBinding, PackageSelection, QualifiedSubject, ReferenceRefusal, Relationship,
    RelationshipExtent, RelationshipExtentState, RelationshipIdentity, ResourceLimits, ScopeKind,
    ScopeSelection, StaticProducerBundle, SubjectIdentity, SubjectKind, ValueState, Visibility,
};
use ix_trace_rs::implements;
use serde::Deserialize;
use serde_json::Value;

use super::Failure;

type ContextRecordInput = (
    Vec<u8>,
    Vec<u8>,
    String,
    String,
    String,
    Option<String>,
    u64,
);

/// Only primitive input coordinates are retained; real native owner types are
/// constructed after the listed producer bytes have been admitted.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ContextInput {
    pub producer: String,
    pub package: (String, String, String, [u8; 32]),
    pub binding: (
        String,
        String,
        String,
        String,
        String,
        String,
        Vec<u8>,
        bool,
    ),
    pub root: (Vec<u8>, Vec<u8>),
    pub effect_kind: Vec<u8>,
    pub relationship_declaration: String,
    pub value_type: String,
    pub record_profile: String,
    pub assignment: String,
    pub records: Vec<ContextRecordInput>,
    pub relationship_extents: Vec<(String, String)>,
    pub required_relationships: Vec<()>,
    pub scope: (String, String, String, String),
    pub members: Vec<(String, usize, String)>,
    pub observation_sources: Vec<String>,
    pub completeness_dependencies: Vec<String>,
    pub progress_dependencies: Vec<String>,
    pub clock: (String, String),
    pub membership_complete: bool,
    pub closure: (Option<String>, Option<[u8; 32]>),
    pub resource_limits: [usize; 4],
    pub authority: (String, String, [u8; 32]),
    pub subject_selection: (String, String),
    pub revision: u64,
    pub predecessor: Value,
}

/// Original native construction refusals, separate from constructor ingress.
#[derive(Debug)]
pub(super) enum NativeRefusal {
    Producer(filament_observation::Refusal),
    Reference(ReferenceRefusal),
    Authority(authority::Error),
}

#[implements("FR-1063-AC-1")]
fn timestamp(text: &str) -> Result<i128, Failure> {
    timestamp_at(text, "/fixture/context")
}

/// Shared scalar ingress preserves the native signed domain and exact spelling.
#[implements("FR-1063-AC-1")]
pub(super) fn timestamp_at(text: &str, pointer: &str) -> Result<i128, Failure> {
    let value: i128 = text
        .parse()
        .map_err(|_| Failure::decode(pointer, "timestamp exceeds the native signed domain"))?;
    if value.to_string() != text {
        return Err(Failure::decode(
            pointer,
            "timestamp is not canonical signed decimal",
        ));
    }
    Ok(value)
}

impl ContextInput {
    #[implements("FR-1063-AC-1")]
    pub(super) fn read(bytes: &[u8]) -> Result<Self, Failure> {
        let _ = fsl_foundation::unique_json::read(bytes)
            .map_err(|message| Failure::decode("/fixture/context", message))?;
        let mut decoder = serde_json::Deserializer::from_slice(bytes);
        let recipe: Self = fsl_foundation::serde_object::from_object(&mut decoder)
            .map_err(|error| Failure::decode("/fixture/context", error.to_string()))?;
        if recipe.record_profile != "timestamped-external-present"
            || recipe.assignment != "owner-record-and-membership"
            || !recipe.predecessor.is_null()
            || !recipe.required_relationships.is_empty()
        {
            return Err(Failure::decode(
                "/fixture/context",
                "unsupported context recipe mode",
            ));
        }
        Ok(recipe)
    }

    /// Independently supplied selections, never reflected from the admitted view.
    #[implements("FR-1063-AC-1", "FR-1063-AC-2")]
    pub(super) fn selections(&self) -> (AuthoritySelection, SubjectSelection, u64) {
        (
            AuthoritySelection {
                definition_identity: Identity::new(&self.authority.0),
                definition_revision: Identity::new(&self.authority.1),
                definition_digest: Digest::new(self.authority.2),
            },
            SubjectSelection {
                scope_identity: Identity::new(&self.subject_selection.0),
                population_identity: Identity::new(&self.subject_selection.1),
            },
            self.revision,
        )
    }

    /// Preserve the actual observation owner's outcome; no unavailable result
    /// provides a context or counts as an executed query.
    #[implements("FR-1063-AC-1")]
    pub(super) fn admit(
        &self,
        producer_bytes: &[u8],
        limits: authority::Limits,
    ) -> Result<Result<filament_observation::AdmissionOutcome, NativeRefusal>, Failure> {
        Ok(match self.request(producer_bytes, limits)? {
            Ok(request) => Ok(filament_observation::admit(request)),
            Err(error) => Err(error),
        })
    }

    /// Construct the actual native AdmissionRequest under the admitted producer.
    /// The caller then retains the original native AdmissionOutcome from admit.
    #[implements("FR-1063-AC-1")]
    pub(super) fn request(
        &self,
        producer_bytes: &[u8],
        limits: authority::Limits,
    ) -> Result<Result<AdmissionRequest, NativeRefusal>, Failure> {
        let producer = match StaticProducerBundle::admit_json(producer_bytes) {
            Ok(producer) => producer,
            Err(error) => return Ok(Err(NativeRefusal::Producer(error))),
        };
        let qualified =
            |kind: &[u8], identity: &[u8]| -> Result<QualifiedSubject, ReferenceRefusal> {
                Ok(QualifiedSubject::new(
                    &producer,
                    SubjectKind::new(kind.to_vec())?,
                    SubjectIdentity::new(identity.to_vec())?,
                ))
            };
        let root = match qualified(&self.root.0, &self.root.1) {
            Ok(root) => root,
            Err(error) => return Ok(Err(NativeRefusal::Reference(error))),
        };
        let mut records = Vec::new();
        let mut relationships = Vec::new();
        for (
            relationship_identity,
            effect_identity,
            value,
            anchor,
            event,
            ingestion,
            uncertainty,
        ) in &self.records
        {
            let relationship_identity =
                match RelationshipIdentity::new(relationship_identity.clone()) {
                    Ok(identity) => identity,
                    Err(error) => return Ok(Err(NativeRefusal::Reference(error))),
                };
            let effect = match qualified(&self.effect_kind, effect_identity) {
                Ok(effect) => effect,
                Err(error) => return Ok(Err(NativeRefusal::Reference(error))),
            };
            let relationship = match Relationship::new(
                &producer,
                &self.relationship_declaration,
                relationship_identity.clone(),
                root.clone(),
                effect,
            ) {
                Ok(relationship) => relationship,
                Err(error) => return Ok(Err(NativeRefusal::Reference(error))),
            };
            relationships.push(relationship);
            let mut record = AdmittedRecord {
                identity: Identity::new("unassigned"),
                binding_identity: Identity::new(&self.binding.0),
                source_identity: Identity::new(&self.binding.1),
                schema_identity: Identity::new(&self.binding.2),
                subject: root.clone(),
                signal_identity: Identity::new(&self.binding.3),
                trigger_identity: Identity::new(&self.binding.4),
                unit: Identity::new(&self.binding.5),
                value: ValueState::Present {
                    value_type: Identity::new(&self.value_type),
                    canonical_value: value.clone(),
                },
                visibility: Visibility::External,
                anchor: Anchor::TimestampNanos(timestamp(anchor)?),
                event_time_nanos: timestamp(event)?,
                ingestion_time_nanos: ingestion.as_deref().map(timestamp).transpose()?,
                causal_relationship_identity: Some(relationship_identity),
                clock_identity: Identity::new(&self.clock.0),
                clock_revision: Identity::new(&self.clock.1),
                clock_uncertainty_nanos: *uncertainty,
            };
            record.identity = match authority::observation::record_identity(&record, limits) {
                Ok(identity) => identity,
                Err(error) => return Ok(Err(NativeRefusal::Authority(error))),
            };
            records.push(record);
        }
        let mut extents = Vec::new();
        for (declaration, state) in &self.relationship_extents {
            let state = match state.as_str() {
                "complete" => RelationshipExtentState::Complete,
                "incomplete" => RelationshipExtentState::Incomplete,
                _ => {
                    return Err(Failure::decode(
                        "/fixture/context/relationship_extents",
                        "unsupported native relationship extent state",
                    ))
                }
            };
            match RelationshipExtent::new(&producer, declaration, state) {
                Ok(extent) => extents.push(extent),
                Err(error) => return Ok(Err(NativeRefusal::Reference(error))),
            }
        }
        let mut members = Vec::new();
        for (identity, index, anchor) in &self.members {
            let record = records.get(*index).ok_or_else(|| {
                Failure::decode(
                    "/fixture/context/members",
                    "record index is outside the original facts",
                )
            })?;
            members.push(Member {
                object_identity: Identity::new(identity),
                record_identity: record.identity.clone(),
                anchor: Anchor::TimestampNanos(timestamp(anchor)?),
            });
        }
        let scope = match self.scope.0.as_str() {
            "window" => ScopeKind::Window {
                window_identity: Identity::new(&self.scope.1),
            },
            "snapshot" => ScopeKind::Snapshot {
                snapshot_identity: Identity::new(&self.scope.1),
            },
            _ => {
                return Err(Failure::decode(
                    "/fixture/context/scope",
                    "unsupported native scope kind",
                ))
            }
        };
        let binding_kind = match SubjectKind::new(self.binding.6.clone()) {
            Ok(kind) => kind,
            Err(error) => return Ok(Err(NativeRefusal::Reference(error))),
        };
        let [max_records, max_members, max_relationships, max_required_relationships] =
            self.resource_limits;
        let mut request = AdmissionRequest {
            package: PackageSelection {
                format: self.package.0.clone(),
                identity: Identity::new(&self.package.1),
                revision: Identity::new(&self.package.2),
                digest: Digest::new(self.package.3),
            },
            producer,
            binding: ObservationBinding {
                identity: Identity::new(&self.binding.0),
                source_identity: Identity::new(&self.binding.1),
                schema_identity: Identity::new(&self.binding.2),
                signal_identity: Identity::new(&self.binding.3),
                trigger_identity: Identity::new(&self.binding.4),
                unit: Identity::new(&self.binding.5),
                subject_kind: binding_kind,
                required: self.binding.7,
            },
            expected_subject: root,
            relationships,
            relationship_extents: extents,
            required_relationships: vec![],
            scope: ScopeSelection {
                population_identity: Identity::new("unassigned"),
                membership_rule_identity: Identity::new("unassigned"),
                membership_digest: Digest::new([0; 32]),
                membership_document: vec![],
                required_member_identities: members
                    .iter()
                    .map(|member| member.object_identity.clone())
                    .collect(),
                observation_sources: self.observation_sources.iter().map(Identity::new).collect(),
                completeness_dependencies: self
                    .completeness_dependencies
                    .iter()
                    .map(Identity::new)
                    .collect(),
                progress_dependencies: self
                    .progress_dependencies
                    .iter()
                    .map(Identity::new)
                    .collect(),
                clock_identity: Identity::new(&self.clock.0),
                clock_revision: Identity::new(&self.clock.1),
                membership_complete: self.membership_complete,
                closure_identity: self.closure.0.as_ref().map(Identity::new),
                closure_digest: self.closure.1.map(Digest::new),
                kind: scope,
                range: ClockRange::Timestamp {
                    start_nanos: timestamp(&self.scope.2)?,
                    end_nanos: timestamp(&self.scope.3)?,
                },
                members,
            },
            records,
            limits: ResourceLimits {
                max_records,
                max_members,
                max_relationships,
                max_required_relationships,
            },
        };
        if let Err(error) = authority::population::assign_request_identities(&mut request, limits) {
            return Ok(Err(NativeRefusal::Authority(error)));
        }
        Ok(Ok(request))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_observation::{admit, AdmissionOutcome, NATIVE_LINKED_PACKAGE_FORMAT};
    use ix_trace_rs::trace;
    use serde_json::json;

    fn recipe() -> Value {
        let order = b"ix://agent-ix/commerce/type/Order";
        let package_digest = [1u8; 32];
        let closure_digest = [4u8; 32];
        let authority_digest = [9u8; 32];
        json!({
            "producer":"producer.json","package":[NATIVE_LINKED_PACKAGE_FORMAT,"package:refund","1",package_digest],
            "binding":["binding:refund","source:payments","schema:refund/v1","signal:refund","trigger:refund-request","USD",order.as_slice(),true],
            "root":[order.as_slice(),b"order:O1".as_slice()],"effect_kind":b"ix://agent-ix/commerce/type/Shipment".as_slice(),
            "relationship_declaration":"ix://agent-ix/commerce/relationship/Order-shipment","value_type":"signed-integer",
            "record_profile":"timestamped-external-present","assignment":"owner-record-and-membership",
            "records":[[b"relationship:refund:0".as_slice(),b"shipment:S1".as_slice(),"1","10","0","1",0],[b"relationship:refund:1".as_slice(),b"shipment:S2".as_slice(),"1","10","29","30",0]],
            "relationship_extents":[["ix://agent-ix/commerce/relationship/Order-shipment","complete"]],"required_relationships":[],
            "scope":["window","window:O1","0","30"],"members":[["member:refund:0",0,"10"],["member:refund:1",1,"10"]],
            "observation_sources":["source:payments"],"completeness_dependencies":["completeness:refunds"],"progress_dependencies":["progress:refunds"],"clock":["clock:event-time","1"],"membership_complete":true,
            "closure":["closure-definition:windows",closure_digest],"resource_limits":[2,2,2,0],
            "authority":["definition:qobs-owner","1",authority_digest],"subject_selection":["window:O1","supplied-independent-population"],"revision":1,"predecessor":null
        })
    }

    #[test]
    #[trace("FR-1063-AC-1", "FR-1063-AC-2")]
    fn raw_original_facts_reach_real_producer_reference_membership_and_observation_admission() {
        let recipe =
            ContextInput::read(&serde_json::to_vec(&recipe()).unwrap()).unwrap_or_else(|failure| {
                panic!(
                    "fixture ingress: {}",
                    serde_json::to_string(&failure).expect("serialize fixture ingress diagnostic")
                )
            });
        let producer = include_bytes!(
            "../../../../fsl-conformance/tests/fixtures/runtime_query/producer.json"
        );
        let request = recipe
            .request(producer, authority::Limits::owner_max())
            .unwrap_or_else(|failure| {
                panic!(
                    "fixture ingress: {}",
                    serde_json::to_string(&failure).expect("serialize fixture ingress diagnostic")
                )
            })
            .unwrap();
        assert_eq!(request.records.len(), 2);
        assert_eq!(request.records[0].event_time_nanos, 0);
        assert_eq!(request.records[1].event_time_nanos, 29);
        assert_eq!(
            request.scope.members[1].record_identity,
            request.records[1].identity
        );
        assert_eq!(
            request.relationship_extents[0].state(),
            RelationshipExtentState::Complete
        );
        let (_, selection, revision) = recipe.selections();
        assert_eq!(
            selection.population_identity.as_str(),
            "supplied-independent-population"
        );
        assert_ne!(
            selection.population_identity,
            request.scope.population_identity
        );
        assert_eq!(revision, 1);
        match admit(request) {
            AdmissionOutcome::Available { observation } => {
                assert_eq!(observation.records().len(), 2)
            }
            other => panic!("real owner admission refused authored facts: {other:?}"),
        }
    }

    #[test]
    #[trace("FR-1063-AC-1", "FR-1063-AC-3")]
    fn unknown_relationship_retains_the_original_reference_owner_refusal() {
        let mut raw = recipe();
        raw["relationship_declaration"] = json!("foreign-declaration");
        let recipe =
            ContextInput::read(&serde_json::to_vec(&raw).unwrap()).unwrap_or_else(|failure| {
                panic!(
                    "fixture ingress: {}",
                    serde_json::to_string(&failure).expect("serialize fixture ingress diagnostic")
                )
            });
        let result = recipe
            .admit(
                include_bytes!(
                    "../../../../fsl-conformance/tests/fixtures/runtime_query/producer.json"
                ),
                authority::Limits::owner_max(),
            )
            .unwrap_or_else(|failure| {
                panic!(
                    "fixture ingress: {}",
                    serde_json::to_string(&failure).expect("serialize fixture ingress diagnostic")
                )
            });
        assert!(
            matches!(result, Err(NativeRefusal::Reference(ReferenceRefusal::UnknownRelationshipDeclaration { identity })) if identity == "foreign-declaration")
        );
    }

    #[test]
    #[trace("FR-1063-AC-1")]
    fn malformed_constructor_facts_do_not_acquire_a_context() {
        for value in [
            "+1",
            "01",
            "-0",
            "1.0",
            "170141183460469231731687303715884105728",
        ] {
            assert!(timestamp(value).is_err());
        }
        assert_eq!(
            timestamp("170141183460469231731687303715884105727").unwrap_or_else(|failure| panic!(
                "fixture ingress: {}",
                serde_json::to_string(&failure).expect("serialize fixture ingress diagnostic")
            )),
            i128::MAX
        );
        let mut raw = recipe();
        raw["members"][0][1] = json!(99);
        let recipe =
            ContextInput::read(&serde_json::to_vec(&raw).unwrap()).unwrap_or_else(|failure| {
                panic!(
                    "fixture ingress: {}",
                    serde_json::to_string(&failure).expect("serialize fixture ingress diagnostic")
                )
            });
        assert!(recipe
            .request(
                include_bytes!(
                    "../../../../fsl-conformance/tests/fixtures/runtime_query/producer.json"
                ),
                authority::Limits::owner_max()
            )
            .is_err());
        raw["trusted_context"] = json!({});
        assert!(ContextInput::read(&serde_json::to_vec(&raw).unwrap()).is_err());
    }
}
