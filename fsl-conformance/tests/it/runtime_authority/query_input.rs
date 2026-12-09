// SPDX-License-Identifier: AGPL-3.0-or-later
//! Closed owner artifacts for the guide's adjacent-window and snapshot queries.

use fsl_qualification::conformance_support::filament_observation::authority::{
    self, bundle, query, AuthoritySelection, Context, History, Limits, OpenClosed,
    SubjectSelection, TemporalBoundary,
};
use fsl_qualification::conformance_support::filament_observation::{
    admit, AdmissionOutcome, AdmissionRequest, AdmittedRecord, AdmittedStaticBundle, Anchor,
    ClockRange, Digest, Identity, Member, ObservationBinding, PackageSelection,
    QualifiedObservation, QualifiedSubject, Relationship, RelationshipExtent,
    RelationshipExtentState, RelationshipIdentity, ResourceLimits, ScopeKind, ScopeSelection,
    StaticProducerBundle, SubjectIdentity, SubjectKind, ValueState, Visibility,
    NATIVE_LINKED_PACKAGE_FORMAT,
};

const ORDER: &str = "ix://agent-ix/commerce/type/Order";
const SHIPMENT: &str = "ix://agent-ix/commerce/type/Shipment";
const RELATIONSHIP: &str = "ix://agent-ix/commerce/relationship/Order-shipment";

fn id(text: &str) -> Identity {
    Identity::new(text)
}
fn subject(producer: &AdmittedStaticBundle, kind: &str, identity: &str) -> QualifiedSubject {
    QualifiedSubject::new(
        producer,
        SubjectKind::new(kind.as_bytes().to_vec()).unwrap(),
        SubjectIdentity::new(identity.as_bytes().to_vec()).unwrap(),
    )
}
fn cutoff(instant: i128) -> authority::observation::CutoffSelection {
    authority::observation::CutoffSelection::new(
        id("clock:event-time"),
        id("1"),
        instant,
        authority::observation::CutoffRule::IngestionTimeAtOrBefore,
        id("1"),
    )
}
fn interval(start: i128, end: i128) -> authority::partial::EventTimeInterval {
    authority::partial::EventTimeInterval::new(
        id("clock:event-time"),
        id("1"),
        id("USD"),
        start,
        end,
        Limits::owner_max(),
    )
    .unwrap()
}

pub(super) fn admit_records(
    effects: &[(&str, &str, i128)],
    required: &[usize],
    snapshot: bool,
    start: i128,
) -> AdmissionOutcome {
    // This public owner fixture is the CURRENT selected producer. Its expanded
    // inventory is retained; it is not renamed to the older guide's bundle.
    let producer =
        StaticProducerBundle::admit_json(fsl_qualification::conformance_support::filament_observation::test_support::FCD_STATIC_BUNDLE_1_2)
            .unwrap();
    let root = subject(&producer, ORDER, "order:O1");
    let end = start + 30;
    let mut relationships = Vec::new();
    let mut records = Vec::new();
    for (index, (effect, value, time)) in effects.iter().enumerate() {
        let relationship =
            RelationshipIdentity::new(format!("relationship:refund:{index}")).unwrap();
        relationships.push(
            Relationship::new(
                &producer,
                RELATIONSHIP,
                relationship.clone(),
                root.clone(),
                subject(&producer, SHIPMENT, effect),
            )
            .unwrap(),
        );
        records.push(AdmittedRecord {
            identity: id("unassigned"),
            binding_identity: id("binding:refund"),
            source_identity: id("source:payments"),
            schema_identity: id("schema:refund/v1"),
            subject: root.clone(),
            signal_identity: id("signal:refund"),
            trigger_identity: id("trigger:refund-request"),
            unit: id("USD"),
            value: ValueState::Present {
                value_type: id("signed-integer"),
                canonical_value: (*value).to_owned(),
            },
            visibility: Visibility::External,
            anchor: Anchor::TimestampNanos(if start == 30 { *time } else { 10 }),
            event_time_nanos: *time,
            ingestion_time_nanos: Some(time + 1),
            causal_relationship_identity: Some(relationship),
            clock_identity: id("clock:event-time"),
            clock_revision: id("1"),
            clock_uncertainty_nanos: 0,
        });
    }
    let extents = if relationships.is_empty() {
        vec![]
    } else {
        vec![
            RelationshipExtent::new(&producer, RELATIONSHIP, RelationshipExtentState::Complete)
                .unwrap(),
        ]
    };
    let mut request = AdmissionRequest {
        package: PackageSelection {
            format: NATIVE_LINKED_PACKAGE_FORMAT.to_owned(),
            identity: id("package:refund"),
            revision: id("1"),
            digest: Digest::new([1; 32]),
        },
        producer,
        binding: ObservationBinding {
            identity: id("binding:refund"),
            source_identity: id("source:payments"),
            schema_identity: id("schema:refund/v1"),
            signal_identity: id("signal:refund"),
            trigger_identity: id("trigger:refund-request"),
            unit: id("USD"),
            subject_kind: root.kind().clone(),
            required: true,
        },
        expected_subject: root,
        relationships,
        relationship_extents: extents,
        required_relationships: vec![],
        scope: ScopeSelection {
            population_identity: id("unassigned"),
            membership_rule_identity: id("unassigned"),
            membership_digest: Digest::new([0; 32]),
            membership_document: vec![],
            required_member_identities: required
                .iter()
                .map(|index| id(&format!("member:refund:{index}")))
                .collect(),
            observation_sources: vec![id("source:payments")],
            completeness_dependencies: vec![id("completeness:refunds")],
            progress_dependencies: vec![id("progress:refunds")],
            clock_identity: id("clock:event-time"),
            clock_revision: id("1"),
            membership_complete: true,
            closure_identity: Some(id("closure-definition:windows")),
            closure_digest: Some(Digest::new([4; 32])),
            kind: if snapshot {
                ScopeKind::Snapshot {
                    snapshot_identity: id("snapshot:O1"),
                }
            } else {
                ScopeKind::Window {
                    window_identity: id(if start == 30 {
                        "window:O1-next"
                    } else {
                        "window:O1"
                    }),
                }
            },
            range: ClockRange::Timestamp {
                start_nanos: start,
                end_nanos: end,
            },
            members: required
                .iter()
                .map(|index| Member {
                    object_identity: id(&format!("member:refund:{index}")),
                    record_identity: id("unassigned"),
                    anchor: Anchor::TimestampNanos(if start == 30 {
                        effects[*index].2
                    } else {
                        10
                    }),
                })
                .collect(),
        },
        records,
        limits: ResourceLimits {
            max_records: effects.len(),
            max_members: required.len(),
            max_relationships: effects.len(),
            max_required_relationships: 0,
        },
    };
    for record in &mut request.records {
        record.identity =
            authority::observation::record_identity(record, Limits::owner_max()).unwrap();
    }
    for (member, index) in request.scope.members.iter_mut().zip(required) {
        member.record_identity = request.records[*index].identity.clone();
    }
    authority::population::assign_request_identities(&mut request, Limits::owner_max()).unwrap();
    admit(request)
}

pub(super) fn lineage(
    effects: &[(&str, &str, i128)],
    snapshot: bool,
    start: i128,
    order: &[usize],
) -> bundle::LineageView {
    let required = (0..effects.len()).collect::<Vec<_>>();
    let qualified: Box<QualifiedObservation> =
        match admit_records(effects, &required, snapshot, start) {
            AdmissionOutcome::Available { observation } => observation,
            other => panic!("real qualified query input: {other:?}"),
        };
    let owner = AuthoritySelection {
        definition_identity: id("definition:qobs-owner"),
        definition_revision: id("1"),
        definition_digest: Digest::new([9; 32]),
    };
    let scope = match &qualified.scope().kind {
        ScopeKind::Snapshot { snapshot_identity } => snapshot_identity,
        ScopeKind::Window { window_identity } => window_identity,
    };
    let selected_subject = SubjectSelection {
        scope_identity: scope.clone(),
        population_identity: qualified.scope().population_identity.clone(),
    };
    let context = Context::new(
        History::batch(&qualified),
        &owner,
        &selected_subject,
        1,
        None,
    );
    let limits = Limits::owner_max();
    let records = qualified.records();
    let end = start + 30;
    let boundary = TemporalBoundary::TimestampedEvent {
        lower_nanos: start,
        upper_inclusive_nanos: end - 1,
        carrier_end_exclusive_nanos: end,
        watermark_nanos: end,
    };
    let capture_selection = authority::capture::Selection::new(
        id("trigger:refund-request"),
        Anchor::TimestampNanos(if start == 30 { effects[0].2 } else { 10 }),
        records
            .iter()
            .enumerate()
            .map(|(index, record)| {
                authority::capture::Binding::new(
                    id(&format!("capture:refund:{index}")),
                    id("binding:refund"),
                    record.identity.clone(),
                )
            })
            .collect(),
    );
    let capture = authority::capture::derive(context, &capture_selection, limits).unwrap();
    let capture_view =
        authority::capture::read(capture.bytes(), context, &capture_selection, limits).unwrap();
    let progress_selection = authority::progress::Selection::new(
        authority::clock::Selection::new(id("clock:event-time"), id("1")),
        vec![id("source:payments")],
        boundary,
        OpenClosed::Closed,
        id("trigger:refund-request"),
        cutoff(end + 10),
        id("restoration:O1"),
    );
    let progress = authority::progress::derive(context, &progress_selection, limits).unwrap();
    let progress_view =
        authority::progress::read(progress.bytes(), context, &progress_selection, limits).unwrap();
    let closure_selection = authority::closure::Selection::new(
        id("clock:event-time"),
        id("1"),
        vec![id("source:payments")],
        boundary,
        OpenClosed::Closed,
    );
    let closure = authority::closure::derive(context, &closure_selection, limits).unwrap();
    let closure_view =
        authority::closure::read(closure.bytes(), context, &closure_selection, limits).unwrap();
    let completeness_selection = authority::completeness::Selection::new(
        id("boundary:O1"),
        boundary,
        records
            .iter()
            .enumerate()
            .map(|(index, record)| {
                authority::completeness::Fact::new(
                    id(&format!("member:refund:{index}")),
                    Some(record.identity.clone()),
                    authority::completeness::FactStatus::Available,
                )
            })
            .collect(),
    );
    let completeness =
        authority::completeness::derive(context, &completeness_selection, limits).unwrap();
    let completeness_view = authority::completeness::read(
        completeness.bytes(),
        context,
        &completeness_selection,
        limits,
    )
    .unwrap();
    let captures = records
        .iter()
        .enumerate()
        .map(|(index, record)| {
            let ValueState::Present {
                value_type,
                canonical_value,
            } = &record.value
            else {
                panic!("authored record is present")
            };
            authority::activation::Capture::new(
                id(&format!("capture:refund:{index}")),
                record.identity.clone(),
                value_type.clone(),
                canonical_value.clone(),
                id("source:payments"),
            )
        })
        .collect();
    let activation_selection = authority::activation::Selection::new(
        authority::activation::ActivationSelection::new(
            id("obligation:refund"),
            id("binding:refund"),
            id("trigger:refund-request"),
            records[0].identity.clone(),
            interval(8, 12),
            captures,
        ),
        authority::activation::ProgressSelection::new(interval(start, end - 1), interval(end, end)),
        interval(8, 12),
        interval(10, 20),
        authority::activation::AuthorityProofs::new(
            &capture_view,
            Some(&progress_view),
            Some(&closure_view),
            Some(&completeness_view),
        )
        .unwrap(),
    );
    let activation = authority::activation::derive(context, &activation_selection, limits).unwrap();
    let position_selection = authority::position::Selection::new(
        id("ledger:query"),
        id("clock:event-time"),
        id("1"),
        order
            .iter()
            .enumerate()
            .map(|(position, index)| {
                authority::position::Position::new(
                    u64::try_from(position).unwrap(),
                    records[*index].identity.clone(),
                )
            })
            .collect(),
    );
    let position = authority::position::derive(context, &position_selection, limits).unwrap();
    let population = authority::population::derive(context, limits).unwrap();
    let clock_selection = authority::clock::Selection::new(id("clock:event-time"), id("1"));
    let clock = authority::clock::derive(context, &clock_selection, limits).unwrap();
    let partial_selection = authority::partial::Selection::new(
        records[0].identity.clone(),
        authority::partial::PossibilitySet::new(
            false,
            true,
            authority::partial::ValueReason::Known,
        )
        .unwrap(),
        interval(8, 12),
        Some(11),
    );
    let partial = authority::partial::derive(context, &partial_selection, limits).unwrap();
    let availability_selection = authority::availability::Selection::new(
        vec![id("result:query")],
        vec![id("result:query")],
        authority::availability::DependencyState::Available,
        authority::availability::DependencyState::Available,
    );
    let availability =
        authority::availability::derive(context, &availability_selection, limits).unwrap();
    let mut components = vec![
        (bundle::ComponentRole::Population, &population),
        (bundle::ComponentRole::Position, &position),
        (bundle::ComponentRole::Clock, &clock),
        (bundle::ComponentRole::Partial, &partial),
        (bundle::ComponentRole::Capture, &capture),
        (bundle::ComponentRole::Progress, &progress),
        (bundle::ComponentRole::Activation, &activation),
        (bundle::ComponentRole::Closure, &closure),
        (bundle::ComponentRole::Completeness, &completeness),
        (bundle::ComponentRole::Availability, &availability),
    ]
    .into_iter()
    .map(|(role, document)| bundle::Component::from_document(role, document).unwrap())
    .collect::<Vec<_>>();
    for record in records {
        let observation = authority::observation::derive(
            context,
            &authority::observation::Selection::new(record.identity.clone(), cutoff(end + 10)),
            limits,
        )
        .unwrap();
        components.push(
            bundle::Component::from_document(bundle::ComponentRole::Observation, &observation)
                .unwrap(),
        );
    }
    let selection = bundle::Selection::new(components, vec![]);
    let publication = bundle::publish(context, &selection, None, limits).unwrap();
    bundle::read(
        publication.document().bytes(),
        context,
        &selection,
        None,
        limits,
    )
    .unwrap();
    bundle::LineageView::from_views(publication.view(), &[], limits).unwrap()
}

pub(super) fn selection(lineage: &bundle::LineageView, foreign_progress: bool) -> query::Selection {
    let head = lineage.head();
    let component = |role| {
        id(head
            .payload()
            .components()
            .find(|component| component.role() == role)
            .unwrap()
            .identity())
    };
    let population = head
        .payload()
        .populations()
        .find_map(|record| match record.payload() {
            bundle::EmbeddedPayloadRef::Population(value) => Some(value),
            _ => None,
        })
        .unwrap();
    query::Selection::new(
        lineage.document().identity().clone(),
        head.identity().clone(),
        head.revision(),
        component(bundle::ComponentRole::Population),
        component(bundle::ComponentRole::Position),
        if foreign_progress {
            id("foreign-progress-component")
        } else {
            component(bundle::ComponentRole::Progress)
        },
        component(bundle::ComponentRole::Closure),
        component(bundle::ComponentRole::Completeness),
        Some(component(bundle::ComponentRole::Capture)),
        Some(component(bundle::ComponentRole::Activation)),
        id(population.population_identity()),
        head.subject().scope_identity.clone(),
        id(population.membership_rule_identity()),
        id(RELATIONSHIP),
        query::RootEndpoint::Source,
        ORDER.as_bytes().to_vec(),
        b"order:O1".to_vec(),
        SHIPMENT.as_bytes().to_vec(),
        id("signal:refund"),
        query::DuplicatePolicy::OccurrencePreserving,
        query::QueryPlan::Count {
            identity: id("query:count-refunds"),
            predicate: query::Predicate::All,
        },
    )
}
