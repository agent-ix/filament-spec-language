// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 mutation registrations for R-27 and R-28. These routes carry
//! `ZoneCertificate` values through a typed adapter because the zone wire
//! reader does not read the `state_graph` member.

use filament_checked::model::state_graph::{StateGraphForm, StateGraphFormView};
use filament_exact::ValueType;
use fsl_certificate_mutation::{
    check_typed_with_adapter, AllowedMutation, MutationCheckVerdict, MutationId, MutationKind,
};
use fsl_eval::simulation::model::{TimedSystem, DEFAULT_MAX_CLOCKS};
use fsl_replay::{
    check_zone_certificate, CertificateCheckLimits, CertificateRule, CertifiedItem,
    StateGraphCertificateForm, StateGraphPart, ZoneCertificate, ZoneCertificateRequest,
    ZoneCertificateVerdict,
};
use fsl_route::deadlock::{ItemObligation, ObligationKind};

use fsl_replay::ZoneCertificateWire as _;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const TIMED: &str = "profile tt = \"filament.temporal.timed/v1\";\n";
const CLAIMS: &str = "possible ReplyPossible using v over (c: M::Call) { c.phase = 2 }\n\
    always possible BackToIdle using v over (c: M::Call) { c.phase = 0 }\n\
    unique path OneReply using v over (c: M::Call) from (c.phase = 0) to (c.phase = 2);\n";

struct AdapterCertificate {
    certificate: Option<ZoneCertificate<ItemObligation<()>>>,
    document: Value,
}

fn body(reset: bool) -> String {
    let reset_pre = if reset {
        "not self.inflight and (self.phase = 2 or self.phase = 3)"
    } else {
        "false"
    };
    format!(
        "{}\
         pre SendIdle using v on M::Call::send {{ self.phase = 0 }}\n\
         post Send using v on M::Call::send {{ self.phase = 1 and self.inflight and not self.late and self.x = 0 ms }}\n\
         pre Reply using v on M::Call::reply {{ self.inflight and self.x >= 1 ms }}\n\
         post Replied using v on M::Call::reply {{ not self.inflight and self.late = (pre(self.phase) = 3) and (pre(self.phase) = 1 implies self.phase = 2) and (pre(self.phase) != 1 implies self.phase = pre(self.phase)) }}\n\
         pre Timeout using v on M::Call::timeout {{ self.phase = 1 and self.x >= 4 ms }}\n\
         post TimedOut using v on M::Call::timeout {{ self.phase = 3 }}\n\
         pre Reset using v on M::Call::reset {{ {reset_pre} }}\n\
         post ResetIdle using v on M::Call::reset {{ self.phase = 0 }}\n\
         time invariant ServerDeadline when {{ self.inflight }} {{ self.x <= 3 ms }}\n\
         time invariant ClientDeadline when {{ self.phase = 1 }} {{ self.x <= 4 ms }}\n\
         {CLAIMS}",
        crate::timed_world::DENSE
    )
}

/// Trace: FR-1051-AC-11, FR-1051-AC-13.
#[trace("FR-1051-AC-11", "FR-1051-AC-13")]
#[test]
fn r27_always_possible_zone_certificate_rejects_single_mutations() {
    check_fixture("BackToIdle", "R-27 always possible", Run::Mutations);
}

/// Trace: FR-1051-AC-11, FR-1051-AC-13.
#[trace("FR-1051-AC-11", "FR-1051-AC-13")]
#[test]
fn r28_unique_path_zone_certificate_rejects_single_mutations() {
    check_fixture("OneReply", "R-28 unique path", Run::Mutations);
}

/// A state-graph zone certificate of each form, written and read back without
/// its package so that each edge's operation reads as its node URI's name, is
/// accepted: the checker compares the read transition with its own by wire
/// spelling.
#[trace("TC-471", "FR-120-AC-40")]
#[test]
fn state_graph_zone_certificate_read_back_from_its_wire_is_accepted() {
    for (claim_name, route) in [
        ("ReplyPossible", "possible"),
        ("BackToIdle", "R-27 always possible"),
        ("OneReply", "R-28 unique path"),
    ] {
        check_fixture(claim_name, route, Run::ReadBack);
    }
}

/// A state-graph zone certificate of each form, written with one edge naming
/// another operation of the fixture by its node URI and read back without its
/// package, still decodes, and the checker rejects it because that edge
/// covers no successor: the wire spelling names the operation.
#[trace("TC-471", "FR-120-AC-40")]
#[test]
fn state_graph_zone_certificate_read_back_naming_another_operation_is_rejected() {
    for (claim_name, route) in [
        ("ReplyPossible", "possible"),
        ("BackToIdle", "R-27 always possible"),
        ("OneReply", "R-28 unique path"),
    ] {
        check_fixture(claim_name, route, Run::OtherOperation);
    }
}

/// What [`check_fixture`] runs over the fixture's certificate.
enum Run {
    /// The FR-1051 single-mutation registration.
    Mutations,
    /// The unmutated certificate's wire round trip and check.
    ReadBack,
    /// The wire round trip with one edge's operation replaced by another
    /// operation's node URI, and check.
    OtherOperation,
}

fn check_fixture(claim_name: &str, route: &str, run: Run) {
    let document = crate::timed_world::document(
        &["x"],
        &[
            ("send", &["phase", "inflight", "late", "x"]),
            ("reply", &["phase", "inflight", "late"]),
            ("timeout", &["phase"]),
            ("reset", &["phase"]),
        ],
    );
    let world = crate::timed_world::world(&document, TIMED, &body(claim_name == "BackToIdle"));
    let system = world.system();
    let root = crate::route::TestRoot::new();
    let mut ctx = root.exec();
    let timed = TimedSystem::with_max_clocks(&system, "M", DEFAULT_MAX_CLOCKS, &ctx)
        .expect("the fixture admits the timed model");
    let claim = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == claim_name)
        .expect("the named authored state-graph claim");
    let occurrence = claim
        .occurrence()
        .expect("authored state-graph occurrence")
        .clone();
    let parameter = claim.over().expect("the claim binds its call object");
    let declared = || super::false_claim_tests::fixture_declared_type(parameter.object());
    let instance = system
        .instances(
            &ValueType::Reference(declared()),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the fixture's call instance")
        .into_iter()
        .next()
        .expect("one call instance");
    let over = system
        .written_reference(declared(), &instance, fixture_bounds(), fixture_storage())
        .expect("the call reference fits")
        .expect("the written call reference");
    let graph = fsl_engine_zone::zone_check::explore_timed_state_graph(
        &timed,
        fsl_engine_zone::zone_check::ZoneCheckLimits::default(),
        &mut ctx,
    )
    .expect("the timed state graph is explored");
    let decision = fsl_engine_zone::zone_check::decide_timed_state_graph(
        &timed,
        &graph,
        claim,
        Some(&over),
        fsl_engine_zone::zone_check::ZoneCheckLimits::default(),
        &mut ctx,
    )
    .expect("the timed state graph claim is decided");
    let fsl_engine_zone::zone_check::TimedStateGraphDecision::Holds { ef_nodes, .. } = decision
    else {
        panic!("fixture claim {claim_name} must hold");
    };
    let form = match claim.form().view() {
        StateGraphFormView::AlwaysPossible { .. } => StateGraphCertificateForm::AlwaysPossible,
        StateGraphFormView::UniquePath { .. } => StateGraphCertificateForm::UniquePath,
        StateGraphFormView::Possible { .. } => StateGraphCertificateForm::Possible,
    };
    let obligation = ItemObligation {
        subject: (),
        kind: ObligationKind::StateGraphAuthored(occurrence.clone()),
        reductions: Default::default(),
    };
    let certificate = fsl_engine_zone::zone_check::state_graph_certificate(
        &timed,
        &graph,
        obligation.clone(),
        form,
        &ef_nodes,
        &ctx,
    )
    .expect("the typed zone certificate is built");
    let mut certificate =
        fsl_replay::read_stored_certificate(&certificate, &ctx).expect("a matrix");
    let identity = fsl_replay::certificate_identity_wire(&occurrence, "M")
        .expect("the certificate identity is encoded");
    let mut allowed = certificate
        .edges
        .iter()
        .enumerate()
        .map(|(index, _)| AllowedMutation {
            id: MutationId {
                member: format!("$/edges/{index}"),
                kind: MutationKind::RowDuplicated,
            },
            reason: "The repeated edge has the same transition identity and endpoints, so it adds no distinct graph transition; reachability and the unique transition-word count are unchanged.".into(),
        })
        .collect::<Vec<_>>();
    allowed.push(AllowedMutation {
        id: MutationId {
            member: "$/nodes/2".into(),
            kind: MutationKind::RowDuplicated,
        },
        reason: "This fixture duplicates its last reachable node row at the same index; existing numeric edges still point to an identical node, and the shifted extra copy is unreferenced, so reachability and unique transition-word counts are unchanged.".into(),
    });

    let state_graph = certificate.state_graph.take();
    let mut document = certificate
        .to_wire_with_source(identity.clone(), &timed, &ctx)
        .expect("the zone certificate fields write");
    if let Some(part) = state_graph.as_ref() {
        document.as_object_mut().expect("an object").insert(
            "state_graph".into(),
            json!({"form": part.form.as_str(), "ef_nodes": part.ef_nodes}),
        );
    }
    certificate.state_graph = state_graph;
    let fixture = AdapterCertificate {
        certificate: Some(certificate),
        document,
    };
    let to_document = |adapter: &AdapterCertificate| Some(adapter.document.clone());
    let from_document = |document: &Value| {
        let decoded = (|| {
            let mut base = document.clone();
            let state_graph = match base.as_object_mut()?.remove("state_graph") {
                Some(value) => Some(read_state_graph(value)?),
                None => None,
            };
            let (mut certificate, found_identity) = match ZoneCertificate::from_wire_with_source(
                &base,
                obligation.clone(),
                &timed,
                &crate::route::TestRoot::new().exec(),
            ) {
                Ok(read) => read,
                Err(error) if zone_certificate_wire_has_no_verdict(&error) => {
                    panic!("zone certificate read had no verdict during mutation: {error:?}")
                }
                Err(_) => return None,
            };
            if found_identity != identity {
                return None;
            }
            certificate.state_graph = state_graph;
            Some(certificate)
        })();
        Some(AdapterCertificate {
            certificate: decoded,
            document: document.clone(),
        })
    };
    let verdict_of_with_provision = |certificate: &ZoneCertificate<ItemObligation<()>>,
                                     package_provision: Result<
        Option<fsl_package_base::PackageProvision>,
        fsl_package::ImportViewRefusal,
    >| {
        check_zone_certificate(
            ZoneCertificateRequest {
                identity: world.system().identity_limits(),
                subject: fsl_replay::checked_subject(&(world.request()), Vec::new())
                    .expect("the zone subject names its package"),
                package_provision: package_provision.as_ref().map(Option::as_ref),
                model: "M",
                max_clocks: DEFAULT_MAX_CLOCKS,
                item: CertifiedItem::StateGraph {
                    claim,
                    over: Some(&over),
                },
            },
            &obligation,
            certificate,
            CertificateCheckLimits::default(),
            &mut crate::route::TestRoot::new().exec(),
        )
    };
    let verdict_of = |certificate: &ZoneCertificate<ItemObligation<()>>| {
        verdict_of_with_provision(
            certificate,
            Ok(Some(crate::timed_world::package_provision(
                &world.package,
                world.request().limits.emit,
            ))),
        )
    };
    let check = |mutated: &AdapterCertificate| {
        let Some(certificate) = &mutated.certificate else {
            return MutationCheckVerdict::Rejected;
        };
        match verdict_of(certificate) {
            Ok(ZoneCertificateVerdict::Accepted) => MutationCheckVerdict::Accepted,
            Ok(ZoneCertificateVerdict::Rejected(_)) => MutationCheckVerdict::Rejected,
            Ok(ZoneCertificateVerdict::Stopped(cause)) => {
                panic!("mutation checker stopped without a verdict: {cause:?}")
            }
            Err(error) => panic!("mutation checker refused without a verdict: {error:?}"),
        }
    };

    if let Run::OtherOperation = run {
        let mut document = to_document(&fixture).expect("the certificate is written");
        let edges = document["edges"].as_array_mut().expect("edge rows");
        let operation = |edge: &Value| edge["transition"]["operation"].as_str().map(str::to_owned);
        let (index, own) = edges
            .iter()
            .enumerate()
            .find_map(|(index, edge)| Some((index, operation(edge)?)))
            .expect("an edge takes an operation");
        let other = edges
            .iter()
            .filter_map(operation)
            .find(|other| *other != own)
            .expect("another edge takes another operation");
        assert!(
            other.starts_with("ix://"),
            "{claim_name}: an operation is written as its node URI, not {other}"
        );
        edges[index]["transition"]["operation"] = Value::String(other);
        let read = from_document(&document).expect("the adapter reads");
        assert!(
            read.certificate.is_some(),
            "{claim_name}: the edge naming another operation still decodes"
        );
        let verdict = verdict_of(
            read.certificate
                .as_ref()
                .expect("the decodable certificate"),
        );
        assert!(
            matches!(
                &verdict,
                Ok(ZoneCertificateVerdict::Rejected(rejection))
                    if rejection.rule == CertificateRule::SuccessorMissing
            ),
            "{claim_name}: edge {index} naming another operation covers no successor: {verdict:?}"
        );
        return;
    }
    if let Run::ReadBack = run {
        let read = to_document(&fixture)
            .and_then(|document| from_document(&document))
            .expect("the certificate is written and read back");
        assert!(
            read.certificate.is_some(),
            "{claim_name}: the written certificate reads back"
        );
        assert_eq!(
            check(&read),
            MutationCheckVerdict::Accepted,
            "{claim_name}: the certificate read back from its wire, its operations read as names, is accepted"
        );
        let broken_provision = verdict_of_with_provision(
            read.certificate.as_ref().expect("the written certificate"),
            Err(fsl_package::ImportViewRefusal::UnheldDependency {
                identity: fsl_semantics::library::LibraryName::new("Missing")
                    .expect("valid library name"),
            }),
        );
        assert!(
            matches!(broken_provision, Ok(ZoneCertificateVerdict::Accepted)),
            "{claim_name}: a state-graph check that does not read the provision preserves its result: {broken_provision:?}"
        );
        return;
    }
    let mutations = check_typed_with_adapter(
        route,
        claim_name,
        &fixture,
        allowed,
        to_document,
        from_document,
        check,
    )
    .expect("all unlisted typed mutations reject through check_zone_certificate");
    assert!(
        mutations > 0,
        "the zone certificate has generated mutations"
    );
}

fn zone_certificate_wire_has_no_verdict(error: &fsl_replay::ZoneCertificateWireError) -> bool {
    matches!(
        error,
        fsl_replay::ZoneCertificateWireError::ClockLayout { source, .. }
            if matches!(
                source.as_ref(),
                fsl_eval::simulation::model::ModelRestoreError::Key(
                    fsl_eval::simulation::model::ModelKeyError::Stopped(_)
                        | fsl_eval::simulation::model::ModelKeyError::Encoding(
                            fsl_foundation::diagnostic::EncodingRefusal::Limit(_)
                                | fsl_foundation::diagnostic::EncodingRefusal::Allocation { .. }
                        )
                        | fsl_eval::simulation::model::ModelKeyError::Origins(
                            fsl_semantics::model::object_environment::ReferenceOriginProjectionError::Stopped(_)
                                | fsl_semantics::model::object_environment::ReferenceOriginProjectionError::Allocation { .. }
                                | fsl_semantics::model::object_environment::ReferenceOriginProjectionError::SizeOverflow
                        )
                        | fsl_eval::simulation::model::ModelKeyError::SizeOverflow
                )
            )
    )
}

fn read_state_graph(value: Value) -> Option<StateGraphPart> {
    let object = value.as_object()?;
    let form = match object.get("form")?.as_str()? {
        "possible" => StateGraphCertificateForm::Possible,
        "always-possible" => StateGraphCertificateForm::AlwaysPossible,
        "unique-path" => StateGraphCertificateForm::UniquePath,
        _ => return None,
    };
    let ef_nodes = object
        .get("ef_nodes")?
        .as_array()?
        .iter()
        .map(|node| usize::try_from(node.as_u64()?).ok())
        .collect::<Option<Vec<_>>>()?;
    Some(StateGraphPart { form, ef_nodes })
}
