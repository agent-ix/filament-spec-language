// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-740, TC-741, TC-743 and TC-744 (FR-265, FR-266, FR-268, FR-269): the
//! separating witness of a state clause, over a `witness` unit on FR-108's
//! `Config` domain package.
//!
//! FR-265's fixture: a state-clause body cannot name a population
//! (ADR-016 FE-4), so each invariant here ranges over a collection built
//! inside the claim from `self`'s and its parent's members. The member
//! domains are in `witness_member`.

use super::frame::object;
use super::frame_replay::{
    config_version_unit, packet, unit_for, unit_for_with_function_modes, witness_source, Unit,
};
use super::*;
use crate::spine::clause::StateClauseReplayResult;
use crate::witness_fixture::{clause_request, selection, witness_unit_text};
pub(super) use crate::witness_fixture::{decisive_witness_wire, run, Snapshot};
use filament_checked::model::semantic_graph::Operator;
use filament_checked::node::{Connective, ConnectiveOrigin, NodeKind};
use filament_semantic_value::value_path::{
    ObservationIdentity, RuntimeValuePath, ValuePathStep, ValuePathSubject,
};
use filament_semantic_value::{catalog::Category, checking::CheckMode, provenance::OccurrenceKey};
use fsl_eval::value::ClauseEvaluation;
use fsl_foundation::value_wire::ValueWireError;
use fsl_foundation::witness::SeparationStep;
use fsl_replay_base::proof_result::SettlementBasis;
use fsl_replay_base::result::{
    CauseCodecError::ValueWire, DisagreementCause, InputSettlement, ReplayResult,
    ReplayResultVerdict, SeparationReason, WitnessFailure, WitnessSettlement,
};
use fsl_replay_base::result::{DecidingElement, SeparatingWitnessRecord};
use fsl_replay_base::result::{ReplaySource, StateClauseCounterexample};
use fsl_replay_base::test_support::prelude::{FixtureCheckedCopy, FixtureContext};
use fsl_replay_base::witness::WitnessEnvelope;
use fsl_replay_certificate_check::execute::refusal::ReplayRefusal;
use fsl_replay_engine::execute::{separate, settle_separation, stopped_reason, SeparationOutcome};
use fsl_replay_engine::model_check::derivation::derive_separating_witness;
use fsl_semantics::check::{ApplicationTerm, BodyTerm};
use fsl_semantics::model::accounting::ModelNormalizationLimits;

fn admitted_composite(
    key: filament_exact::NodeKey,
    slots: Box<[filament_exact::FieldValue]>,
) -> Value {
    match filament_exact::from_admitted_slots(
        key,
        slots,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    ) {
        Outcome::Completed(value) => value,
        Outcome::Stopped(stop) => panic!("fixture composite admits: {stop:?}"),
    }
}

fn copied_node(node: &filament_exact::NodeKey) -> filament_exact::NodeKey {
    fn copy_view(view: filament_exact::NodeKeyView<'_>) -> filament_exact::NodeKey {
        let bounds = fsl_replay_base::test_support::fixture_bounds();
        let storage = fsl_replay_base::test_support::fixture_storage();
        let path = view
            .path()
            .map(|segment| match segment {
                filament_exact::PathSegmentView::Text(text) => {
                    filament_exact::PathSegment::Text(text.to_owned())
                }
                filament_exact::PathSegmentView::Node(node) => {
                    filament_exact::PathSegment::Node(copy_view(node))
                }
            })
            .collect();
        filament_exact::NodeKey::construct(
            view.package().to_owned(),
            path,
            view.ordinal(),
            bounds,
            storage,
        )
        .expect("fixture node copies within its bounds")
    }
    copy_view(node.view())
}

fn copied_origin(origin: &filament_exact::Origin) -> filament_exact::Origin {
    let bounds = fsl_replay_base::test_support::fixture_bounds();
    let storage = fsl_replay_base::test_support::fixture_storage();
    let role = filament_exact::Role::construct(origin.role().as_str().to_owned(), bounds, storage)
        .expect("fixture occurrence role copies within its bounds");
    filament_exact::Origin::construct(role, origin.ordinal(), bounds, storage)
        .expect("fixture occurrence copies within its bounds")
}

fn fixture_option_type(payload: filament_exact::ValueType) -> filament_exact::ValueType {
    filament_exact::ValueType::option(
        payload,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("fixture option type admits")
}

fn copied_type(value_type: &filament_exact::ValueType) -> filament_exact::ValueType {
    value_type
        .checked_copy(
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("fixture value type copies within its bounds")
}

fn fixture_option(payload_type: filament_exact::ValueType, payload: Option<Value>) -> Value {
    match filament_exact::OptionValue::construct(
        payload_type,
        payload,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    ) {
        Outcome::Completed(value) => value,
        Outcome::Stopped(stop) => panic!("fixture option admits: {stop:?}"),
    }
}

fn encode_cause(cause: &DisagreementCause) -> Result<String, fsl_replay_base::result::CauseCodecError> {
    let fixture = FixtureContext::new();
    cause.to_json(
        None,
        fsl_foundation::identity_text::WireLimits::new(fixture.bounds(), fixture.storage()),
    )
}

fn decode_cause(
    text: &str,
    package: &fsl_package::CheckedPackage,
) -> Result<DisagreementCause, fsl_replay_base::result::CauseCodecError> {
    let fixture = FixtureContext::new();
    DisagreementCause::from_json(
        text,
        package,
        None,
        fsl_foundation::identity_text::WireLimits::new(fixture.bounds(), fixture.storage()),
    )
}
/// A distinct fixture variant of a fixture declaration.
fn variant(seed: u8) -> filament_exact::VariantId {
    use crate::fixture_ids::node;
    use filament_exact::VariantId;

    let fixture = FixtureContext::new();
    VariantId::construct(
        node(0),
        format!("Case{seed}"),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("a fixture case name fits its bounds")
}

pub(super) fn records_equal(
    actual: Option<&SeparatingWitnessRecord>,
    expected: Option<&SeparatingWitnessRecord>,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> bool {
    match (actual, expected) {
        (None, None) => true,
        (Some(actual), Some(expected)) => {
            let fixture = FixtureContext::new();
            let context = fsl_replay_spine::route::route_ctx(fixture.bounds(), Default::default());
            fsl_replay_engine::execute::separating_records_equal_with_funding(
                actual, expected, &context, owner,
            )
            .expect("the fixture comparison stays within its supplied output owner")
        }
        _ => false,
    }
}

pub(super) fn assert_replay_witness_fields(
    actual: &ReplayResult,
    expected: &ReplayResult,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    let (ReplayResult::Witness(actual), ReplayResult::Witness(expected)) = (actual, expected)
    else {
        panic!("both fixture replays use their witness arm");
    };
    assert_eq!(actual.settlement(), expected.settlement());
    assert_eq!(actual.category(), expected.category());
    assert_eq!(actual.value(), expected.value());
    assert_eq!(actual.resolved_regions(), expected.resolved_regions());
    assert_eq!(actual.stop(), expected.stop());
    assert_eq!(actual.pre_call_limit(), expected.pre_call_limit());
    assert_eq!(
        actual.function_parameter_paths().len(),
        expected.function_parameter_paths().len()
    );
    for (actual, expected) in actual
        .function_parameter_paths()
        .iter()
        .zip(expected.function_parameter_paths())
    {
        assert!(fixture_path_equal(actual, expected, owner));
    }
    assert!(records_equal(actual.record(), expected.record(), owner));
    assert!(disagreements_equal(
        actual.disagreement(),
        expected.disagreement(),
        owner
    ));
}

fn assert_derived_fields(
    actual: Option<&(SettlementBasis, Option<SeparatingWitnessRecord>)>,
    expected: Option<&(SettlementBasis, Option<SeparatingWitnessRecord>)>,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    match (actual, expected) {
        (None, None) => {}
        (Some(actual), Some(expected)) => {
            let (actual_basis, actual_record) = actual;
            let (expected_basis, expected_record) = expected;
            assert_eq!(actual_basis, expected_basis);
            assert!(records_equal(
                actual_record.as_ref(),
                expected_record.as_ref(),
                owner
            ));
        }
        (actual, expected) => panic!("derived presence differs: {actual:?}, {expected:?}"),
    }
}

pub(super) fn disagreements_equal(
    actual: Option<&DisagreementCause>,
    expected: Option<&DisagreementCause>,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> bool {
    match (actual, expected) {
        (None, None) => true,
        (
            Some(DisagreementCause::Verdicts {
                proved: ap,
                replayed: ar,
            }),
            Some(DisagreementCause::Verdicts {
                proved: ep,
                replayed: er,
            }),
        )
        | (
            Some(DisagreementCause::NoValue {
                proved: ap,
                replayed: ar,
            }),
            Some(DisagreementCause::NoValue {
                proved: ep,
                replayed: er,
            }),
        ) => (ap, ar) == (ep, er),
        (
            Some(DisagreementCause::Witness {
                proved: ap,
                replayed: ar,
                given: ag,
                derived: ad,
                failure: af,
            }),
            Some(DisagreementCause::Witness {
                proved: ep,
                replayed: er,
                given: eg,
                derived: ed,
                failure: ef,
            }),
        ) => {
            (ap, ar, af) == (ep, er, ef)
                && records_equal(ag.as_deref(), eg.as_deref(), owner)
                && records_equal(ad.as_deref(), ed.as_deref(), owner)
        }
        (
            Some(DisagreementCause::HybridTrace(actual)),
            Some(DisagreementCause::HybridTrace(expected)),
        ) => actual == expected,
        _ => false,
    }
}

fn assert_witness_check(
    actual: Option<&fsl_replay_base::result::WitnessCheck>,
    expected: Option<&fsl_replay_base::result::WitnessCheck>,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    match (actual, expected) {
        (None, None) => {}
        (
            Some(fsl_replay_base::result::WitnessCheck::Agrees(actual)),
            Some(fsl_replay_base::result::WitnessCheck::Agrees(expected)),
        ) => assert!(records_equal(actual.as_deref(), expected.as_deref(), owner)),
        (
            Some(fsl_replay_base::result::WitnessCheck::Disagrees {
                given: ag,
                derived: ad,
                failure: af,
            }),
            Some(fsl_replay_base::result::WitnessCheck::Disagrees {
                given: eg,
                derived: ed,
                failure: ef,
            }),
        ) => {
            assert_eq!(af, ef);
            assert!(records_equal(ag.as_deref(), eg.as_deref(), owner));
            assert!(records_equal(ad.as_deref(), ed.as_deref(), owner));
        }
        (actual, expected) => panic!("witness check variants differ: {actual:?}, {expected:?}"),
    }
}

fn replay_state_clause(
    wire: fsl_replay_certificate_check::request::decoder::ReplayRequestWire,
    envelope: &WitnessEnvelope<StateClauseCounterexample>,
    limits: fsl_replay_base::bounds::ReplayLimits,
) -> Result<StateClauseReplayResult, ReplayRefusal> {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    crate::replay_state_clause(
        wire,
        &packages,
        envelope,
        limits,
        fixture.bounds(),
        fixture.storage(),
        fixture.bounds().cancel(),
    )
}

fn derive_state_clause_witness(
    wire: fsl_replay_certificate_check::request::decoder::ReplayRequestWire,
    envelope: &WitnessEnvelope<StateClauseCounterexample>,
    limits: fsl_replay_base::bounds::ReplayLimits,
) -> Result<Option<SeparatingWitnessRecord>, crate::spine::clause::DerivationRefusal> {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    crate::derive_state_clause_witness(
        &wire,
        &packages,
        envelope,
        limits,
        fixture.bounds(),
        fixture.storage(),
        fixture.bounds().cancel(),
    )
}

fn witness_unit() -> Unit {
    unit_for(witness_unit_text(), config_version_domain_document())
}

/// Keep the witness declarations an oracle reads in the package it replays.
fn witness_replay_unit(clauses: &[&str]) -> Unit {
    let text = witness_unit_text()
        .lines()
        .filter(|line| {
            let mut words = line.split_whitespace();
            words.next() != Some("invariant")
                || words.next().is_some_and(|name| clauses.contains(&name))
        })
        .collect::<Vec<_>>()
        .join("\n");
    unit_for(text, config_version_domain_document())
}

fn tc_3121_unit_text() -> String {
    let mut unit = witness_unit_text()
        .lines()
        .filter(|line| {
            !line.starts_with("invariant ")
                || line.starts_with("invariant AllBelow ")
                || line.starts_with("invariant NotAllBelow ")
                || line.starts_with("invariant MatchesParent ")
                || line.starts_with("invariant AtLeastParent ")
        })
        .collect::<Vec<_>>()
        .join("\n");
    unit.push_str(
        "\nfunction z using v(x: Integer): Int[0, 0] pure { \
         count<Zero>(m in ints(sequence[x]): m > 0) }\n",
    );
    unit.push_str(
        "invariant RefusedDomain using v on Config::ConfigVersion at current { \
         forall(n in ints(sequence[0, z(self.versionNumber)]): n < 500) }\n",
    );
    unit
}

fn tc_3121_undefined_unit() -> Unit {
    let mut unit = tc_3121_unit_text();
    unit.push_str(
        "\nfunction u using v(x: Integer): Int[0, 0] pure { x mod 0 }\n\
         invariant UndefinedDomain using v on Config::ConfigVersion at current { \
         forall(n in ints(sequence[0, u(self.versionNumber)]): n < 500) }\n",
    );
    unit_for_with_function_modes(
        unit,
        config_version_domain_document(),
        &BTreeMap::from([
            ("u".to_owned(), CheckMode::Kernel),
            ("z".to_owned(), CheckMode::Kernel),
        ]),
    )
}

fn tc_3121_unit() -> Unit {
    unit_for_with_function_modes(
        tc_3121_unit_text(),
        config_version_domain_document(),
        &BTreeMap::from([("z".to_owned(), CheckMode::Kernel)]),
    )
}

fn tc_3121_run(
    clause: &str,
    snapshot: Snapshot,
    self_key: &str,
) -> crate::spine::clause::ClauseRunReport {
    let (selection, snapshots) = selection(clause, snapshot, self_key);
    let document = config_version_domain_document();
    let fixture = FixtureContext::new();
    let packages =
        fsl_model_intake::package_input([document.as_slice()], fixture.bounds(), fixture.storage())
            .unwrap();
    let mut request = config_version_request_for(
        tc_3121_unit_text(),
        packages,
        "tc-3121-witness.native",
        ClauseRunSelection::Clause(selection),
    );
    request.snapshots = snapshots;
    request.accounting = scalar_limits();
    let function_modes = BTreeMap::from([("z".to_owned(), CheckMode::Kernel)]);
    super::super::run_clause_with_function_modes(request, &[], &function_modes)
        .expect("a well-formed TC-3121 request always reports")
}

fn tc_3121_version_unit_text() -> String {
    let mut unit = tc_3121_unit_text();
    unit.push_str(
        "\npost VersionAdvances using v on Config::ConfigVersion::attemptUpdate { \
         (result implies convert<Integer>(self.versionNumber) = pre(self.versionNumber) + 1) \
         and (not result implies self.versionNumber = pre(self.versionNumber)) }\n",
    );
    unit
}

fn tc_3121_version_unit() -> Unit {
    unit_for_with_function_modes(
        tc_3121_version_unit_text(),
        config_version_domain_document(),
        &BTreeMap::from([("z".to_owned(), CheckMode::Kernel)]),
    )
}

fn tc_3121_no_parent_unit() -> Unit {
    let mut unit = witness_unit_text()
        .lines()
        .filter(|line| !line.starts_with("invariant "))
        .collect::<Vec<_>>()
        .join("\n");
    unit.push_str(
        "\ninvariant NoParent using v on Config::ConfigVersion at current { \
         not present(self.parent) }\n",
    );
    unit_for(unit, config_version_domain_document())
}

type VersionReplayCase = (
    fsl_replay_certificate_check::request::decoder::ReplayRequestWire,
    Result<WitnessEnvelope<StateClauseCounterexample>, fsl_replay_base::witness::WitnessRefusal>,
    Vec<(DocumentRef, Vec<u8>)>,
);

#[allow(
    clippy::too_many_arguments,
    reason = "the fixture independently selects pre/post versions, receiver, result, witness, and source"
)]
fn version_advances_replay_case(
    unit: &Unit,
    root_pre: i64,
    child_pre: Option<i64>,
    root_post: i64,
    child_post: Option<i64>,
    self_key: &str,
    result: bool,
    witness: Option<SeparatingWitnessRecord>,
    source: ReplaySource,
) -> VersionReplayCase {
    let (pre, pre_bytes) = document_ref_and_bytes("tc-3121-pre", |label| {
        let objects = version_objects(root_pre, child_pre);
        super::frame::snapshot(label, "pre", &objects)
    });
    let (post, post_bytes) = document_ref_and_bytes("tc-3121-post", |label| {
        let objects = version_objects(root_post, child_post);
        super::frame::snapshot(label, "post", &objects)
    });
    let (invocation, invocation_bytes) = document_ref_and_bytes("tc-3121-invocation", |label| {
        let mut value: serde_json::Value = serde_json::from_slice(
            &config_version_invocation_bytes(label, &pre, &post, self_key),
        )
        .expect("the invocation fixture is JSON");
        value["result"] = json!({"boolean": result});
        serde_json::to_vec(&value).expect("the invocation fixture serializes")
    });
    let documents = vec![
        (invocation.clone(), invocation_bytes),
        (pre, pre_bytes),
        (post, post_bytes),
    ];
    let observation = ClauseSelectionInput::Invocation {
        invocation: invocation.clone(),
    };
    let result = replay_case_with_observation(
        unit,
        "VersionAdvances",
        observation,
        &documents,
        witness,
        source,
    );
    (result.0, result.1, documents)
}

fn version_advances_clause_report(
    root_pre: i64,
    child_pre: Option<i64>,
    root_post: i64,
    child_post: Option<i64>,
    self_key: &str,
    result: bool,
) -> crate::spine::clause::ClauseRunReport {
    let (pre, pre_bytes) = document_ref_and_bytes("tc-3121-pre", |label| {
        let objects = version_objects(root_pre, child_pre);
        super::frame::snapshot(label, "pre", &objects)
    });
    let (post, post_bytes) = document_ref_and_bytes("tc-3121-post", |label| {
        let objects = version_objects(root_post, child_post);
        super::frame::snapshot(label, "post", &objects)
    });
    let (invocation, invocation_bytes) = document_ref_and_bytes("tc-3121-invocation", |label| {
        let mut value: serde_json::Value = serde_json::from_slice(
            &config_version_invocation_bytes(label, &pre, &post, self_key),
        )
        .expect("the invocation fixture is JSON");
        value["result"] = json!({"boolean": result});
        serde_json::to_vec(&value).expect("the invocation fixture serializes")
    });
    let domain_document = config_version_domain_document();
    let fixture = FixtureContext::new();
    let packages = fsl_model_intake::package_input(
        [domain_document.as_slice()],
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    let selection = config_version_invocation_selection("VersionAdvances", invocation.clone());
    let mut request = config_version_request_for(
        tc_3121_version_unit_text(),
        packages,
        "tc-3121-version-advances.native",
        ClauseRunSelection::Clause(selection),
    );
    request.snapshots.insert(pre, pre_bytes);
    request.snapshots.insert(post, post_bytes);
    request.invocations.insert(invocation, invocation_bytes);
    let function_modes = BTreeMap::from([("z".to_owned(), CheckMode::Kernel)]);
    super::super::run_clause_with_function_modes(request, &[], &function_modes)
        .expect("the VersionAdvances invocation reports")
}

fn version_objects(root_version: i64, child_version: Option<i64>) -> Vec<serde_json::Value> {
    match child_version {
        Some(child_version) => vec![
            super::frame::object("root", root_version, None),
            super::frame::object("child", child_version, Some("root")),
        ],
        None => vec![super::frame::object("root", root_version, None)],
    }
}

fn comparison_witness_unit_text() -> String {
    let unit = witness_unit_text()
        .lines()
        .filter(|line| {
            !line.starts_with("invariant FloatOrder")
                && !line.starts_with("invariant FloatNot")
                && !line.starts_with("invariant FloatLet")
                && !line.starts_with("invariant FloatOrOperand")
                && !line.starts_with("invariant FloatAndOperand")
                && !line.starts_with("invariant FloatImpliesOperand")
        })
        .collect::<Vec<_>>()
        .join("\n");
    unit
}

fn comparison_witness_unit() -> Unit {
    unit_for(
        comparison_witness_unit_text(),
        config_version_domain_document(),
    )
}

#[trace("FR-003-AC-9")]
#[test]
fn private_witness_and_codec_sources_keep_format_identity() {
    let _ = witness_unit();
    let _ = codec_unit();
}

/// Run the witness unit after editing its current snapshot document.
fn run_with_snapshot_edit(
    edit: impl FnOnce(&mut serde_json::Value),
) -> crate::spine::clause::ClauseRunReport {
    let mut request = clause_request("AllBelow", Snapshot::Low, "child");
    let (label, bytes) = request
        .snapshots
        .iter()
        .next()
        .expect("the witness request has one snapshot");
    let label = label.clone();
    let mut document: serde_json::Value = serde_json::from_slice(bytes).unwrap();
    edit(&mut document);
    request
        .snapshots
        .insert(label, serde_json::to_vec(&document).unwrap());
    run_clause(request).expect("a well-formed request always reports")
}

/// Assert one admission refusal's catalog, object, member and source path,
/// including the fields retained by the native result reader.
fn assert_snapshot_refusal(
    cause: &str,
    object: &str,
    member: &str,
    path: &str,
    edit: impl FnOnce(&mut serde_json::Value),
) {
    let report = run_with_snapshot_edit(edit);
    assert_eq!(
        report.disposition.stage(),
        fsl_replay_spine::spine::ClauseRunStage::Admit
    );
    // A current snapshot refuses as `SnapshotAdmission`, which keeps the
    // document labels for FR-663's locus. A state-clause run over a snapshot
    // that lacks a declared member is incomplete (FR-285-AC-14).
    use fsl_semantics::model::observation::AdmissionFailure;
    let record = match &report.disposition {
        crate::spine::clause::ClauseDisposition::SnapshotAdmission {
            failure: AdmissionFailure::Incomplete(record),
            ..
        } if cause == "missing-member" => record,
        crate::spine::clause::ClauseDisposition::SnapshotAdmission {
            failure: AdmissionFailure::Refused(record),
            ..
        } if cause != "missing-member" => record,
        other => panic!("expected the {cause} snapshot admission item, got {other:?}"),
    };
    assert_eq!(record.catalog.cause(), cause);
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some(object)
    );
    assert_eq!(record.fields.get("field").map(String::as_str), Some(member));
    assert_eq!(record.fields.get("path").map(String::as_str), Some(path));

    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(
        value.pointer("/disposition/refusal/fields/path"),
        Some(&json!(path)),
        "the native result retains the snapshot JSON pointer for {cause}"
    );
    let read = fsl_replay_spine::spine::read_native_run_result(&bytes).unwrap();
    let fsl_replay_spine::spine::NativeRunResult::Clause(read) = read else {
        panic!("the report must read as a clause-run document");
    };
    assert_eq!(
        read.fields()
            .and_then(|fields| fields.get("path"))
            .as_deref(),
        Some(path)
    );
}

/// FR-106-AC-3: admission items identify the object, member and source JSON
/// pointer for snapshot defects; a valid snapshot has no admission item.
#[trace("TC-465", "FR-106-AC-3")]
#[trace("TC-465", "FR-106-AC-82")]
#[test]
fn snapshot_admission_refusal_witnesses_name_object_member_and_path() {
    assert_snapshot_refusal(
        "missing-member",
        "root",
        "versionNumber",
        "/populations/0/objects/0/fields/versionNumber",
        |document| {
            document["populations"][0]["objects"][0]["fields"]
                .as_object_mut()
                .unwrap()
                .remove("versionNumber");
        },
    );
    assert_snapshot_refusal(
        "unknown-member",
        "root",
        "extra",
        "/populations/0/objects/0/fields/extra",
        |document| {
            document["populations"][0]["objects"][0]["fields"]["extra"] = json!({"boolean":true});
        },
    );
    assert_snapshot_refusal(
        "invalid-value",
        "root",
        "versionNumber",
        "/populations/0/objects/0/fields/versionNumber",
        |document| {
            document["populations"][0]["objects"][0]["fields"]["versionNumber"] =
                json!({"integer":"1001"});
        },
    );
    assert_snapshot_refusal(
        "wrong-value-kind",
        "root",
        "versionNumber",
        "/populations/0/objects/0/fields/versionNumber",
        |document| {
            document["populations"][0]["objects"][0]["fields"]["versionNumber"] =
                json!({"boolean":true});
        },
    );
    assert_snapshot_refusal(
        "duplicate-identity",
        "root",
        "key",
        "/populations/0/objects/2/key",
        |document| {
            let duplicate = document["populations"][0]["objects"][0].clone();
            document["populations"][0]["objects"]
                .as_array_mut()
                .unwrap()
                .push(duplicate);
        },
    );

    let report = run("AllBelow", Snapshot::Low, "child");
    assert_ne!(
        report.disposition.stage(),
        fsl_replay_spine::spine::ClauseRunStage::Admit
    );
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert!(value.pointer("/disposition/refusal").is_none());
    let read = fsl_replay_spine::spine::read_native_run_result(&bytes).unwrap();
    let fsl_replay_spine::spine::NativeRunResult::Clause(read) = read else {
        panic!("the report must read as a clause-run document");
    };
    assert!(read.fields().is_none());
}

/// FR-663-AC-5 (TC-1746): the native result's document locus of a refused
/// field value names the snapshot, the pointer to the field, the object's
/// population and key, and the field as the member, though the refusal itself
/// names no member for a value that does not fit.
#[trace("TC-1746", "FR-663-AC-5")]
#[test]
fn a_refused_field_value_locus_names_the_object_and_the_member() {
    for (cause, value) in [
        ("wrong-value-kind", json!({"boolean": true})),
        ("invalid-value", json!({"integer": "1001"})),
    ] {
        let report = run_with_snapshot_edit(|document| {
            document["populations"][0]["objects"][0]["fields"]["versionNumber"] = value;
        });
        let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
        let result: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(result["disposition"]["refusal"]["cause"], cause, "{result}");
        assert_eq!(
            result["disposition"]["refusal"]["locus"],
            json!({
                "kind": "document",
                "document": {"authority": "test", "identity": "low"},
                "path": null,
                "pointer": "/populations/0/objects/0/fields/versionNumber",
                "object": {
                    "population": "ix://test/config-version/config_history",
                    "key": "root"
                },
                "member": "versionNumber"
            }),
            "{cause}"
        );
    }
    let report = run_with_snapshot_edit(|document| {
        let duplicate = document["populations"][0]["objects"][0].clone();
        document["populations"][0]["objects"]
            .as_array_mut()
            .unwrap()
            .push(duplicate);
    });
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let result: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(
        result["disposition"]["refusal"]["locus"],
        json!({
            "kind": "document",
            "document": {"authority": "test", "identity": "low"},
            "path": null,
            "pointer": "/populations/0/objects/2/key",
            "object": {
                "population": "ix://test/config-version/config_history",
                "key": "root"
            },
            "member": "key"
        })
    );
}

/// FR-267-AC-2: a structurally valid deciding value still refuses when its
/// scalar payload or path identity is outside the canonical domain.
#[trace("TC-742", "FR-267-AC-2")]
#[test]
fn native_result_two_reader_rejects_invalid_witness_scalar_and_path() {
    let report = run("AllBelow", Snapshot::High, "mid");
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let valid: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    for (member, edit) in [
        ("deciding_element", 0),
        ("deciding_element", 1),
        ("deciding_element", 2),
        ("value_path", 3),
    ] {
        let mut value = valid.clone();
        if edit == 0 {
            value["witness"]["deciding_element"] =
                json!({"kind":"integer", "decimal":"not-an-integer"});
        } else if edit == 1 {
            value["witness"]["deciding_element"] =
                json!({"kind":"decimal", "coefficient":"not-an-integer", "scale":0});
        } else if edit == 2 {
            value["witness"]["deciding_element"] = json!({
                "kind":"reference", "universe":"bad-digest", "type":"bad-digest",
                "object_identity":"child"
            });
        } else {
            let subject = &mut value["witness"]["value_path"]["root"]["subject"];
            if subject["tag"] == "built" {
                subject["occurrence"]["node_id"] = json!("bad-digest");
            } else {
                subject["universe"] = json!("bad-digest");
            }
        }
        let error =
            fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&value).unwrap())
                .err()
                .expect("malformed witness scalar or path must refuse");
        assert!(error.to_string().contains(member), "{member}: {error}");
    }
}

/// FR-267-AC-1: the clause-run producer carries the basis and the exact
/// decisive record, while closed and exhausted runs omit the record.
#[trace("TC-742", "FR-267-AC-1")]
#[trace("FR-267-AC-43", "FSpec-FR-352-AC-30")]
#[test]
fn native_result_two_writes_decisive_closed_and_unavailable_reports() {
    let mut bounded = clause_request("AllBelow", Snapshot::High, "mid");
    bounded.accounting.integer_bits = 0;
    let bounded = run_clause(bounded).unwrap();
    assert_eq!(
        bounded.disposition.category(),
        filament_semantic_value::catalog::Category::Incomplete
    );
    for (report, basis, has_witness) in [
        (
            run("AllBelow", Snapshot::High, "mid"),
            "decisive-counterexample",
            true,
        ),
        (
            run("AllBelow", Snapshot::Low, "child"),
            "closed-scope",
            false,
        ),
        (bounded, "unavailable", false),
    ] {
        let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
        let document = filament_canonical::read(&bytes, u64::MAX).unwrap();
        assert_eq!(
            bytes,
            filament_canonical::to_vec(&document.root(), filament_canonical::Limits::new(u64::MAX))
                .unwrap()
        );
        let value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(value["format"], "native-run-result/2");
        assert_eq!(value["basis"], basis);
        assert_eq!(value.get("witness").is_some(), has_witness);
        if report.disposition.truth().is_some() {
            assert_eq!(value["disposition"]["outcome"]["kind"], "completed");
            assert_eq!(value["disposition"]["outcome"]["value"]["kind"], "boolean");
            assert_eq!(
                value["disposition"]["outcome"]["value"]["value"],
                report.disposition.truth().unwrap()
            );
        }
        let read = fsl_replay_spine::spine::read_native_run_result(&bytes).unwrap();
        let fsl_replay_spine::spine::NativeRunResult::Clause(read) = read else {
            panic!("the report must read as a clause-run document");
        };
        assert_eq!(read.basis(), basis);
        assert_eq!(read.has_witness(), has_witness);
        if basis == "unavailable" {
            let outcome = &value["disposition"]["outcome"];
            assert_eq!(outcome["kind"], "stopped");
            assert_eq!(outcome["stop"]["cause"], "value-limit");
            assert_eq!(outcome["stop"]["setting"], "value.integer_bits");
            assert_eq!(outcome["stop"]["bound"], "0");
            let Some(fsl_replay_spine::spine::NativeRunOutcome::Stopped(stop)) = read.outcome()
            else {
                panic!("the bounded state run retains its stop");
            };
            assert!(stop.needed.is_some());
        }
        if has_witness {
            assert_eq!(value["witness"]["index"], 1);
            assert!(value["witness"].get("quantifier").is_some());
            assert!(value["witness"].get("deciding_element").is_some());
            assert!(value["witness"].get("value_path").is_some());
            assert!(value["witness"].get("trace_position").is_none());
        }
    }
}

/// FR-267-AC-1, FSpec FR-352: the production writer's bytes read as the one
/// declared type and write back as the same canonical bytes, and the typed
/// members equal the values FR-352 assigns by hand: a closed-scope `true`
/// claim is stage `evaluate`, category `success`, a completed Boolean outcome
/// and `closed-scope` settlement.
#[trace("FR-267-AC-1")]
#[test]
fn native_result_two_one_declared_type_round_trips_the_writer_bytes() {
    let report = run("AllBelow", Snapshot::Low, "child");
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    assert_eq!(
        crate::spine::native_result::reencode_clause_document(&bytes),
        bytes
    );
    let value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(
        value["disposition"],
        serde_json::json!({
            "stage": "evaluate",
            "category": "success",
            "truth": true,
            "outcome": {"kind": "completed", "value": {"kind": "boolean", "value": true}},
        })
    );
    assert_eq!(value["basis"], "closed-scope");
    let fsl_replay_spine::spine::NativeRunResult::Clause(read) =
        fsl_replay_spine::spine::read_native_run_result(&bytes).unwrap()
    else {
        panic!("a clause-run document");
    };
    assert_eq!(
        (read.stage(), read.category(), read.truth(), read.basis()),
        ("evaluate", "success", Some(true), "closed-scope")
    );
}

/// FR-267-AC-8: a member the declared type does not define is refused by the
/// one strict reader, and so is a changed format label.
#[trace("FR-267-AC-8")]
#[test]
fn native_result_two_declared_type_refuses_an_injected_member_and_label() {
    let report = run("AllBelow", Snapshot::Low, "child");
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let mut value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    value["disposition"]["injected"] = serde_json::json!(1);
    let injected = fsl_foundation::canonical_json::encode(&value).unwrap();
    assert!(fsl_replay_spine::spine::read_native_run_result(&injected).is_err());
    let mut value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    value["format"] = serde_json::json!("native-run-result/3");
    let relabelled = fsl_foundation::canonical_json::encode(&value).unwrap();
    assert!(matches!(
        fsl_replay_spine::spine::read_native_run_result(&relabelled),
        Err(fsl_replay_spine::spine::NativeRunReadError::UnsupportedFormat(_))
    ));
}

/// FR-267-AC-8, FSpec FR-352-AC-8: an absent optional top-level member is
/// omitted, so each one written as `null` refuses at that member.
#[trace("FR-267-AC-8")]
#[test]
fn native_result_two_refuses_null_for_each_absent_optional_member() {
    let report = run("AllBelow", Snapshot::Low, "child");
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let valid: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    for member in [
        "support",
        "late",
        "admitted_late",
        "result_identity",
        "input_identity",
        "relation",
        "lineage",
        "evidence_ledger",
        "witness",
        "extraction",
        "ledger",
        "limits",
    ] {
        assert!(
            valid.get(member).is_none(),
            "{member} is absent when unused"
        );
        let mut value = valid.clone();
        value[member] = serde_json::Value::Null;
        let bytes = fsl_foundation::canonical_json::encode(&value).unwrap();
        let error = fsl_replay_spine::spine::read_native_run_result(&bytes)
            .err()
            .unwrap_or_else(|| panic!("`null` for {member} must refuse"));
        assert!(error.to_string().contains(member), "{member}: {error}");
    }
}

/// FR-267-AC-8, FSpec FR-352: an item admission refusal takes its category
/// from its catalog code, so a caller cannot write a document the strict
/// reader refuses, and a code the catalog does not define is not written.
#[trace("FR-267-AC-8")]
#[test]
fn item_run_result_category_follows_the_catalog_code() {
    let usage = fsl_semantics::model::observation::AdmissionUsage::default();
    for (code, cause, expected) in [
        ("invalid_runtime_input", "wrong-role-mapping", "refusal"),
        ("incomplete_population", "incomplete-scope", "incomplete"),
    ] {
        let outcome = fsl_replay_spine::spine::ItemRunOutcome::Unadmitted {
            code: code.to_owned(),
            cause: cause.to_owned(),
            fields: std::collections::BTreeMap::new(),
        };
        let value = fsl_replay_spine::spine::item_run_result_value(&outcome, &usage, None).unwrap();
        assert_eq!(value["disposition"]["category"], expected, "{code}");
        let bytes = fsl_foundation::canonical_json::encode(&value).unwrap();
        let fsl_replay_spine::spine::NativeRunResult::Clause(read) =
            fsl_replay_spine::spine::read_native_run_result(&bytes).unwrap()
        else {
            panic!("expected a clause record");
        };
        assert_eq!((read.stage(), read.category()), ("admit", expected));
    }
    let unknown = fsl_replay_spine::spine::ItemRunOutcome::Unadmitted {
        code: "not_a_catalog_code".to_owned(),
        cause: "x".to_owned(),
        fields: std::collections::BTreeMap::new(),
    };
    assert!(matches!(
        fsl_replay_spine::spine::item_run_result_value(&unknown, &usage, None),
        Err(fsl_replay_spine::spine::NativeRunResultError::UnknownCatalogCode(code)) if code == "not_a_catalog_code"
    ));
}

/// FR-109-AC-1: the Boolean completion must agree with both truth and its
/// success or violation category.
#[trace("TC-742", "FR-267-AC-9")]
#[test]
fn native_result_two_reader_rejects_category_verdict_mismatch() {
    for (report, wrong_value) in [
        (run("AllBelow", Snapshot::Low, "child"), false),
        (run("AllBelow", Snapshot::High, "mid"), true),
    ] {
        let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
        let mut value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        value["disposition"]["truth"] = json!(wrong_value);
        value["disposition"]["outcome"]["value"]["value"] = json!(wrong_value);
        let error =
            fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&value).unwrap())
                .err()
                .expect("a mismatched category and completion must refuse");
        assert!(error.to_string().contains("disposition.outcome"), "{error}");
    }
}

/// FR-109/FR-352's shared member inventory: each assigned base, usage,
/// Boolean outcome and separating-witness member survives a typed read;
/// deletion, `null` and a wrong shape refuse at that member.
#[trace("TC-742", "FR-267-AC-1", "FR-267-AC-2", "FR-267-AC-9")]
#[test]
fn native_result_two_member_inventory_refuses_independent_edits() {
    let report = run("AllBelow", Snapshot::High, "mid");
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let valid: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let fsl_replay_spine::spine::NativeRunResult::Clause(read) =
        fsl_replay_spine::spine::read_native_run_result(&bytes).unwrap()
    else {
        panic!("clause result")
    };
    assert_eq!(read.stage(), "evaluate");
    assert_eq!(read.category(), "violation");
    assert_eq!(read.truth(), Some(false));
    assert!(matches!(
        read.outcome(),
        Some(fsl_replay_spine::spine::NativeRunOutcome::Boolean(false))
    ));
    assert_eq!(read.basis(), "decisive-counterexample");
    assert!(read.has_witness());
    assert_eq!(
        read.admission_usage().0,
        report.usage.admission_consumed.document_bytes
    );

    let members = [
        ("/format", "format"),
        ("/disposition", "disposition"),
        ("/usage", "usage"),
        ("/basis", "basis"),
        ("/witness", "witness"),
        ("/disposition/stage", "stage"),
        ("/disposition/category", "category"),
        ("/disposition/truth", "truth"),
        ("/disposition/outcome", "outcome"),
        ("/disposition/outcome/kind", "kind"),
        ("/disposition/outcome/value", "outcome"),
        ("/disposition/outcome/value/kind", "outcome"),
        ("/disposition/outcome/value/value", "outcome"),
        ("/usage/admission", "admission"),
        ("/usage/admission/document_bytes", "document_bytes"),
        ("/usage/admission/objects", "objects"),
        ("/usage/admission/values", "values"),
        ("/witness/quantifier", "quantifier"),
        ("/witness/deciding_element", "deciding_element"),
        ("/witness/index", "index"),
        ("/witness/value_path", "value_path"),
    ];
    for (pointer, member) in members {
        assert!(
            valid.pointer(pointer).is_some(),
            "missing fixture {pointer}"
        );
        let (parent, key) = pointer.rsplit_once('/').unwrap();
        let mut deleted = valid.clone();
        deleted
            .pointer_mut(parent)
            .unwrap()
            .as_object_mut()
            .unwrap()
            .remove(key);
        let mut null = valid.clone();
        *null.pointer_mut(pointer).unwrap() = serde_json::Value::Null;
        let mut wrong = valid.clone();
        *wrong.pointer_mut(pointer).unwrap() = json!([]);
        for (edit, value) in [("deleted", deleted), ("null", null), ("wrong", wrong)] {
            let error = fsl_replay_spine::spine::read_native_run_result(
                &serde_json::to_vec(&value).unwrap(),
            )
            .err()
            .expect("assigned member mutation must refuse");
            assert!(
                error.to_string().contains(member),
                "{pointer} {edit}: {error}"
            );
        }
    }
}

/// FR-267-AC-1: a caller cannot serialize a decisive report after dropping
/// its separating record, or attach a record to a closed-scope report.
#[trace("TC-742", "FR-267-AC-1")]
#[test]
fn native_result_two_writer_refuses_inconsistent_basis_and_witness() {
    let mut decisive = run("AllBelow", Snapshot::High, "mid");
    decisive.witness = None;
    assert!(matches!(
        fsl_replay_spine::spine::write_clause_run_result(&decisive),
        Err(fsl_replay_spine::spine::NativeRunResultError::BasisWitness)
    ));

    let mut closed = run("AllBelow", Snapshot::Low, "child");
    closed.witness = run("AllBelow", Snapshot::High, "mid").witness;
    assert!(matches!(
        fsl_replay_spine::spine::write_clause_run_result(&closed),
        Err(fsl_replay_spine::spine::NativeRunResultError::BasisWitness)
    ));
}

/// FR-267-AC-17: Quire's diagnostics and clauses are written in Quire's
/// encoding and read back unchanged.
#[trace("TC-109", "FR-267-AC-17")]
#[test]
fn native_result_two_writer_round_trips_extraction_diagnostics_and_clauses() {
    use quire_rs::semantic::{ClauseRef, SemanticDiagnostic, SemanticSeverity, SourceLocus};

    let span = SourceLocus {
        source_identity: "ix://agent-ix/spec".to_owned(),
        path: "spec.md".to_owned(),
        start_line: 3,
        start_column: 1,
        end_line: Some(4),
        end_column: Some(2),
    };
    let span_json = json!({
        "sourceIdentity": "ix://agent-ix/spec", "path": "spec.md",
        "startLine": 3, "startColumn": 1, "endLine": 4, "endColumn": 2
    });
    let target = SourceLocus {
        source_identity: "ix://agent-ix/target".to_owned(),
        path: "target.md".to_owned(),
        ..span.clone()
    };
    let target_json = json!({
        "sourceIdentity": "ix://agent-ix/target", "path": "target.md",
        "startLine": 3, "startColumn": 1, "endLine": 4, "endColumn": 2
    });
    let expected = json!({
        "original": {"authority": "agent-ix", "identity": "ix://agent-ix/spec", "path": "spec.md", "bytes": []},
        "body": {"authority": "agent-ix", "identity": "body", "document": "Body", "bytes": []},
        "binding": {"clause": "check", "package": "fixture/package"},
        "outcome": {
            "availability": {"state": "available", "reason": "partial", "lossy": true},
            "clause_text": {"check": "true"},
            "diagnostics": [{
                "code": "unchecked-language", "severity": "advisory", "message": "unchecked",
                "line": 3, "column": 1, "reason": "unknown-token",
                "sourceSpan": span_json.clone(), "targetSpan": target_json.clone(), "section": "Invariants"
            }],
            "clauses": [{"language": "ix:native", "clauseId": "check", "sourceSpan": span_json}]
        },
        "map": {
            "region": {"start": 0, "end": 1},
            "segments": [{"body_start": 0, "body_end": 1, "original_start": 0, "original_end": 1}]
        }
    });
    let mut record: fsl_replay_spine::spine::ExtractionRecord =
        serde_json::from_value(expected.clone()).unwrap();
    record.outcome.availability.reason = Some("partial".to_owned());
    record.outcome.diagnostics = vec![SemanticDiagnostic {
        code: "unchecked-language".to_owned(),
        severity: SemanticSeverity::Advisory,
        message: "unchecked".to_owned(),
        line: Some(3),
        column: Some(1),
        reason: Some("unknown-token".to_owned()),
        source_span: Some(span.clone()),
        target_span: Some(target),
        section: Some("Invariants".to_owned()),
    }];
    record.outcome.clauses = Some(vec![ClauseRef {
        language: "ix:native".to_owned(),
        clause_id: "check".to_owned(),
        source_span: Some(span),
    }]);

    let report = run("AllBelow", Snapshot::High, "mid");
    let bytes = fsl_replay_spine::spine::write_clause_run_result_for_with_extraction(
        &report,
        None,
        Some(record),
    )
    .unwrap();
    let written: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(written["extraction"], expected);

    let fsl_replay_spine::spine::NativeRunResult::Clause(read) =
        fsl_replay_spine::spine::read_native_run_result(&bytes).unwrap()
    else {
        panic!("expected a clause record");
    };
    assert_eq!(serde_json::to_value(read.extraction()).unwrap(), expected);

    let mut absent = written.clone();
    absent["extraction"]["outcome"]["diagnostics"][0]
        .as_object_mut()
        .unwrap()
        .remove("targetSpan");
    let fsl_replay_spine::spine::NativeRunResult::Clause(read) =
        fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&absent).unwrap())
            .unwrap()
    else {
        panic!("expected the record without optional targetSpan");
    };
    let retained = serde_json::to_value(read.extraction()).unwrap();
    assert!(retained["outcome"]["diagnostics"][0]
        .get("targetSpan")
        .is_none());

    let mut unknown = target_json.clone();
    unknown["unexpected"] = json!(true);
    for target in [json!(null), json!(0), json!([]), unknown] {
        let mut invalid = written.clone();
        invalid["extraction"]["outcome"]["diagnostics"][0]["targetSpan"] = target;
        let Err(error) =
            fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&invalid).unwrap())
        else {
            panic!("invalid optional targetSpan must refuse");
        };
        assert!(error.to_string().contains("targetSpan"), "{error}");
    }
}

/// FR-267-AC-17: an extraction map with no segments is refused at
/// `extraction.map.segments`, by the document type and not by a later check.
#[trace("TC-109", "FR-267-AC-17")]
#[test]
fn native_result_two_refuses_an_extraction_map_with_no_segments() {
    let record: fsl_replay_spine::spine::ExtractionRecord = serde_json::from_value(json!({
        "original": {"authority": "agent-ix", "identity": "ix://agent-ix/spec", "path": "spec.md", "bytes": []},
        "body": {"authority": "agent-ix", "identity": "body", "document": "Body", "bytes": []},
        "binding": {"clause": "check", "package": "fixture/package"},
        "outcome": {"availability": {"state": "available", "reason": "partial", "lossy": true}, "clause_text": {"check": "true"}, "diagnostics": []},
        "map": {"region": {"start": 0, "end": 1}, "segments": [
            {"body_start": 0, "body_end": 1, "original_start": 0, "original_end": 1}]}
    }))
    .unwrap();
    let report = run("AllBelow", Snapshot::High, "mid");
    let bytes = fsl_replay_spine::spine::write_clause_run_result_for_with_extraction(
        &report,
        None,
        Some(record),
    )
    .unwrap();
    assert!(fsl_replay_spine::spine::read_native_run_result(&bytes).is_ok());

    let mut document: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    document["extraction"]["map"]["segments"] = json!([]);
    let edited = serde_json::to_vec(&document).unwrap();
    let Err(error) = fsl_replay_spine::spine::read_native_run_result(&edited) else {
        panic!("an empty segment array must be refused");
    };
    assert!(
        error.to_string().contains("extraction.map.segments"),
        "{error}"
    );
}

/// FR-267-AC-2: each independent malformed witness, basis and format edit
/// refuses at the member it changed.
#[trace("TC-742", "FR-267-AC-2")]
#[test]
fn native_result_two_reader_refuses_witness_basis_and_version_edits() {
    let report = run("AllBelow", Snapshot::High, "mid");
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let valid: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    type WireEdit = (&'static str, fn(&mut serde_json::Value));
    let edits: &[WireEdit] = &[
        ("index", |v| {
            v["witness"].as_object_mut().unwrap().remove("index");
        }),
        ("deciding_element", |v| {
            v["witness"]["deciding_element"] = json!(null)
        }),
        ("deciding_element", |v| {
            v["witness"]["deciding_element"] = json!({"kind":"future"})
        }),
        ("extra", |v| v["witness"]["extra"] = json!(true)),
        ("trace_position", |v| {
            v["witness"]["trace_position"] = json!(0)
        }),
        ("basis", |v| {
            v.as_object_mut().unwrap().remove("basis");
        }),
        ("witness", |v| v["basis"] = json!("closed-scope")),
        ("witness", |v| {
            v.as_object_mut().unwrap().remove("witness");
        }),
        ("format", |v| v["format"] = json!("native-run-result/1")),
        ("format", |v| v["format"] = json!("native-run-result/3")),
        ("format", |v| {
            v.as_object_mut().unwrap().remove("format");
        }),
    ];
    for (member, edit) in edits {
        let mut value = valid.clone();
        edit(&mut value);
        let error =
            fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&value).unwrap())
                .err()
                .expect("the edited document must refuse");
        assert!(
            error.to_string().contains(member),
            "{member} edit refused at {error}"
        );
    }
}

/// FR-261/FR-267: the strict reader retains a deeply nested typed deciding
/// element through its canonical arena and resolves it with the package.
#[trace("TC-742", "FR-267-AC-9")]
#[test]
fn native_result_two_reader_keeps_deciding_element_beyond_128_levels() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_unit();
    let fixture = FixtureContext::new();
    let report = run("AllBelow", Snapshot::High, "mid");
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let fsl_replay_spine::spine::NativeRunResult::Clause(original) =
        fsl_replay_spine::spine::read_native_run_result(&bytes).unwrap()
    else {
        panic!("clause")
    };
    assert!(records_equal(
        (original
            .witness(&unit.compiled.package, fixture.bounds(), fixture.storage())
            .unwrap())
        .as_ref(),
        (report.witness).as_ref(),
        &mut comparison_owner
    ));
    let mut value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let mut element = json!({"kind":"boolean", "value":true});
    let mut ty = json!({"kind":"boolean"});
    for _ in 0..160 {
        element = json!({"kind":"option", "payload_type":ty.clone(), "payload":element});
        ty = json!({"kind":"option", "payload":ty});
    }
    value["witness"]["deciding_element"] = element;
    let bytes = serde_json::to_vec(&value).unwrap();
    let fsl_replay_spine::spine::NativeRunResult::Clause(read) =
        fsl_replay_spine::spine::read_native_run_result(&bytes).unwrap()
    else {
        panic!("clause")
    };
    let witness = read
        .witness(&unit.compiled.package, fixture.bounds(), fixture.storage())
        .unwrap()
        .unwrap();
    assert_eq!(witness.index, Some(1));
}

/// FR-267: malformed command details deeper than serde_json's default
/// recursion limit reach the code-specific diagnostic instead of failing at
/// an unrelated parser depth ceiling.
#[trace("TC-742", "FR-267-AC-10")]
#[test]
fn native_result_two_command_details_keep_deep_wire_diagnostic() {
    let mut details = json!({"stage":"call", "invariant":"broken"});
    for _ in 0..160 {
        details = json!({"nested":details});
    }
    let envelope = json!({
        "format":"native-run-result/2", "stage":"call",
        "code":"runtime_invariant", "cause":"wrong-cause",
        "message":"broken", "details":details, "basis":"unavailable"
    });
    let error =
        fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&envelope).unwrap())
            .err()
            .expect("the wrong catalog cause must refuse");
    assert!(error.to_string().contains("cause"), "{error}");
}

/// FR-267-AC-9: the FR-100 refusal record stays inside `outcome`, including
/// its catalog fields and the typed location of the rejecting expression.
#[trace("TC-742", "FR-267-AC-9")]
#[test]
fn native_result_two_retains_refused_outcome_members() {
    use filament_semantic_value::catalog::CatalogCode;
    use filament_semantic_value::location::{
        ExpressionLocation as Location, ExpressionOwner as Origin,
    };
    use fsl_replay_spine::spine::{CallOutcome, CallRefusal};

    let mut report = run("AllBelow", Snapshot::Low, "child");
    report.disposition = ClauseDisposition::Evaluate(CallOutcome::Refused(CallRefusal::Record {
        code: CatalogCode::new("integer_out_of_domain", "outside-domain"),
        fields: BTreeMap::from([("expected", "Int[0, 9]".to_owned())]),
        locus: Some(fsl_replay_spine::spine::CallLocus {
            file: "fixture.native".to_owned(),
            span: fsl_foundation::LocatedSpan {
                start: fsl_foundation::Position {
                    byte: 0,
                    line: 1,
                    column: 1,
                },
                end: fsl_foundation::Position {
                    byte: 2,
                    line: 1,
                    column: 3,
                },
            },
        }),
        location: Some(Location::at(Origin::Expression, &[2, 1])),
    }));
    report.basis = fsl_replay_base::proof_result::SettlementBasis::Unavailable;
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(
        value["disposition"]["outcome"],
        json!({
            "kind":"refused", "code":"integer_out_of_domain", "cause":"outside-domain",
            "fields":{"expected":"Int[0, 9]"},
            "locus":{"file":"fixture.native",
                "span":{"start":{"byte":0,"line":1,"column":1},"end":{"byte":2,"line":1,"column":3}}},
            "location":{"origin":{"kind":"expression"},"path":[2,1]}
        })
    );
    let fsl_replay_spine::spine::NativeRunResult::Clause(read) =
        fsl_replay_spine::spine::read_native_run_result(&bytes).unwrap()
    else {
        panic!("expected clause result")
    };
    assert!(read.has_outcome_location());
    assert!(read.has_outcome_locus());
    let Some(fsl_replay_spine::spine::NativeRunOutcome::Refused {
        code,
        cause,
        fields,
        locus,
        location,
    }) = read.outcome()
    else {
        panic!("expected typed refusal outcome")
    };
    assert_eq!((code, cause), ("integer_out_of_domain", "outside-domain"));
    assert_eq!(
        fields
            .unwrap()
            .get("expected")
            .and_then(serde_json::Value::as_str),
        Some("Int[0, 9]")
    );
    assert_eq!(locus.unwrap().span.end.byte, 2);
    assert_eq!(location.unwrap().path, [2, 1]);
    assert_eq!(read.outcome_locus().unwrap().file, "fixture.native");
    assert_eq!(read.outcome_locus().unwrap().span.end.byte, 2);
    assert_eq!(read.outcome_location().unwrap().path, [2, 1]);
    assert!(matches!(
        &read.outcome_location().unwrap().origin,
        fsl_replay_spine::spine::CallOrigin::Expression
    ));
    for edit in ["fields", "locus", "location"] {
        let mut mutated = value.clone();
        mutated["disposition"]["outcome"]
            .as_object_mut()
            .unwrap()
            .insert(edit.into(), serde_json::Value::Null);
        let error =
            fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&mutated).unwrap())
                .err()
                .unwrap();
        assert!(
            error.to_string().contains("disposition.outcome"),
            "{edit}: {error}"
        );
    }
    for removed in ["code", "cause", "fields", "locus", "location"] {
        let mut mutated = value.clone();
        mutated["disposition"]["outcome"]
            .as_object_mut()
            .unwrap()
            .remove(removed);
        let error =
            fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&mutated).unwrap())
                .err()
                .expect("an assigned outcome member cannot be deleted");
        assert!(error.to_string().contains(removed), "{removed}: {error}");
    }
    let mut fabricated = value.clone();
    fabricated["disposition"]["outcome"]["cause"] = json!("fabricated-cause");
    let error =
        fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&fabricated).unwrap())
            .err()
            .expect("a kernel refusal must retain its catalog cause");
    assert!(error.to_string().contains("cause"), "{error}");
}

/// FR-267-AC-9: an internal failure preserves its stable typed fault and
/// cannot be read after an assigned fault member is removed.
#[trace("TC-742", "FR-267-AC-9")]
#[test]
fn native_result_two_retains_internal_fault() {
    let mut report = run("AllBelow", Snapshot::Low, "child");
    report.disposition = ClauseDisposition::EvaluateFault(
        filament_semantic_value::catalog::InternalFault::new("evaluate", "broken-map"),
    );
    report.basis = fsl_replay_base::proof_result::SettlementBasis::Unavailable;
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let mut value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(
        value["disposition"]["internal_fault"],
        json!({
            "stage":"evaluate", "invariant":"broken-map"
        })
    );
    assert!(value["disposition"].get("outcome").is_none());
    assert!(matches!(
        fsl_replay_spine::spine::read_native_run_result(&bytes),
        Ok(fsl_replay_spine::spine::NativeRunResult::Clause(_))
    ));
    value["disposition"]["internal_fault"]
        .as_object_mut()
        .unwrap()
        .remove("invariant");
    assert!(
        fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&value).unwrap())
            .is_err()
    );
}

/// FR-267-AC-9: selection failures retain the FR-109 refusal record.
#[trace("TC-742", "FR-267-AC-9")]
#[test]
fn native_result_two_retains_selection_refusal_record() {
    let report = run("Missing", Snapshot::Low, "child");
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(value["disposition"]["stage"], "select");
    assert_eq!(
        value["disposition"]["refusal"]["code"],
        "missing_declaration"
    );
    assert_eq!(value["disposition"]["refusal"]["cause"], "missing-name");
    assert!(value["disposition"].get("code").is_none());
    assert!(matches!(
        fsl_replay_spine::spine::read_native_run_result(&bytes),
        Ok(fsl_replay_spine::spine::NativeRunResult::Clause(_))
    ));
    for member in ["cause", "fields"] {
        let mut edited = value.clone();
        edited["disposition"]["refusal"]
            .as_object_mut()
            .unwrap()
            .remove(member);
        let error =
            fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&edited).unwrap())
                .err()
                .unwrap();
        assert!(error.to_string().contains(member), "{member}: {error}");
    }
    let mut missing_name = value.clone();
    missing_name["disposition"]["refusal"]["fields"]
        .as_object_mut()
        .unwrap()
        .remove("name");
    let error = fsl_replay_spine::spine::read_native_run_result(
        &serde_json::to_vec(&missing_name).unwrap(),
    )
    .err()
    .expect("selection's assigned name must not disappear");
    assert!(error.to_string().contains("fields"), "{error}");
    let mut wrong_category = value.clone();
    wrong_category["disposition"]["category"] = json!("unsupported");
    let error = fsl_replay_spine::spine::read_native_run_result(
        &serde_json::to_vec(&wrong_category).unwrap(),
    )
    .err()
    .expect("selection category must follow its catalog code");
    assert!(error.to_string().contains("category"), "{error}");
}

/// FR-255/FR-352: a compile limit retains its exact bound, reached counter
/// and setting, including a counter above u64::MAX.
#[trace("TC-742", "FR-267-AC-9")]
#[test]
fn native_result_two_retains_compile_limit_fields() {
    let mut report = run("AllBelow", Snapshot::Low, "child");
    report.disposition =
        ClauseDisposition::Compile(Box::new(fsl_replay_spine::spine::CompileRefusal::Limit(
            fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::S3Nodes,
                5,
                u128::from(u64::MAX) + 1,
            ),
        )));
    report.basis = fsl_replay_base::proof_result::SettlementBasis::Unavailable;
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let fields = &value["disposition"]["refusal"]["fields"];
    assert_eq!(
        fields,
        &json!({
            "kind":"node-count-exceeded", "bound":"5",
            "actual":"18446744073709551616", "setting":"s3.nodes"
        })
    );
    let fsl_replay_spine::spine::NativeRunResult::Clause(read) =
        fsl_replay_spine::spine::read_native_run_result(&bytes).unwrap()
    else {
        panic!("clause")
    };
    assert_eq!(
        read.fields().unwrap().get("setting").as_deref(),
        Some("s3.nodes")
    );
    for member in ["kind", "bound", "actual", "setting"] {
        let mut edited = value.clone();
        edited["disposition"]["refusal"]["fields"]
            .as_object_mut()
            .unwrap()
            .remove(member);
        let error =
            fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&edited).unwrap())
                .err()
                .expect("missing compile limit field must refuse");
        assert!(error.to_string().contains("fields"), "{member}: {error}");
    }
    for member in ["kind", "bound", "actual", "setting"] {
        let mut edited = value.clone();
        edited["disposition"]["refusal"]["fields"][member] = json!(7);
        let error =
            fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&edited).unwrap())
                .err()
                .expect("wrongly typed compile limit field must refuse");
        assert!(error.to_string().contains("fields"), "{member}: {error}");
    }
}

/// `clause` of `unit` admitted over `snapshot`, self `self_key`, and
/// evaluated once by FR-107 under the shared fixture bounds: observations and
/// the evaluation.
fn evaluate(
    unit: &Unit,
    clause: &str,
    snapshot: Snapshot,
    self_key: &str,
) -> (AdmittedObservations, ClauseEvaluation) {
    let (selection, snapshots) = selection(clause, snapshot, self_key);
    let fixture = FixtureContext::new();
    let mut context = fsl_replay_spine::route::route_ctx(fixture.bounds(), Default::default());
    let packages = fsl_model_intake::package_input(
        [unit.domain_document.as_slice()], context.bounds(), context.builder(),
    ).unwrap();
    let graph = unit.compiled.package.checker_record();
    let declaration = graph
        .checked()
        .state_clause(clause)
        .expect("the clause is declared");
    let invocations = BTreeMap::new();
    let observations = admit_clause_observations(
        graph,
        declaration,
        crate::spine::clause::ObservationSources {
            packages: &packages,
            model_limits: ModelNormalizationLimits::default(),
            provisions: &Provisions { snapshots: &snapshots, invocations: &invocations },
            observation_limits: ObservationLimits::default(),
        },
        &selection,
        &context,
    )
    .expect("the snapshot admits");
    let name = QualifiedName::unqualified(clause, context.bounds(), context.builder())
        .expect("fixture clause name");
    let evaluation = unit
        .compiled
        .package
        .evaluate_clause(&name, &observations, &mut context)
        .expect("the clause evaluates");
    (observations, evaluation)
}

/// FR-265's derivation of `clause` over `snapshot`, self `self_key`.
fn derive(
    unit: &Unit,
    clause: &str,
    snapshot: Snapshot,
    self_key: &str,
) -> Option<(SettlementBasis, Option<SeparatingWitnessRecord>)> {
    let (_, mut evaluation) = evaluate(unit, clause, snapshot, self_key);
    let declaration = unit.state_clause(clause);
    let record = unit.compiled.package.checker_record();
    let fixture = FixtureContext::new();
    derive_separating_witness(
        record,
        declaration,
        &mut evaluation,
        fixture.bounds(),
        fixture.storage(),
    )
        .expect("the derivation completes")
        .map(|derived| derived.into_parts())
}

/// The occurrence key of the node `operator` lowers to at `path` in
/// `clause`'s body (ADR-013 O-07).
fn occurrence(unit: &Unit, clause: &str, path: &[usize], operator: Operator) -> OccurrenceKey {
    let graph = unit.compiled.package.checker_record();
    let semantic = graph.semantic_graph();
    let fixture = FixtureContext::new();
    graph
        .occurrences(fixture.bounds(), fixture.storage())
        .expect("fixture occurrences fit their bounds")
        .find(|(key, _, location)| {
            matches!(&location.origin, filament_semantic_value::location::ExpressionOwner::StateClause {
                clause: name, ..
            } if name == clause)
                && location.path() == path
                && matches!(
                    semantic.node(copied_node(&key)).map(|node| node.body()),
                    Some(BodyTerm::Application(ApplicationTerm { operator: applied, .. }))
                        if *applied == operator
                )
        })
        .map(|(key, origin, _)| OccurrenceKey::new(key, origin))
        .unwrap_or_else(|| panic!("{clause} has a {operator:?} node at {path:?}"))
}

fn observation(snapshot: Snapshot) -> ObservationIdentity {
    ObservationIdentity {
        authority: "test".to_owned(),
        identity: snapshot.identity().to_owned(),
    }
}

fn integer(value: i64) -> Value {
    Value::Integer(fsl_replay_base::test_support::fixture_integer_value(i128::from(value)))
}

/// The record FR-265 states for `clause` over `snapshot`: the quantifier
/// at `quantifier`, the element at `index` of the collection literal at
/// `literal`, whose value path is rooted at that literal's occurrence and
/// ends in an index step for `index` (FR-265-AC-5), and no trace position.
fn built_record(
    unit: &Unit,
    clause: &str,
    quantifier: &[usize],
    literal: &[usize],
    element: Value,
    index: u64,
    snapshot: Snapshot,
) -> SeparatingWitnessRecord {
    SeparatingWitnessRecord {
        quantifier: Some(occurrence(unit, clause, quantifier, Operator::Quantify)),
        deciding_comparison: None,
        operands: None,
        decision_path: None,
        deciding_element: DecidingElement::Value(element),
        index: Some(index),
        value_path: RuntimeValuePath {
            observation: observation(snapshot),
            subject: ValuePathSubject::Built(occurrence(
                unit,
                clause,
                literal,
                Operator::Collection,
            )),
            steps: vec![ValuePathStep::Index(index)],
        },
        trace_position: None,
    }
}

/// `AllBelow`'s record over `high`: `forall` at the root, element 600 at
/// index 1 of the literal inside `ints(..)`.
fn all_below_record(unit: &Unit) -> SeparatingWitnessRecord {
    built_record(
        unit,
        "AllBelow",
        &[],
        &[0, 0],
        integer(600),
        1,
        Snapshot::High,
    )
}

fn decisive(
    basis: SettlementBasis,
    record: SeparatingWitnessRecord,
) -> Option<(SettlementBasis, Option<SeparatingWitnessRecord>)> {
    Some((basis, Some(record)))
}

fn closed() -> Option<(SettlementBasis, Option<SeparatingWitnessRecord>)> {
    Some((SettlementBasis::ClosedScope, None))
}

/// TC-740 step 1 (FR-265-AC-1): `AllBelow` over `high` derives
/// `decisive-counterexample` and the record naming the `forall`, 600 at
/// index 1 and the built literal; the equal element after the stop is never
/// visited (two `collection.visit` charges); over `low` it derives
/// `closed-scope` and no record.
#[trace("TC-740", "FR-265-AC-1")]
#[test]
fn tc_740_a_refuted_forall_derives_its_record_and_visits_nothing_after_the_stop() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_unit();
    assert_derived_fields(
        (derive(&unit, "AllBelow", Snapshot::High, "mid")).as_ref(),
        (decisive(
            SettlementBasis::DecisiveCounterexample,
            all_below_record(&unit),
        ))
        .as_ref(),
        &mut comparison_owner,
    );
    assert_derived_fields(
        (derive(&unit, "AllBelow", Snapshot::Low, "child")).as_ref(),
        (closed()).as_ref(),
        &mut comparison_owner,
    );
}

/// TC-740 step 2 (FR-265-AC-2): `exists` satisfied and `not forall` true
/// derive `decisive-witness` naming their quantifier; `exists` false
/// derives `closed-scope`; a stopped `forall` under `=` derives
/// `closed-scope`.
#[trace("TC-740", "FR-265-AC-2")]
#[test]
fn tc_740_a_satisfied_exists_or_negated_forall_derives_a_decisive_witness() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_unit();
    assert_derived_fields(
        (derive(&unit, "SomeAtLeast", Snapshot::High, "mid")).as_ref(),
        (decisive(
            SettlementBasis::DecisiveWitness,
            built_record(
                &unit,
                "SomeAtLeast",
                &[],
                &[0, 0],
                integer(600),
                1,
                Snapshot::High,
            ),
        ))
        .as_ref(),
        &mut comparison_owner,
    );
    assert_derived_fields(
        (derive(&unit, "NotAllBelow", Snapshot::High, "mid")).as_ref(),
        (decisive(
            SettlementBasis::DecisiveWitness,
            built_record(
                &unit,
                "NotAllBelow",
                &[0],
                &[0, 0, 0],
                integer(600),
                1,
                Snapshot::High,
            ),
        ))
        .as_ref(),
        &mut comparison_owner,
    );
    assert_derived_fields(
        (derive(&unit, "SomeAtLeast", Snapshot::Low, "child")).as_ref(),
        (closed()).as_ref(),
        &mut comparison_owner,
    );
    let (_, evaluation) = evaluate(&unit, "EqualsAll", Snapshot::High, "mid");
    let forall = unit.state_clause("EqualsAll");
    let NodeKind::Equality(_, _, left, _) = forall.body().root().kind() else {
        panic!("EqualsAll's body is an equality");
    };
    assert!(
        evaluation
            .stop(forall.body().root().at(*left).location())
            .is_some(),
        "its forall stopped"
    );
    let Some((SettlementBasis::DecisiveCounterexample, Some(equals))) =
        derive(&unit, "EqualsAll", Snapshot::High, "mid")
    else {
        panic!("EqualsAll over high ends at its root `=`: FR-265-AC-2");
    };
    assert_eq!(
        equals.deciding_comparison,
        Some(occurrence(&unit, "EqualsAll", &[], Operator::Binary))
    );
    let operands = equals.operands.as_ref().expect("comparison operands");
    assert!(fixture_value_equal(&operands[0], &Value::Boolean(false)));
    assert!(fixture_value_equal(&operands[1], &Value::Boolean(true)));
    assert!(equals.quantifier.is_none() && equals.index.is_none());
}

/// FR-265: a float ordering lowers to connectives the checker synthesized,
/// which record no decision; the decision path ends there with
/// `closed-scope`.
fn a_float_ordering_ends_the_path(clause: &str, truth: bool) {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_unit();
    let (_, evaluation) = evaluate(&unit, clause, Snapshot::High, "mid");
    let filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
        Value::Boolean(settled),
    )) = &evaluation.evaluation.outcome
    else {
        panic!("{clause} completes a Boolean");
    };
    assert_eq!(*settled, truth, "{clause}");
    if clause == "FloatAndOperand" {
        let graph = unit.compiled.package.checker_record();
        let body = graph.checked().state_clause(clause).unwrap().body().root();
        let NodeKind::Connective(Connective::And, ConnectiveOrigin::Authored, _, right) =
            body.kind()
        else {
            panic!(
                "FloatAndOperand begins with its authored `and`: {:?}",
                body.kind()
            );
        };
        assert_eq!(
            evaluation.decision(body.location()),
            Some(true),
            "the authored `and` records its true left operand and evaluates the right"
        );
        // The float ordering binds each nontrivial operand before reaching
        // its synthesized connective, so follow those checked `let` bodies.
        let mut cursor = *right;
        loop {
            let node = body.at(cursor);
            match node.kind() {
                NodeKind::Let { body: inner, .. } => cursor = *inner,
                NodeKind::Connective(Connective::And, ConnectiveOrigin::Synthesized, _, _) => {
                    assert_eq!(
                        evaluation.decision(node.location()),
                        None,
                        "the walked Float connective is synthesized and records no decision"
                    );
                    break;
                }
                kind => panic!(
                    "expected Float's operand binding or synthesized connective, got {kind:?}"
                ),
            }
        }
    }
    assert_derived_fields(
        (derive(&unit, clause, Snapshot::High, "mid")).as_ref(),
        (closed()).as_ref(),
        &mut comparison_owner,
    );
}

#[trace("TC-740", "FR-265-AC-3", "FR-265-AC-8")]
#[test]
fn tc_740_a_float_ordering_clause_ends_the_path_at_closed_scope() {
    a_float_ordering_ends_the_path("FloatOrder", true);
}

#[trace("TC-740", "FR-265-AC-3")]
#[test]
fn tc_740_a_float_ordering_under_not_ends_the_path_at_closed_scope() {
    a_float_ordering_ends_the_path("FloatNot", false);
}

#[trace("TC-740", "FR-265-AC-3")]
#[test]
fn tc_740_a_float_ordering_under_let_ends_the_path_at_closed_scope() {
    a_float_ordering_ends_the_path("FloatLet", true);
}

#[trace("TC-740", "FR-265-AC-3")]
#[test]
fn tc_740_a_float_ordering_as_a_walked_or_operand_ends_the_path_at_closed_scope() {
    a_float_ordering_ends_the_path("FloatOrOperand", true);
}

#[trace("TC-740", "FR-265-AC-3", "FR-265-AC-9")]
#[test]
fn tc_740_a_float_ordering_as_a_walked_and_operand_ends_the_path_at_closed_scope() {
    a_float_ordering_ends_the_path("FloatAndOperand", true);
}

#[trace("TC-740", "FR-265-AC-3")]
#[test]
fn tc_740_a_float_ordering_as_an_implies_consequent_ends_the_path_at_closed_scope() {
    a_float_ordering_ends_the_path("FloatImpliesOperand", true);
}

/// TC-740 step 3 (FR-265-AC-3): the decision path through `implies`, `let`
/// and `or`.
#[trace("TC-740", "FR-265-AC-3")]
#[test]
fn tc_740_the_decision_path_reaches_the_decisive_quantifier() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_unit();
    let Some((SettlementBasis::DecisiveCounterexample, Some(guarded))) =
        derive(&unit, "GuardedAll", Snapshot::High, "mid")
    else {
        panic!("GuardedAll over high with a parent is decisive");
    };
    let (reference_observations, _) = evaluate(&unit, "GuardedAll", Snapshot::High, "mid");
    assert!(records_equal(
        Some(&(guarded)),
        Some(
            &(built_record(
                &unit,
                "GuardedAll",
                &[1],
                &[1, 0, 0],
                Value::Reference(reference_observations.self_object),
                1,
                Snapshot::High
            ))
        ),
        &mut comparison_owner
    ));
    assert_derived_fields(
        (derive(&unit, "GuardedAll", Snapshot::High, "root")).as_ref(),
        (closed()).as_ref(),
        &mut comparison_owner,
    );
    assert_derived_fields(
        (derive(&unit, "LetAll", Snapshot::High, "mid")).as_ref(),
        (decisive(
            SettlementBasis::DecisiveCounterexample,
            built_record(
                &unit,
                "LetAll",
                &[1],
                &[1, 0, 0],
                integer(600),
                1,
                Snapshot::High,
            ),
        ))
        .as_ref(),
        &mut comparison_owner,
    );
    let Some((SettlementBasis::DecisiveCounterexample, Some(or_all))) =
        derive(&unit, "OrAll", Snapshot::High, "mid")
    else {
        panic!("OrAll over high ends at its right operand `=`: FR-265-AC-3");
    };
    let comparison = occurrence(&unit, "OrAll", &[1], Operator::Binary);
    assert_eq!(or_all.deciding_comparison.as_ref(), Some(&comparison));
    assert_eq!(
        or_all.decision_path,
        Some(vec![
            occurrence(&unit, "OrAll", &[], Operator::Binary),
            comparison
        ])
    );
    let operands = or_all.operands.as_ref().expect("comparison operands");
    assert!(fixture_value_equal(&operands[0], &integer(600)));
    assert!(fixture_value_equal(&operands[1], &integer(0)));
    assert!(or_all.quantifier.is_none());
}

/// TC-740 step 4 (FR-265-AC-4): the record names the outer `forall`, its
/// element 0 at index 0, and no inner occurrence.
#[trace("TC-740", "FR-265-AC-4")]
#[test]
fn tc_740_a_nested_forall_records_the_outer_occurrence() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_unit();
    assert_derived_fields(
        (derive(&unit, "NestedAll", Snapshot::High, "mid")).as_ref(),
        (decisive(
            SettlementBasis::DecisiveCounterexample,
            built_record(
                &unit,
                "NestedAll",
                &[],
                &[0, 0],
                integer(0),
                0,
                Snapshot::High,
            ),
        ))
        .as_ref(),
        &mut comparison_owner,
    );
}

/// TC-740 step 5 (FR-265-AC-5): a `filter` domain records the source
/// position (2, not the filtered position 1) and a `map` domain the mapped
/// value, each on the built literal's path.
#[trace("TC-740", "FR-265-AC-5")]
#[test]
fn tc_740_computed_domains_record_the_source_position() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_unit();
    assert_derived_fields(
        (derive(&unit, "FilteredAll", Snapshot::High, "mid")).as_ref(),
        (decisive(
            SettlementBasis::DecisiveCounterexample,
            built_record(
                &unit,
                "FilteredAll",
                &[],
                &[0, 0, 0],
                integer(600),
                2,
                Snapshot::High,
            ),
        ))
        .as_ref(),
        &mut comparison_owner,
    );
    assert_derived_fields(
        (derive(&unit, "MappedAll", Snapshot::High, "mid")).as_ref(),
        (decisive(
            SettlementBasis::DecisiveCounterexample,
            built_record(
                &unit,
                "MappedAll",
                &[],
                &[0, 0, 0],
                integer(601),
                1,
                Snapshot::High,
            ),
        ))
        .as_ref(),
        &mut comparison_owner,
    );
}

/// TC-740 step 6 (FR-265-AC-6): an empty filtered domain derives
/// `closed-scope`.
#[trace("TC-740", "FR-265-AC-6")]
#[test]
fn tc_740_empty_filtered_domain_derives_closed_scope() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_unit();
    assert_derived_fields(
        (derive(&unit, "NoneSelected", Snapshot::Low, "child")).as_ref(),
        (closed()).as_ref(),
        &mut comparison_owner,
    );
}

/// TC-741 step 1 (FR-266-AC-1): `run_clause` reports carry FR-265's basis
/// and record, and two runs give equal ones.
#[trace("TC-741", "FR-266-AC-1")]
#[test]
fn tc_741_clause_reports_carry_the_derived_basis_and_witness() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_unit();
    let refuted = run("AllBelow", Snapshot::High, "mid");
    assert_eq!(
        refuted.disposition.category(),
        filament_semantic_value::catalog::Category::Violation
    );
    assert_eq!(refuted.disposition.truth(), Some(false));
    assert_eq!(refuted.disposition.category().exit_code(), 10);
    assert_eq!(refuted.basis, SettlementBasis::DecisiveCounterexample);
    assert!(records_equal(
        (refuted.witness).as_ref(),
        (Some(all_below_record(&unit))).as_ref(),
        &mut comparison_owner
    ));

    let satisfied = run("SomeAtLeast", Snapshot::High, "mid");
    assert_eq!(satisfied.disposition.category().exit_code(), 0);
    assert_eq!(satisfied.basis, SettlementBasis::DecisiveWitness);
    assert!(records_equal(
        (satisfied.witness).as_ref(),
        (Some(built_record(
            &unit,
            "SomeAtLeast",
            &[],
            &[0, 0],
            integer(600),
            1,
            Snapshot::High
        )))
        .as_ref(),
        &mut comparison_owner
    ));

    let holds = run("AllBelow", Snapshot::Low, "child");
    assert_eq!(
        holds.disposition.category(),
        filament_semantic_value::catalog::Category::Success
    );
    assert_eq!(holds.basis, SettlementBasis::ClosedScope);
    assert!(records_equal(
        (holds.witness).as_ref(),
        (None).as_ref(),
        &mut comparison_owner
    ));

    let again = run("AllBelow", Snapshot::High, "mid");
    assert_eq!(again.basis, refuted.basis);
    assert!(records_equal(
        again.witness.as_ref(),
        refuted.witness.as_ref(),
        &mut comparison_owner
    ));
    assert_eq!(
        again.disposition.category().exit_code(),
        refuted.disposition.category().exit_code()
    );
}

/// A current snapshot of `config_history` holding `objects`, `complete`
/// as given, and its `ParentOrder` request with self `child`.
pub(super) fn parent_order_request(
    identity: &str,
    objects: Vec<serde_json::Value>,
    complete: bool,
) -> ClauseRunRequest {
    let (label, bytes) = document_ref_and_bytes(identity, |label| {
        json!({
            "format": "filament.state.snapshot/v1",
            "identity": document_identity_json(label),
            "observation": "current",
            "anchor": {"kind": "handler", "name": "validate"},
            "model": {
                "identity": CONFIG_VERSION_PACKAGE_IDENTITY,
            },
            "populations": [{
                "population": config_version_population_identity(),
                "complete": complete,
                "objects": objects,
            }],
        })
        .to_string()
        .into_bytes()
    });
    let selection = config_version_current_selection("ParentOrder", label.clone(), "child");
    let mut request = config_version_request(ClauseRunSelection::Clause(selection));
    request.snapshots.insert(label.clone(), bytes);
    request
}

fn basis_of(request: ClauseRunRequest) -> (SettlementBasis, bool) {
    let report = run_clause(request).expect("a well-formed request always reports");
    (report.basis, report.witness.is_some())
}

/// TC-741 step 2 (FR-266-AC-2): decisive `ParentOrder` corpus reports carry
/// their FR-265 comparison record, while unavailable reports carry none; a
/// `Function` selection carries `closed-scope` for its violation and
/// `unavailable` for an admission refusal.
#[trace("TC-741", "FR-266-AC-2")]
#[test]
fn tc_741_corpus_and_function_reports_carry_their_basis() {
    let mut comparison_owner = fixture_output_owner();
    let healthy = || vec![object("root", 1, None), object("child", 2, Some("root"))];
    let decisive_witness = (SettlementBasis::DecisiveWitness, true);
    let decisive_counterexample = (SettlementBasis::DecisiveCounterexample, true);
    let unavailable = (SettlementBasis::Unavailable, false);
    let unit = config_version_unit();
    let implication = occurrence(&unit, "ParentOrder", &[], Operator::Binary);
    let comparison = occurrence(&unit, "ParentOrder", &[1], Operator::Binary);
    let version_comparison = occurrence(&unit, "VersionUnchanged", &[], Operator::Binary);
    let assert_parent_order_record =
        |request: ClauseRunRequest, basis, parent_version, child_version| {
            let report = run_clause(request).expect("a well-formed request always reports");
            assert_eq!(report.basis, basis);
            let record = report
                .witness
                .expect("the decisive report has a witness record");
            assert_eq!(record.deciding_comparison.as_ref(), Some(&comparison));
            let operands = record.operands.as_ref().expect("comparison operands");
            assert!(fixture_value_equal(&operands[0], &integer(parent_version)));
            assert!(fixture_value_equal(&operands[1], &integer(child_version)));
            assert_eq!(
                record.decision_path,
                Some(vec![
                    occurrence(&unit, "ParentOrder", &[], Operator::Binary),
                    occurrence(&unit, "ParentOrder", &[1], Operator::Binary),
                ])
            );
        };
    assert_parent_order_record(
        parent_order_request("healthy-parent", healthy(), true),
        decisive_witness.0,
        1,
        2,
    );
    assert_parent_order_record(
        parent_order_request(
            "violating-parent",
            vec![object("root", 3, None), object("child", 2, Some("root"))],
            true,
        ),
        decisive_counterexample.0,
        3,
        2,
    );
    let absent_parent = || {
        let (label, bytes) = document_ref_and_bytes("absent-parent", |label| {
            json!({
                "format": "filament.state.snapshot/v1",
                "identity": document_identity_json(label),
                "observation": "current",
                "anchor": {"kind": "handler", "name": "validate"},
                "model": {"identity": CONFIG_VERSION_PACKAGE_IDENTITY},
                "populations": [{
                    "population": config_version_population_identity(),
                    "complete": true,
                    "objects": [object("root", 1, None)],
                }],
            })
            .to_string()
            .into_bytes()
        });
        let selection = config_version_current_selection("ParentOrder", label.clone(), "root");
        let mut request = config_version_request(ClauseRunSelection::Clause(selection));
        request.snapshots.insert(label, bytes);
        request
    };
    let absent_parent_report = run_clause(absent_parent()).expect("absent-parent reports");
    assert_eq!(
        absent_parent_report.disposition.truth(),
        Some(true),
        "the absent-parent implication must complete true"
    );
    assert_eq!(absent_parent_report.basis, SettlementBasis::ClosedScope);
    assert!(records_equal(
        (absent_parent_report.witness).as_ref(),
        (None).as_ref(),
        &mut comparison_owner
    ));
    let assert_version_unchanged_record =
        |report: crate::spine::clause::ClauseRunReport, basis, truth, post_version, pre_version| {
            assert_eq!(report.basis, basis);
            assert_eq!(report.disposition.truth(), Some(truth));
            let record = report
                .witness
                .expect("the decisive report has a witness record");
            assert_eq!(record.deciding_comparison.as_ref(), Some(&version_comparison));
            let operands = record.operands.as_ref().expect("comparison operands");
            assert!(fixture_value_equal(&operands[0], &integer(post_version)));
            assert!(fixture_value_equal(&operands[1], &integer(pre_version)));
            assert_eq!(
                record.decision_path,
                Some(vec![occurrence(
                    &unit,
                    "VersionUnchanged",
                    &[],
                    Operator::Binary
                )])
            );
        };
    assert_version_unchanged_record(
        run_config_version_invocation_report(
            config_version_request,
            "VersionUnchanged",
            InvocationVersions::root_unchanged(1, 2, 3),
            "child",
        ),
        decisive_counterexample.0,
        false,
        3,
        2,
    );
    assert_version_unchanged_record(
        run_config_version_invocation_report(
            config_version_request,
            "VersionUnchanged",
            InvocationVersions::root_unchanged(1, 2, 2),
            "child",
        ),
        decisive_witness.0,
        true,
        2,
        2,
    );

    let mut missing_model = parent_order_request("healthy-parent", healthy(), true);
    missing_model.packages = fsl_semantics::model::intake::ModelPackageInput::new();
    assert_eq!(basis_of(missing_model), unavailable);
    assert_eq!(
        basis_of(parent_order_request(
            "dangling-parent",
            vec![object("child", 2, Some("ghost"))],
            true
        )),
        unavailable
    );
    assert_eq!(
        basis_of(parent_order_request(
            "incomplete-population",
            healthy(),
            false
        )),
        unavailable
    );
    let same_identity = |b: &str| {
        config_version_function_request(
            "sameIdentity",
            vec![
                ClauseArgument {
                    parameter: "a".to_owned(),
                    value: config_version_reference("root"),
                },
                ClauseArgument {
                    parameter: "b".to_owned(),
                    value: config_version_reference(b),
                },
            ],
        )
    };
    let violation = run_clause(same_identity("child")).unwrap();
    assert_eq!(
        violation.disposition.category(),
        filament_semantic_value::catalog::Category::Violation
    );
    assert_eq!(
        (violation.basis, violation.witness.is_some()),
        (SettlementBasis::ClosedScope, false)
    );
    let ghost = run_clause(same_identity("ghost")).unwrap();
    assert_eq!(ghost.disposition.stage(), ClauseRunStage::Admit);
    assert_eq!((ghost.basis, ghost.witness.is_some()), unavailable);
}

/// TC-741 / FR-266-AC-2: the parent implication reports its exact truth and
/// witness path when it is the second invariant in a minimal checked unit.
#[trace("TC-741", "FR-266-AC-2")]
#[test]
fn parent_implication_witness_is_independent_of_the_fixture_runner() {
    let mut comparison_owner = fixture_output_owner();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {CONFIG_VERSION_PACKAGE_IDENTITY:?};\n\
         invariant ParentPrecedes using v on Config::ConfigVersion at current {{ \
         present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber }}\n\
         invariant Case using v on Config::ConfigVersion at current {{ \
         present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber }}\n"
    );
    let domain = config_version_domain_document();
    let unit = unit_for(source.clone(), domain);
    let implication = occurrence(&unit, "Case", &[], Operator::Binary);
    let comparison = occurrence(&unit, "Case", &[1], Operator::Binary);

    let run = |identity: &str, objects: Vec<serde_json::Value>, self_key: &str| {
        let (label, bytes) = document_ref_and_bytes(identity, |label| {
            json!({
                "format": "filament.state.snapshot/v1",
                "identity": document_identity_json(label),
                "observation": "current",
                "anchor": {"kind": "handler", "name": "validate"},
                "model": {"identity": CONFIG_VERSION_PACKAGE_IDENTITY},
                "populations": [{
                    "population": config_version_population_identity(),
                    "complete": true,
                    "objects": objects,
                }],
            })
            .to_string()
            .into_bytes()
        });
        let selection = config_version_current_selection("Case", label.clone(), self_key);
        let fixture = FixtureContext::new();
        let packages = fsl_model_intake::package_input(
            [unit.domain_document.as_slice()],
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the ConfigVersion model is admitted");
        let mut request = config_version_request_for(
            source.clone(),
            packages,
            "parent-implication-witness.native",
            ClauseRunSelection::Clause(selection),
        );
        request.snapshots.insert(label, bytes);
        run_clause(request).expect("a well-formed parent implication reports")
    };

    let absent = run(
        "absent-parent-implication",
        vec![object("root", 1, None)],
        "root",
    );
    assert_eq!(
        absent.disposition.truth(),
        Some(true),
        "{:?}",
        absent.disposition
    );
    assert_eq!(absent.basis, SettlementBasis::ClosedScope);
    assert!(records_equal(
        (absent.witness).as_ref(),
        (None).as_ref(),
        &mut comparison_owner
    ));

    let violation = run(
        "present-parent-violation",
        vec![object("self", 2, Some("other")), object("other", 3, None)],
        "self",
    );
    assert_eq!(violation.disposition.truth(), Some(false));
    assert_eq!(violation.basis, SettlementBasis::DecisiveCounterexample);
    let witness = violation
        .witness
        .expect("the violating comparison has a witness");
    assert_eq!(witness.decision_path, Some(vec![implication, comparison]));
    let operands = witness.operands.as_ref().expect("comparison operands");
    assert!(fixture_value_equal(&operands[0], &integer(3)));
    assert!(fixture_value_equal(&operands[1], &integer(2)));
}

/// TC-741 step 3 (FR-266-AC-3): a `Frame` violation carries `closed-scope`
/// and its FR-115 witness unchanged; an `evaluate` internal failure carries
/// `unavailable`.
#[trace("TC-741", "FR-266-AC-3")]
#[test]
fn tc_741_frame_and_internal_failure_reports_carry_their_basis() {
    let mut comparison_owner = fixture_output_owner();
    let input = super::frame::frame_input(
        config_version_request,
        "attemptUpdate",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 2, None)],
        |_| {},
    );
    let report = super::frame::run(input);
    let ClauseDisposition::FrameViolation(witness) = &report.disposition else {
        panic!("expected FrameViolation, got {:?}", report.disposition);
    };
    assert_eq!(witness.cause, "unauthorized-change");
    assert_eq!(report.basis, SettlementBasis::ClosedScope);
    assert!(records_equal(
        (report.witness).as_ref(),
        (None).as_ref(),
        &mut comparison_owner
    ));
    assert_eq!(
        super::super::undecided_basis(&ClauseDisposition::EvaluateFault(
            filament_semantic_value::catalog::InternalFault::new(
                "S6a",
                "checked-program-invariant"
            )
        )),
        SettlementBasis::Unavailable
    );
}

/// The `witness` unit's FR-122 envelope for `clause` over `snapshot`, self
/// `self_key`, carrying `witness`, on `source`'s arm, and its request.
fn replay_case(
    unit: &Unit,
    clause: &str,
    snapshot: Snapshot,
    self_key: &str,
    witness: Option<SeparatingWitnessRecord>,
    source: ReplaySource,
) -> (
    fsl_replay_certificate_check::request::decoder::ReplayRequestWire,
    Result<WitnessEnvelope<StateClauseCounterexample>, fsl_replay_base::witness::WitnessRefusal>,
) {
    let (label, bytes) = snapshot.document();
    replay_case_with_observation(
        unit,
        clause,
        config_version_current_selection(clause, label.clone(), self_key).input,
        &[(label, bytes)],
        witness,
        source,
    )
}

fn replay_case_with_observation(
    unit: &Unit,
    clause: &str,
    observation: ClauseSelectionInput,
    documents: &[(DocumentRef, Vec<u8>)],
    witness: Option<SeparatingWitnessRecord>,
    source: ReplaySource,
) -> (
    fsl_replay_certificate_check::request::decoder::ReplayRequestWire,
    Result<WitnessEnvelope<StateClauseCounterexample>, fsl_replay_base::witness::WitnessRefusal>,
) {
    let fixture = FixtureContext::new();
    let target = fsl_replay_base::target::ReplayTarget::state_clause(
        fsl_foundation::QualifiedName::unqualified(clause, fixture.bounds(), fixture.storage())
            .expect("the clause name is a bounded identifier"),
    );
    let wire = super::frame_replay::request_from_package(
        unit.compiled.emitted.bytes(),
        &unit.bytes,
        &unit.domain_document,
        documents,
        target.clone(),
    );
    let declaration = unit.state_clause(clause);
    let node = copied_node(declaration.identity());
    let payload = StateClauseCounterexample {
        observation,
        witness,
    };
    let envelope = WitnessEnvelope::reconstruct(
        packet(
            &unit.bytes,
            source,
            copied_node(&node),
            OccurrenceKey::new(node, copied_origin(declaration.claim())),
            payload,
            target,
        ),
        fsl_replay_base::bounds::ReplayLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    );
    (wire, envelope)
}

fn replay_with(
    unit: &Unit,
    clause: &str,
    witness: Option<SeparatingWitnessRecord>,
    source: ReplaySource,
) -> Result<StateClauseReplayResult, ReplayRefusal> {
    let (wire, envelope) = replay_case(unit, clause, Snapshot::High, "mid", witness, source);
    replay_state_clause(
        wire,
        &envelope.expect("the envelope reconstructs"),
        fsl_replay_base::bounds::ReplayLimits::default(),
    )
}

/// FR-269-AC-6/9: the public entry returns the clause run's canonical record
/// without reading the payload record, and replay settles an absent comparison
/// record by checking the derived record itself.
#[trace("TC-3121", "FR-269-AC-6", "FR-269-AC-9")]
#[test]
fn tc_3121_public_derivation_matches_clause_run_and_replay_records() {
    let mut comparison_owner = fixture_output_owner();
    let unit = tc_3121_unit();
    let (wire, envelope) = replay_case(
        &unit,
        "MatchesParent",
        Snapshot::High,
        "mid",
        None,
        witness_source(),
    );
    let envelope = envelope.expect("the envelope reconstructs");
    let derive = || {
        derive_state_clause_witness(
            wire.fixture_copy(),
            &envelope,
            fsl_replay_base::bounds::ReplayLimits::default(),
        )
        .expect("the public derivation completes")
        .expect("MatchesParent has a decisive comparison")
    };
    let record = derive();
    let repeated = derive();
    assert!(records_equal(
        Some(&record),
        Some(&repeated),
        &mut comparison_owner
    ));

    let report = tc_3121_run("MatchesParent", Snapshot::High, "mid");
    let native_record = report
        .witness
        .as_ref()
        .expect("the clause run carries its decisive comparison");
    assert!(records_equal(
        Some(&record),
        Some(native_record),
        &mut comparison_owner
    ));
    let native_bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let native: serde_json::Value = serde_json::from_slice(&native_bytes).unwrap();
    let wire_limits = fsl_foundation::identity_text::WireLimits::new(
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    );
    let encoded = |record: &SeparatingWitnessRecord| {
        let wire =
            fsl_replay_base::result::wire::witness_record::RecordWire::of(record, &wire_limits)
                .unwrap();
        let value = serde_json::to_value(wire).unwrap();
        filament_canonical::to_vec(&value, filament_canonical::Limits::new(u64::MAX)).unwrap()
    };
    let native_witness = filament_canonical::to_vec(
        &native["witness"],
        filament_canonical::Limits::new(u64::MAX),
    )
    .unwrap();
    assert_eq!(encoded(&record), native_witness);
    assert_eq!(encoded(&record), encoded(&repeated));

    let (all_wire, all_envelope) = replay_case(
        &unit,
        "AllBelow",
        Snapshot::High,
        "mid",
        None,
        witness_source(),
    );
    let all_envelope = all_envelope.expect("the AllBelow envelope reconstructs");
    let all_record = derive_state_clause_witness(
        all_wire.fixture_copy(),
        &all_envelope,
        fsl_replay_base::bounds::ReplayLimits::default(),
    )
    .expect("the public AllBelow derivation completes")
    .expect("AllBelow has a decisive quantifier record");
    let all_report = tc_3121_run("AllBelow", Snapshot::High, "mid");
    assert!(records_equal(
        all_report.witness.as_ref(),
        Some(&all_record),
        &mut comparison_owner
    ));
    let (all_replay_wire, all_replay_envelope) = replay_case(
        &unit,
        "AllBelow",
        Snapshot::High,
        "mid",
        Some(all_record.fixture_copy()),
        witness_source(),
    );
    let all_replay = replay_state_clause(
        all_replay_wire,
        &all_replay_envelope.expect("the quantifier-record envelope reconstructs"),
        fsl_replay_base::bounds::ReplayLimits::default(),
    )
    .unwrap();
    assert!(records_equal(
        witness_arm(&all_replay).record(),
        Some(&all_record),
        &mut comparison_owner
    ));

    let version_unit = tc_3121_version_unit();
    let (version_wire, version_envelope, _) = version_advances_replay_case(
        &version_unit,
        0,
        Some(2),
        0,
        Some(4),
        "child",
        true,
        None,
        witness_source(),
    );
    let version_envelope = version_envelope.expect("the VersionAdvances envelope reconstructs");
    let version_derive = || {
        derive_state_clause_witness(
            version_wire.fixture_copy(),
            &version_envelope,
            fsl_replay_base::bounds::ReplayLimits::default(),
        )
        .expect("the VersionAdvances derivation completes")
        .expect("the changed version has a comparison record")
    };
    let version_record = version_derive();
    let version_repeat = version_derive();
    assert!(records_equal(
        Some(&(version_record)),
        Some(&(version_repeat)),
        &mut comparison_owner
    ));
    // FR-266-AC-2: the first `=`'s operands, `child`'s converted post-call
    // 4 then its pre-call 2 plus one, under the `and` and the first
    // `implies`.
    let version_equality = occurrence(&version_unit, "VersionAdvances", &[0, 1], Operator::Binary);
    assert_eq!(
        version_record.deciding_comparison.as_ref(),
        Some(&version_equality)
    );
    let version_operands = version_record
        .operands
        .as_ref()
        .expect("comparison operands");
    assert!(fixture_value_equal(&version_operands[0], &integer(4)));
    assert!(fixture_value_equal(&version_operands[1], &integer(3)));
    assert_eq!(
        version_record.decision_path,
        Some(vec![
            occurrence(&version_unit, "VersionAdvances", &[], Operator::Binary),
            occurrence(&version_unit, "VersionAdvances", &[0], Operator::Binary),
            version_equality,
        ])
    );
    let version_report = version_advances_clause_report(0, Some(2), 0, Some(4), "child", true);
    assert!(records_equal(
        version_report.witness.as_ref(),
        Some(&version_record),
        &mut comparison_owner
    ));
    let version_bytes = fsl_replay_spine::spine::write_clause_run_result(&version_report).unwrap();
    let version_native: serde_json::Value = serde_json::from_slice(&version_bytes).unwrap();
    let version_native_witness = filament_canonical::to_vec(
        &version_native["witness"],
        filament_canonical::Limits::new(u64::MAX),
    )
    .unwrap();
    assert_eq!(encoded(&version_record), version_native_witness);
    let version_replay = replay_state_clause(
        version_wire,
        &version_envelope,
        fsl_replay_base::bounds::ReplayLimits::default(),
    )
    .unwrap();
    assert!(records_equal(
        witness_arm(&version_replay).record(),
        Some(&version_record),
        &mut comparison_owner
    ));
    // FR-269-AC-9: the no-record envelope settles the agreement.
    assert_eq!(
        witness_arm(&version_replay).settlement(),
        WitnessSettlement::ReproducedWithEvaluatedWitness
    );
    assert_eq!(
        encoded(witness_arm(&version_replay).record().unwrap()),
        version_native_witness
    );

    let mut different = record.fixture_copy();
    different.operands = Some([integer(600), integer(1)]);
    let (different_wire, different_envelope) = replay_case(
        &unit,
        "MatchesParent",
        Snapshot::High,
        "mid",
        Some(different),
        witness_source(),
    );
    let derived_from_different = derive_state_clause_witness(
        different_wire,
        &different_envelope.expect("the different-record envelope reconstructs"),
        fsl_replay_base::bounds::ReplayLimits::default(),
    )
    .expect("the public entry ignores the payload witness")
    .expect("MatchesParent has a decisive comparison");
    assert!(records_equal(
        Some(&derived_from_different),
        Some(&record),
        &mut comparison_owner
    ));

    let replay = replay_state_clause(
        wire.fixture_copy(),
        &envelope,
        fsl_replay_base::bounds::ReplayLimits::default(),
    )
    .unwrap();
    let replay_record = witness_arm(&replay)
        .record()
        .expect("the absent comparison record settles with the derived record");
    assert!(records_equal(
        Some(replay_record),
        Some(&record),
        &mut comparison_owner
    ));
    assert_eq!(encoded(replay_record), native_witness);

    let (input_wire, input_envelope) = replay_case(
        &unit,
        "MatchesParent",
        Snapshot::High,
        "mid",
        None,
        input_source(),
    );
    let input_envelope = input_envelope.expect("the input envelope reconstructs");
    let input_replay = replay_state_clause(
        input_wire,
        &input_envelope,
        fsl_replay_base::bounds::ReplayLimits::default(),
    )
    .unwrap();
    let ReplayResult::Input(input) = input_replay.result() else {
        panic!("the input arm stays an input result");
    };
    assert_eq!(
        input.settlement(),
        InputSettlement::ReproducedWithoutWitness
    );

    let fixture = FixtureContext::new();
    let context = fsl_replay_spine::route::route_ctx(fixture.bounds(), Default::default());
    let check = settle_separation(
        unmet(SeparationStep::Element),
        None,
        &record,
        &context,
        &mut comparison_owner,
    )
    .expect("separation has funded output");
    assert_witness_check(
        Some(&check),
        Some(&fsl_replay_base::result::WitnessCheck::Disagrees {
            given: None,
            derived: Some(Box::new(record)),
            failure: WitnessFailure::Separation {
                step: SeparationStep::Element,
                reason: SeparationReason::Unmet,
            },
        }),
        &mut comparison_owner,
    );
}

/// FR-269-AC-7: a clause that holds is a typed NotRefuted refusal.
#[trace("TC-3121", "FR-269-AC-7")]
#[test]
fn tc_3121_public_derivation_refusals_keep_catalog_metadata() {
    let unit = tc_3121_unit();
    let (wire, envelope) = replay_case(
        &unit,
        "AtLeastParent",
        Snapshot::High,
        "mid",
        None,
        witness_source(),
    );
    let envelope = envelope.expect("the envelope reconstructs");
    let derive_not_refuted = || {
        derive_state_clause_witness(
            wire.fixture_copy(),
            &envelope,
            fsl_replay_base::bounds::ReplayLimits::default(),
        )
        .expect_err("AtLeastParent holds over the high snapshot")
    };
    let refusal = derive_not_refuted();
    let repeated_refusal = derive_not_refuted();
    assert_eq!(
        refusal.code(),
        fsl_foundation::diagnostic::Code::InvalidRuntimeInput.as_str()
    );
    assert_eq!(refusal.cause(), Some("invalid-value"));
    assert_eq!(
        refusal.pointer().as_deref(),
        Some("/family_payload/observation")
    );
    assert_eq!(refusal.to_string(), repeated_refusal.to_string());

    let undefined_unit = tc_3121_undefined_unit();
    let (wire, envelope) = replay_case(
        &undefined_unit,
        "UndefinedDomain",
        Snapshot::High,
        "mid",
        None,
        witness_source(),
    );
    let envelope = envelope.expect("the undefined-domain envelope reconstructs");
    let derive_undefined = || {
        derive_state_clause_witness(
            wire.fixture_copy(),
            &envelope,
            fsl_replay_base::bounds::ReplayLimits::default(),
        )
        .expect_err("u(x) evaluates undefined under Kernel")
    };
    let first = derive_undefined();
    let second = derive_undefined();
    assert_eq!(
        first.code(),
        fsl_foundation::diagnostic::Code::UndefinedExpression.as_str()
    );
    assert_eq!(first.cause(), Some("division-by-zero"));
    assert_eq!(
        first.pointer().as_deref(),
        Some("/family_payload/observation")
    );
    let crate::spine::clause::DerivationRefusal::Undefined {
        expression,
        cause,
        detail,
    } = &first
    else {
        panic!("expected the public undefined refusal, got {first:?}");
    };
    // TC-3121 row 5: the clause's domain call that ended undefined, not the
    // `mod` inside `u`, with the body's cause.
    assert!(matches!(
        &expression.origin,
        filament_semantic_value::location::ExpressionOwner::StateClause { clause, .. }
            if clause == "UndefinedDomain"
    ));
    assert!(!expression.path().is_empty(), "{expression:?}");
    let region = undefined_unit
        .compiled
        .package
        .checker_record()
        .region(expression)
        .expect("the clause's call has a source region");
    let start = usize::try_from(region.start()).unwrap();
    let end = usize::try_from(region.end()).unwrap();
    assert_eq!(
        std::str::from_utf8(&undefined_unit.bytes[start..end]).unwrap(),
        "u(self.versionNumber)"
    );
    assert_eq!(*cause, "division-by-zero");
    assert_eq!(*detail, None);
    let crate::spine::clause::DerivationRefusal::Undefined {
        expression: repeated_expression,
        cause: repeated_cause,
        detail: repeated_detail,
    } = second
    else {
        panic!("repeated call changed refusal: {second:?}");
    };
    assert_eq!(&repeated_expression, expression);
    assert_eq!(repeated_cause, *cause);
    assert_eq!(repeated_detail, *detail);

    let (wire, envelope) = replay_case(
        &unit,
        "MatchesParent",
        Snapshot::High,
        "mid",
        None,
        witness_source(),
    );
    let fixture = FixtureContext::new();
    let clause = unit.state_clause("MatchesParent");
    let node = copied_node(clause.identity());
    let target = fsl_replay_base::target::ReplayTarget::state_clause(
        fsl_foundation::QualifiedName::unqualified(
            "MatchesParent",
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the clause name is admitted"),
    );
    let mut stale_packet = packet(
        &unit.bytes,
        witness_source(),
        copied_node(&node),
        OccurrenceKey::new(node, copied_origin(clause.claim())),
        StateClauseCounterexample {
            observation: {
                let (label, _) = Snapshot::High.document();
                config_version_current_selection("MatchesParent", label, "mid").input
            },
            witness: None,
        },
        target,
    );
    stale_packet.clause_node = Some(copied_node(
        unit.compiled
            .package
            .checked()
            .state_clause("AllBelow")
            .expect("AllBelow is in the recompiled package")
            .identity(),
    ));
    let stale_envelope = WitnessEnvelope::reconstruct(
        stale_packet,
        fsl_replay_base::bounds::ReplayLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the stale-node envelope is structurally complete");
    let stale_refusal = || {
        derive_state_clause_witness(
            wire.fixture_copy(),
            &stale_envelope,
            fsl_replay_base::bounds::ReplayLimits::default(),
        )
        .expect_err("AllBelow's node cannot identify MatchesParent")
    };
    let first_stale = stale_refusal();
    let second_stale = stale_refusal();
    assert!(matches!(
        first_stale,
        crate::spine::clause::DerivationRefusal::Replay(ReplayRefusal::ClauseIdentity(_))
    ));
    assert_eq!(
        first_stale.code(),
        fsl_foundation::diagnostic::Code::StaleDependency.as_str()
    );
    assert_eq!(first_stale.cause(), Some("content-mismatch"));
    assert_eq!(first_stale.to_string(), second_stale.to_string());
}

/// FR-269-AC-7: evaluation refusals and a search stop retain their
/// catalog codes, causes and observation pointer at the public entry.
#[trace("TC-3121", "FR-269-AC-7")]
#[test]
fn tc_3121_public_derivation_refused_and_exhausted_cases_keep_metadata() {
    let unit = tc_3121_unit();
    let (wire, envelope) = replay_case(
        &unit,
        "RefusedDomain",
        Snapshot::High,
        "mid",
        None,
        witness_source(),
    );
    let envelope = envelope.expect("the refusal envelope reconstructs");
    let derive_refused = || {
        derive_state_clause_witness(
            wire.fixture_copy(),
            &envelope,
            fsl_replay_base::bounds::ReplayLimits::default(),
        )
        .expect_err("the RefusedDomain expression refuses during evaluation")
    };
    let refused = derive_refused();
    let repeated_refused = derive_refused();
    assert!(matches!(
        refused,
        crate::spine::clause::DerivationRefusal::Refused(_)
    ));
    assert_eq!(refused.code(), "integer_out_of_domain", "{refused:?}");
    assert_eq!(refused.cause(), Some("outside-domain"), "{refused:?}");
    assert_eq!(
        refused.pointer().as_deref(),
        Some("/family_payload/observation")
    );
    assert_eq!(refused.to_string(), repeated_refused.to_string());

    let (mut wire, envelope) = replay_case(
        &unit,
        "MatchesParent",
        Snapshot::High,
        "mid",
        None,
        witness_source(),
    );
    let admitting_bits = wire.value_limits.integer_bits;
    wire.value_limits.integer_bits = 0;
    let envelope = envelope.expect("the exhausted envelope reconstructs");
    let derive_exhausted = || {
        derive_state_clause_witness(
            wire.fixture_copy(),
            &envelope,
            fsl_replay_base::bounds::ReplayLimits::default(),
        )
        .expect_err("the value bound stops the derivation")
    };
    let exhausted = derive_exhausted();
    let repeated_exhausted = derive_exhausted();
    let crate::spine::clause::DerivationRefusal::Replay(ReplayRefusal::Stopped(stop)) =
        &exhausted
    else {
        panic!("expected a bounded stop, got {exhausted:?}");
    };
    assert_eq!(
        stop.cause,
        fsl_foundation::stop_record::StopCause::ValueLimit
    );
    assert_eq!(stop.setting.as_deref(), Some("value.integer_bits"));
    assert_eq!(stop.bound, Some(0));
    assert_eq!(
        stop.needed
            .as_ref()
            .map(|needed| (needed.amount, needed.unit)),
        Some((
            filament_exact::Needed::Exact(1),
            fsl_foundation::stop_record::StopUnit::Bits
        ))
    );
    assert_eq!(exhausted.to_string(), repeated_exhausted.to_string());

    wire.value_limits.integer_bits = admitting_bits;
    assert!(
        derive_state_clause_witness(
            wire,
            &envelope,
            fsl_replay_base::bounds::ReplayLimits::default()
        )
        .is_ok(),
        "the request's own value limits complete this clause"
    );
}

/// FR-269-AC-8: a post-state range violation wins over either Boolean
/// disposition of VersionAdvances.
#[trace("TC-3121", "FR-269-AC-8")]
#[test]
fn tc_3121_public_derivation_range_violations_win_first() {
    let unit = tc_3121_version_unit();
    for (root_pre, child_pre, root_post, child_post, self_key, result, object, observed) in [
        (0, Some(0), 0, Some(-1), "child", true, "child", -1),
        (1000, Some(2), 1001, Some(2), "child", false, "root", 1001),
    ] {
        let (wire, envelope, _) = version_advances_replay_case(
            &unit,
            root_pre,
            child_pre,
            root_post,
            child_post,
            self_key,
            result,
            None,
            witness_source(),
        );
        let refusal = derive_state_clause_witness(
            wire,
            &envelope.expect("the range-violation envelope reconstructs"),
            fsl_replay_base::bounds::ReplayLimits::default(),
        )
        .expect_err("an out-of-range post state refuses before the clause outcome");
        assert_eq!(
            refusal.code(),
            fsl_foundation::diagnostic::Code::InvalidRuntimeInput.as_str()
        );
        assert_eq!(refusal.cause(), Some("invalid-value"));
        assert_eq!(
            refusal.pointer().as_deref(),
            Some("/family_payload/observation")
        );
        let crate::spine::clause::DerivationRefusal::RangeViolation(violations) = refusal else {
            panic!("expected RangeViolation, got {refusal:?}");
        };
        assert_eq!(violations.len(), 1);
        assert_eq!(violations[0].object.object().to_string(), object);
        assert_eq!(violations[0].field.name, "versionNumber");
        assert_eq!(
            violations[0].observed.as_ref().fixture_to_string(),
            observed.to_string()
        );
    }
}

/// FR-269-AC-6/9: the no-parent case has a false, closed-scope basis and
/// therefore returns `Ok(None)`.
#[trace("TC-3121", "FR-269-AC-6", "FR-269-AC-9")]
#[test]
fn tc_3121_no_parent_closed_scope_returns_none() {
    let unit = tc_3121_no_parent_unit();
    let (wire, envelope) = replay_case(
        &unit,
        "NoParent",
        Snapshot::High,
        "mid",
        None,
        witness_source(),
    );
    let envelope = envelope.expect("the no-parent envelope reconstructs");
    let result = derive_state_clause_witness(
        wire.fixture_copy(),
        &envelope,
        fsl_replay_base::bounds::ReplayLimits::default(),
    );
    assert!(result.unwrap().is_none());

    let (label, bytes) = Snapshot::High.document();
    let domain_document = config_version_domain_document();
    let fixture = FixtureContext::new();
    let packages = fsl_model_intake::package_input(
        [domain_document.as_slice()],
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    let mut run_request = config_version_request_for(
        String::from_utf8(unit.bytes.clone()).expect("the fixture is UTF-8"),
        packages,
        "tc-3121-no-parent.native",
        ClauseRunSelection::Clause(config_version_current_selection(
            "NoParent",
            label.clone(),
            "mid",
        )),
    );
    run_request.snapshots.insert(label, bytes);
    let report = run_clause(run_request).expect("the no-parent clause run reports");
    assert!(report.witness.is_none(), "NoParent writes no witness");

    let replay = replay_state_clause(
        wire,
        &envelope,
        fsl_replay_base::bounds::ReplayLimits::default(),
    )
    .unwrap();
    let arm = witness_arm(&replay);
    assert_eq!(
        arm.settlement(),
        WitnessSettlement::ReproducedWithEvaluatedWitness
    );
    assert!(arm.record().is_none());
}

fn input_source() -> ReplaySource {
    ReplaySource::Input(Vec::new())
}

fn witness_arm(result: &StateClauseReplayResult) -> &fsl_replay_base::result::WitnessArmResult {
    match result.result() {
        ReplayResult::Witness(arm) => arm,
        ReplayResult::Input(arm) => panic!("expected the witness arm, got {arm:?}"),
        ReplayResult::ObservedTemporal(arm) => panic!("expected the witness arm, got {arm:?}"),
        ReplayResult::ModelGraph(arm) => panic!("expected the witness arm, got {arm:?}"),
        ReplayResult::ProtocolAnalysis(_) => panic!("a protocol analysis arm"),
        ReplayResult::Hybrid(_) => panic!("a hybrid arm"),
    }
}

/// TC-743 step 1 (FR-268-AC-1): an envelope carrying the producer's record
/// reproduces with that record on the `Witness` arm and without witness on
/// the `Input` arm; nested and filtered domains reproduce too.
#[trace("TC-743", "FR-268-AC-1")]
#[test]
fn tc_743_a_matching_record_that_separates_reproduces() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_replay_unit(&["AllBelow", "NestedAll", "FilteredAll"]);
    let record = all_below_record(&unit);
    let result = replay_with(
        &unit,
        "AllBelow",
        Some(record.fixture_copy()),
        witness_source(),
    )
    .unwrap();
    let arm = witness_arm(&result);
    assert_eq!(
        arm.settlement(),
        WitnessSettlement::ReproducedWithEvaluatedWitness
    );
    assert!(records_equal(
        arm.record(),
        Some(&record),
        &mut comparison_owner
    ));

    let input_replay = replay_with(&unit, "AllBelow", Some(record), input_source()).unwrap();
    let ReplayResult::Input(input) = input_replay.result() else {
        panic!("an Input-sourced envelope settles on the Input arm");
    };
    assert_eq!(
        input.settlement(),
        InputSettlement::ReproducedWithoutWitness
    );

    for (clause, record) in [
        (
            "NestedAll",
            built_record(
                &unit,
                "NestedAll",
                &[],
                &[0, 0],
                integer(0),
                0,
                Snapshot::High,
            ),
        ),
        (
            "FilteredAll",
            built_record(
                &unit,
                "FilteredAll",
                &[],
                &[0, 0, 0],
                integer(600),
                2,
                Snapshot::High,
            ),
        ),
    ] {
        let result =
            replay_with(&unit, clause, Some(record.fixture_copy()), witness_source()).unwrap();
        let arm = witness_arm(&result);
        assert_eq!(
            arm.settlement(),
            WitnessSettlement::ReproducedWithEvaluatedWitness,
            "{clause}"
        );
        assert!(records_equal(
            arm.record(),
            Some(&record),
            &mut comparison_owner
        ));
    }
}

/// `AllBelow`'s record with the element at index 2 (the equal element after
/// the stop), standing for FR-268-AC-2's `leaf` record.
fn after_stop_record(unit: &Unit) -> SeparatingWitnessRecord {
    built_record(
        unit,
        "AllBelow",
        &[],
        &[0, 0],
        integer(600),
        2,
        Snapshot::High,
    )
}

/// TC-743 step 2 (FR-268-AC-2): a record naming the element after the stop,
/// one naming another clause's `forall`, and no record each settle
/// `inconclusive` with a `Witness` cause holding both records.
#[trace("TC-743", "FR-268-AC-2")]
#[test]
fn tc_743_a_differing_or_missing_record_settles_inconclusive() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_replay_unit(&["AllBelow", "GuardedAll"]);
    let derived = all_below_record(&unit);
    let other_quantifier = SeparatingWitnessRecord {
        quantifier: Some(occurrence(&unit, "GuardedAll", &[1], Operator::Quantify)),
        ..derived.fixture_copy()
    };
    for given in [Some(after_stop_record(&unit)), Some(other_quantifier), None] {
        let result = replay_with(
            &unit,
            "AllBelow",
            given.as_ref().map(FixtureCheckedCopy::fixture_copy),
            witness_source(),
        )
        .unwrap();
        let arm = witness_arm(&result);
        assert_eq!(arm.settlement(), WitnessSettlement::Inconclusive);
        let Some(DisagreementCause::Witness {
            given: held,
            derived: re_derived,
            ..
        }) = arm.disagreement()
        else {
            panic!("expected a Witness cause, got {:?}", arm.disagreement());
        };
        assert!(records_equal(
            held.as_deref(),
            given.as_ref(),
            &mut comparison_owner
        ));
        assert!(records_equal(
            re_derived.as_deref(),
            Some(&derived),
            &mut comparison_owner
        ));
    }
}

/// FR-268's separation check of `record` over `clause` and the admitted
/// `high` observation (self `mid`) under generous fixture bounds.
fn check(
    unit: &Unit,
    clause: &str,
    record: &SeparatingWitnessRecord,
) -> SeparationOutcome {
    let mut comparison_owner = fixture_output_owner();
    let (observations, _) = evaluate(unit, clause, Snapshot::High, "mid");
    let fixture = FixtureContext::new();
    let mut context = fsl_replay_spine::route::route_ctx(fixture.bounds(), Default::default());
    check_with_context(unit, clause, record, &observations, &mut context, &mut comparison_owner)
        .expect("the check settles")
}

fn check_with_context(
    unit: &Unit,
    clause: &str,
    record: &SeparatingWitnessRecord,
    observations: &AdmittedObservations,
    context: &mut fsl_eval::context::EvalContext<'_>,
    comparison_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<SeparationOutcome, ReplayRefusal> {
    separate(
        &unit.compiled.package,
        clause,
        observations,
        record,
        std::slice::from_ref(&unit.compiled.source),
        context,
        comparison_owner,
    )
}

fn unmet(step: SeparationStep) -> SeparationOutcome {
    SeparationOutcome::Failed(step, SeparationReason::Unmet)
}

/// The state-clause separation check names no element of a protocol record
/// (no index) or of a kernel record without a quantifier: it fails at the
/// element step (ADR-031 SW-5 as amended by ADR-036 PA-24).
#[trace("TC-1414")]
#[test]
fn a_protocol_record_or_a_quantifierless_record_fails_the_element_step() {
    let unit = witness_unit();
    let state = all_below_record(&unit);
    let protocol = SeparatingWitnessRecord {
        quantifier: None,
        deciding_element: DecidingElement::Protocol("node".to_owned()),
        index: None,
        ..state.fixture_copy()
    };
    let quantifierless = SeparatingWitnessRecord {
        quantifier: None,
        ..state.fixture_copy()
    };
    let protocol_with_index = SeparatingWitnessRecord {
        deciding_element: DecidingElement::Protocol("node".to_owned()),
        ..state
    };
    for record in [protocol, quantifierless, protocol_with_index] {
        assert_eq!(
            check(&unit, "AllBelow", &record),
            unmet(SeparationStep::Element)
        );
    }
}

/// TC-743 step 3 and TC-744 step 2 (FR-268-AC-3, FR-269-AC-2): the
/// separation check, called on its own.
#[trace("TC-743", "FR-268-AC-3")]
#[test]
fn tc_743_the_separation_check_names_its_failing_step() {
    let unit = witness_unit();
    let record = all_below_record(&unit);
    assert_eq!(
        check(&unit, "AllBelow", &record),
        SeparationOutcome::Holds
    );
    let outside = SeparatingWitnessRecord {
        quantifier: Some(occurrence(&unit, "SomeAtLeast", &[], Operator::Quantify)),
        ..record.fixture_copy()
    };
    let past_end = SeparatingWitnessRecord {
        index: Some(3),
        value_path: RuntimeValuePath {
            steps: vec![ValuePathStep::Index(3)],
            ..record.fixture_copy().value_path
        },
        ..record.fixture_copy()
    };
    let other_member = SeparatingWitnessRecord {
        value_path: RuntimeValuePath {
            steps: vec![
                ValuePathStep::Member("versionNumber".to_owned()),
                ValuePathStep::Index(1),
            ],
            ..record.fixture_copy().value_path
        },
        ..record.fixture_copy()
    };
    let other_element = SeparatingWitnessRecord {
        deciding_element: DecidingElement::Value(integer(700)),
        ..record.fixture_copy()
    };
    let holding_element = built_record(
        &unit,
        "AllBelow",
        &[],
        &[0, 0],
        integer(0),
        0,
        Snapshot::High,
    );
    for (failing, step) in [
        (&outside, SeparationStep::Quantifier),
        (&past_end, SeparationStep::Element),
        (&other_member, SeparationStep::Element),
        (&other_element, SeparationStep::Element),
        (&holding_element, SeparationStep::Body),
    ] {
        assert_eq!(check(&unit, "AllBelow", failing), unmet(step));
    }

    assert_count_refusal_fails_the_domain_step();
    let (observations, _) = evaluate(&unit, "AllBelow", Snapshot::High, "mid");
    let fixture = FixtureContext::new().with_deadline();
    let mut context = fsl_replay_spine::route::route_ctx(fixture.bounds(), Default::default());
    let mut comparison_owner = fixture_output_owner();
    // FR-269: a cancelled check ends in the stop, carried as the refusal.
    let outcome = check_with_context(
        &unit,
        "AllBelow",
        &record,
        &observations,
        &mut context,
        &mut comparison_owner,
    );
    assert!(
        matches!(&outcome, Err(ReplayRefusal::Stopped(stop))
            if stop.cause == fsl_foundation::stop_record::StopCause::Deadline),
        "{outcome:?}"
    );
}

/// A kernel function's refused count retains the separation domain failure.
#[trace("TC-743", "FR-268-AC-3")]
#[test]
fn count_refusal_in_a_called_kernel_function_fails_the_domain_step() {
    assert_count_refusal_fails_the_domain_step();
}

fn assert_count_refusal_fails_the_domain_step() {
    let (base, packages) = config_version_unit_and_packages();
    let text = base + "type Zero = Int[0, 0];\n\
        function z using v(x: Integer): Zero pure { count<Zero>(m in ints(sequence[x]): m > 0) }\n\
        function ints using v(xs: Sequence<Integer>[0, 3]): Sequence<Integer>[0, 3] pure { xs }\n\
        invariant RefusedDomain using v on Config::ConfigVersion at current { forall(n in ints(sequence[0, z(self.versionNumber)]): n < 500) }\n";
    let compiled = crate::composition_fixture::compose_in_mode(
        source(),
        "witness.native",
        text.as_bytes(),
        &packages,
        &DependencyInput::default(),
        SpineLimits::default(),
        crate::composition_fixture::ComposeModes {
            check_mode: Some(CheckMode::Linked),
            function_modes: &BTreeMap::from([("z".to_owned(), CheckMode::Kernel)]),
        },
    )
    .expect("only the called function's count needs kernel checking");
    let unit = Unit {
        bytes: text.into_bytes(),
        domain_document: config_version_domain_document(),
        compiled,
    };
    let refused = built_record(
        &unit,
        "RefusedDomain",
        &[],
        &[0, 0],
        integer(600),
        1,
        Snapshot::High,
    );
    let SeparationOutcome::Failed(SeparationStep::Domain, SeparationReason::Refused(refusal)) =
        check(&unit, "RefusedDomain", &refused)
    else {
        panic!("a refused count must fail separation step 2 with its refusal record");
    };
    assert_eq!(refusal.code, "integer_out_of_domain");
}

/// TC-744 step 2 (FR-269-AC-2): an `undefined` step evaluation maps to
/// `UndefinedEvaluation`, naming the expression and its undefined reason.
/// A linked state clause proves every divisor nonzero, so no clause
/// reaches an `undefined` step; the mapping is checked over the S6a
/// evaluation such a step would return.
#[trace("TC-744", "FR-269-AC-2")]
#[test]
fn tc_744_an_undefined_step_maps_to_undefined_evaluation() {
    let unit = witness_unit();
    let at = filament_semantic_value::location::ExpressionLocation::at(
        filament_semantic_value::location::ExpressionOwner::StateClause {
            clause: "AllBelow".to_owned(),
            index: 0,
        },
        &[0],
    );
    let evaluation = filament_eval::Evaluation {
        outcome: FamilyOutcome::FamilyEvaluated(filament_eval::FamilyResult::Undefined(
            Box::new(FixtureUndefined),
        )),
        location: Some(at.clone()),
        losses: Vec::new(),
        stop: None,
        peak_live_occurrences: 0,
    };
    let fixture = FixtureContext::new();
    let context = fsl_replay_spine::route::route_ctx(fixture.bounds(), Default::default());
    let reason = stopped_reason(
        evaluation,
        unit.compiled.package.checker_record(),
        std::slice::from_ref(&unit.compiled.source),
        &context,
    )
    .expect("the mapping settles");
    let Ok(SeparationReason::UndefinedEvaluation {
        expression,
        cause,
        detail,
    }) = reason
    else {
        panic!("expected UndefinedEvaluation, got {reason:?}");
    };
    assert_eq!(expression, at);
    assert_eq!(cause, "precondition-false");
    assert_eq!(detail, None);

    let malformed = filament_eval::Evaluation {
        outcome: FamilyOutcome::Evaluated(filament_exact::Outcome::Stopped(
            filament_exact::Stop::Semantic(filament_exact::SemanticStop::Undefined(
                filament_exact::Undefined::MalformedNumber { scalar_index: 3 },
            )),
        )),
        location: Some(at.clone()),
        losses: Vec::new(),
        stop: None,
        peak_live_occurrences: 0,
    };
    let reason = stopped_reason(
        malformed,
        unit.compiled.package.checker_record(),
        std::slice::from_ref(&unit.compiled.source),
        &context,
    )
    .expect("the kernel undefined outcome settles");
    assert!(matches!(reason, Ok(SeparationReason::UndefinedEvaluation {
        expression,
        cause,
        detail: Some(detail),
    }) if expression == at && cause == "malformed-number" && detail.scalar_index.0 == 3));
}

#[derive(Debug)]
struct FixtureUndefined;

impl filament_semantic_value::catalog::UndefinedCoded for FixtureUndefined {
    fn undefined_record(&self) -> filament_semantic_value::catalog::UndefinedRecord {
        filament_semantic_value::catalog::UndefinedRecord {
            reason: filament_semantic_value::catalog::UndefinedReason::PreconditionFalse,
            fields: std::collections::BTreeMap::new(),
        }
    }
}

/// TC-743 step 4 (FR-268-AC-4): an encoded record past the reader bound
/// refuses at decode; replaying one envelope twice gives equal results.
#[trace("TC-743", "FR-268-AC-4")]
#[test]
fn tc_743_an_oversized_record_refuses_and_replay_is_deterministic() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_replay_unit(&["AllBelow"]);
    let mut oversized = all_below_record(&unit);
    oversized.value_path.steps.insert(
        0,
        ValuePathStep::Member("x".repeat(fsl_replay_base::bounds::DEFAULT_INPUT_BYTES + 1)),
    );
    let (_, envelope) = replay_case(
        &unit,
        "AllBelow",
        Snapshot::High,
        "mid",
        Some(oversized),
        witness_source(),
    );
    assert!(matches!(
        envelope,
        Err(fsl_replay_base::witness::WitnessRefusal::BoundExceeded(_))
    ));
    let record = all_below_record(&unit);
    let first = replay_with(
        &unit,
        "AllBelow",
        Some(record.fixture_copy()),
        witness_source(),
    )
    .unwrap();
    let second = replay_with(&unit, "AllBelow", Some(record), witness_source()).unwrap();
    assert_eq!(first.source(), second.source());
    assert_eq!(first.package_name(), second.package_name());
    assert_eq!(first.clause(), second.clause());
    assert_eq!(first.clause_node(), second.clause_node());
    assert_eq!(first.occurrence_key(), second.occurrence_key());
    assert_eq!(first.observation(), second.observation());
    assert_eq!(first.documents(), second.documents());
    assert!(first.range_violations().is_empty());
    assert!(second.range_violations().is_empty());
    let (ReplayResult::Witness(first), ReplayResult::Witness(second)) =
        (first.result(), second.result())
    else {
        panic!("both replays retain their witness arm");
    };
    assert_eq!(first.settlement(), second.settlement());
    assert_eq!(first.category(), second.category());
    assert_eq!(first.value(), second.value());
    assert_eq!(first.resolved_regions(), second.resolved_regions());
    assert_eq!(first.stop(), second.stop());
    assert_eq!(first.pre_call_limit(), second.pre_call_limit());
    assert!(first.function_parameter_paths().is_empty());
    assert!(second.function_parameter_paths().is_empty());
    assert!(records_equal(
        first.record(),
        second.record(),
        &mut comparison_owner
    ));
    assert!(disagreements_equal(
        first.disagreement(),
        second.disagreement(),
        &mut comparison_owner
    ));
}

/// TC-744 step 1 (FR-269-AC-1): the after-stop and no-record replays hold
/// `Witness { violation, violation, given, derived, Mismatch }`, and the
/// result carries no record.
#[trace("TC-744", "FR-269-AC-1")]
#[test]
fn tc_744_a_mismatch_holds_both_records_and_no_result_record() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_replay_unit(&["AllBelow"]);
    let violation = ReplayResultVerdict::from_category(Category::Violation);
    let derived = all_below_record(&unit);
    for given in [Some(after_stop_record(&unit)), None] {
        let result = replay_with(
            &unit,
            "AllBelow",
            given.as_ref().map(FixtureCheckedCopy::fixture_copy),
            witness_source(),
        )
        .unwrap();
        let arm = witness_arm(&result);
        assert!(disagreements_equal(
            arm.disagreement(),
            Some(&DisagreementCause::Witness {
                proved: violation,
                replayed: violation,
                given: given.map(Box::new),
                derived: Some(Box::new(derived.fixture_copy())),
                failure: WitnessFailure::Mismatch,
            }),
            &mut comparison_owner
        ));
        assert!(records_equal(arm.record(), None, &mut comparison_owner));
    }
}

/// TC-744 step 3 (FR-269-AC-3): a `Witness` cause round-trips; an
/// undefined `failure` and a `given` missing its `index` refuse; causes
/// differing only in `derived` compare unequal.
#[trace("TC-744", "FR-269-AC-3")]
#[test]
fn tc_744_the_witness_cause_round_trips_and_reads_strictly() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_replay_unit(&["AllBelow"]);
    let result = replay_with(
        &unit,
        "AllBelow",
        Some(after_stop_record(&unit)),
        witness_source(),
    )
    .unwrap();
    let cause = witness_arm(&result).disagreement().unwrap();
    let text = encode_cause(&cause).expect("the cause encodes");
    assert!(disagreements_equal(
        Some(&decode_cause(&text, &unit.compiled.package).unwrap()),
        Some(cause),
        &mut comparison_owner
    ));

    let mut document: serde_json::Value = serde_json::from_str(&text).unwrap();
    document["failure"] = json!({"failure": "approximate"});
    assert!(
        decode_cause(&document.to_string(), &unit.compiled.package).is_err()
    );

    let mut document: serde_json::Value = serde_json::from_str(&text).unwrap();
    document["given"]
        .as_object_mut()
        .unwrap()
        .remove("index")
        .expect("the record carries its index");
    assert!(
        decode_cause(&document.to_string(), &unit.compiled.package).is_err()
    );

    let mut document: serde_json::Value = serde_json::from_str(&text).unwrap();
    document["given"]["index"] = serde_json::Value::Null;
    assert!(
        decode_cause(&document.to_string(), &unit.compiled.package).is_err()
    );

    let DisagreementCause::Witness {
        proved,
        replayed,
        ..
    } = &cause
    else {
        panic!("a Witness cause");
    };
    let other = DisagreementCause::Witness {
        proved: *proved,
        replayed: *replayed,
        given: Some(Box::new(after_stop_record(&unit))),
        derived: Some(Box::new(built_record(
            &unit,
            "AllBelow",
            &[],
            &[0, 0],
            integer(0),
            0,
            Snapshot::High,
        ))),
        failure: WitnessFailure::Mismatch,
    };
    assert!(!disagreements_equal(
        Some(cause),
        Some(&other),
        &mut comparison_owner
    ));
}

/// TC-744 step 2 (FR-269-AC-2): a matching record whose separation check
/// fails at a step disagrees with `Witness`'s `Separation` failure naming
/// that step and reason, holding the record as both `given` and `derived`;
/// one that holds agrees; a bounded stop remains a refusal.
#[trace("TC-744", "FR-269-AC-2")]
#[test]
fn tc_744_a_failed_separation_check_disagrees_naming_its_step() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_unit();
    let record = all_below_record(&unit);
    let fixture = FixtureContext::new();
    let context = fsl_replay_spine::route::route_ctx(fixture.bounds(), Default::default());
    let failed = settle_separation(
        unmet(SeparationStep::Body),
        Some(&record),
        &record,
        &context,
        &mut comparison_owner,
    )
    .expect("separation has funded output");
    assert_witness_check(
        Some(&failed),
        Some(&fsl_replay_base::result::WitnessCheck::Disagrees {
            given: Some(Box::new(record.fixture_copy())),
            derived: Some(Box::new(record.fixture_copy())),
            failure: WitnessFailure::Separation {
                step: SeparationStep::Body,
                reason: SeparationReason::Unmet,
            },
        }),
        &mut comparison_owner,
    );
    let held = settle_separation(
        SeparationOutcome::Holds,
        Some(&record),
        &record,
        &context,
        &mut comparison_owner,
    )
    .expect("separation has funded output");
    assert_witness_check(
        Some(&held),
        Some(&fsl_replay_base::result::WitnessCheck::Agrees(Some(
            Box::new(record.fixture_copy()),
        ))),
        &mut comparison_owner,
    );
    let stop = fsl_foundation::stop_record::StopRecord {
        cause: fsl_foundation::stop_record::StopCause::SearchLimit,
        setting: Some("temporal_evidence.evaluation_steps"),
        bound: Some(0),
        needed: Some(fsl_foundation::stop_record::StopNeeded {
            amount: filament_exact::Needed::AtLeast(1),
            unit: fsl_foundation::stop_record::StopUnit::Count,
        }),
        location: None,
        call_stack: Vec::new(),
        position: None,
        steps: None,
    };
    let stopped = settle_separation(
        SeparationOutcome::Stopped(Box::new(stop)),
        Some(&record),
        &record,
        &context,
        &mut comparison_owner,
    )
    .expect_err("a bounded separation stop remains a refusal");
    let ReplayRefusal::Stopped(stop) = stopped else {
        panic!("expected bounded separation stop, got {stopped:?}");
    };
    assert_eq!(stop.cause, fsl_foundation::stop_record::StopCause::SearchLimit);
    assert_eq!(stop.setting, Some("temporal_evidence.evaluation_steps"));
    assert_eq!(stop.bound, Some(0));
}

/// The `witness` unit with record declarations, so a composite deciding
/// element names a declaration the checked package holds: `Point` (two
/// required fields), `Gaps` (two optional fields and a required one) and
/// `Chain` (one optional field naming itself).
fn codec_unit() -> Unit {
    let text = format!(
        "{}record Point {{ x: Int[0, 9]; y: Int[0, 9]; }}\n\
         record Gaps {{ alpha: Int[0, 9]?; beta: Int[0, 9]?; gamma: Int[0, 9]; }}\n\
         record Chain {{ next: Chain?; }}\n",
        witness_unit_text()
    );
    unit_for(text, config_version_domain_document())
}

/// The key of `codec_unit`'s record with `fields` fields.
fn record_key(unit: &Unit, fields: usize) -> filament_exact::NodeKey {
    unit.compiled
        .package
        .checked()
        .scope()
        .types()
        .composites()
        .find(|declaration| {
            matches!(
                declaration.shape(),
                filament_semantic_value::declaration::CompositeShape::Record(declared)
                    if declared.len() == fields
            )
        })
        .unwrap_or_else(|| panic!("a record of {fields} fields is declared"))
        .key()
}

/// A text value of `Text[0, 64; nfc]` holding `payload`.
fn text(payload: &str) -> Value {
    let text_type = filament_exact::TextType::new(0, 64, filament_exact::TextProfile::Nfc).unwrap();
    let fixture = FixtureContext::new();
    let payload = filament_exact::TextPayload::construct(
        payload,
        None,
        fixture.bounds(),
        fixture.storage(),
    )
        .expect("the fixture payload is admitted");
    match filament_exact::admit_text(&payload, &text_type, fixture.bounds(), fixture.storage()) {
        Outcome::Completed(text) => Value::Text(text),
        other => panic!("the text admits: {other:?}"),
    }
}

/// A `Witness` cause whose `given` record decides on `element`.
fn cause_deciding(unit: &Unit, element: Value) -> DisagreementCause {
    let violation = ReplayResultVerdict::from_category(Category::Violation);
    DisagreementCause::Witness {
        proved: violation,
        replayed: violation,
        given: Some(Box::new(SeparatingWitnessRecord {
            deciding_element: DecidingElement::Value(element),
            ..all_below_record(unit)
        })),
        derived: None,
        failure: WitnessFailure::Mismatch,
    }
}

/// A deciding element whose type nests 100,000 `Option`s, and one whose
/// value nests 100,000 records, each round-trip through the cause codec on a
/// 512 KiB stack: the encoder keeps the value's and type's members on a heap
/// stack and the reader holds the document and decodes it from one, so no
/// depth is a limit (ADR-030 D-1). Each reads back and encodes to the same
/// document, and the cause, its document and the read result drop on the
/// same stack.
#[trace("TC-744", "FR-269-AC-4")]
#[test]
fn a_100000_deep_deciding_element_round_trips_on_a_small_stack() {
    const DEEP: usize = 100_000;
    let unit = codec_unit();
    let fixture = FixtureContext::new();
    let chain = record_key(&unit, 1);
    let template = all_below_record(&unit);
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn_scoped(scope, || {
                let package = &unit.compiled.package;
                let deep_type = (0..DEEP).fold(filament_exact::ValueType::Boolean, |inner, _| {
                    fixture_option_type(inner)
                });
                let deep_record = (0..DEEP).fold(
                    admitted_composite(
                        copied_node(&chain),
                        Box::new([filament_exact::FieldValue::Absent]),
                    ),
                    |next, _| {
                        admitted_composite(
                            copied_node(&chain),
                            Box::new([filament_exact::FieldValue::Present(next)]),
                        )
                    },
                );
                // The `none` itself and each of its type's levels; each record
                // holding the next.
                let elements = [
                    (
                        "option type",
                        fixture_option(deep_type, None),
                        r#""kind":"option""#,
                        DEEP + 1,
                    ),
                    ("record value", deep_record, r#""slot":"present""#, DEEP),
                ];
                for (label, element, level, levels) in elements {
                    let violation = ReplayResultVerdict::from_category(Category::Violation);
                    let cause = DisagreementCause::Witness {
                        proved: violation,
                        replayed: violation,
                        given: Some(Box::new(SeparatingWitnessRecord {
                            deciding_element: DecidingElement::Value(element),
                            ..template.fixture_copy()
                        })),
                        derived: None,
                        failure: WitnessFailure::Mismatch,
                    };
                    let text = encode_cause(&cause)
                        .unwrap_or_else(|error| panic!("{label}: encodes: {error}"));
                    assert_eq!(text.matches(level).count(), levels, "{label}: every level");
                    let read = decode_cause(&text, package)
                        .unwrap_or_else(|error| panic!("{label}: reads: {error}"));
                    assert_eq!(encode_cause(&read).unwrap(), text, "{label}: encodes back");
                }
            })
            .expect("the thread spawns")
            .join()
            .expect("the deep elements round-trip on a 512 KiB stack");
    });
}

fn fixture_collection(
    collection_type: filament_exact::CollectionType,
    elements: Vec<Value>,
) -> Value {
    let context = FixtureContext::new();
    match filament_exact::form_collection(
        &collection_type,
        elements,
        context.bounds(),
        context.storage(),
    ) {
        Outcome::Completed(value) => value,
        Outcome::Stopped(stop) => panic!("the admitted witness collection forms: {stop:?}"),
    }
}

/// TC-744 step 3 (FR-269-AC-3): a deciding element of each value kind
/// round-trips through the cause codec, reading back equal and encoding
/// back to the same document; an element naming a declaration the package
/// does not hold refuses.
#[trace("TC-744", "FR-269-AC-3")]
#[test]
fn tc_744_every_deciding_element_kind_round_trips() {
    let mut comparison_owner = fixture_output_owner();
    use filament_exact::{
        CardinalityBound, CollectionKind, CollectionType, Decimal, FieldValue, IeeeValue,
        IntegerInterval, ObjectId, ObjectReference, Quantity, UnitId, ValueType,
    };
    let unit = codec_unit();
    let fixture = FixtureContext::new();
    let package = &unit.compiled.package;
    let types = package.checked().scope().types();
    let point = record_key(&unit, 2);
    let gaps = record_key(&unit, 3);
    let object_type = types
        .object_types()
        .next()
        .expect("ConfigVersion is declared")
        .key();
    let reference_type = ValueType::Reference(object_type.clone());
    let int = integer;
    let digit = ValueType::Int(
        IntegerInterval::construct(
            fsl_replay_base::test_support::fixture_integer_value(0),
            fsl_replay_base::test_support::fixture_integer_value(9),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("fixture integer interval admits"),
    );
    let rational = |n: i64, d: i64| fixture_rational(n, d);
    let sequence = CollectionType::new(
        CollectionKind::Sequence,
        ValueType::Integer,
        Some(CardinalityBound::new(0, 3).unwrap()),
    );
    let set = CollectionType::new(CollectionKind::Set, ValueType::Integer, None);
    let references = CollectionType::new(
        CollectionKind::Sequence,
        copied_type(&reference_type),
        None,
    );
    let elements = [
        ("boolean", Value::Boolean(true)),
        ("integer", int(-42)),
        ("rational", Value::Rational(rational(-3, 4))),
        (
            "decimal",
            Value::Decimal(
                Decimal::from_coefficient(
                    fsl_replay_base::test_support::fixture_integer_value(12_345),
                    2,
                    fixture.bounds(),
                    fixture.storage(),
                )
                .expect("fixture decimal admits"),
            ),
        ),
        (
            "float64",
            Value::Float(IeeeValue::binary64(0x4009_21fb_5444_2d18)),
        ),
        ("float32", Value::Float(IeeeValue::binary32(0x4049_0fdb))),
        (
            "compound quantity",
            Value::Quantity(
                Quantity::new(
                    rational(1, 1),
                    UnitId::from_compound_terms(
                        Vec::new(),
                        fixture.bounds(),
                        fixture.storage(),
                    )
                    .expect("the dimensionless unit admits"),
                ),
            ),
        ),
        ("text", text("cafe\u{301}")),
        (
            "enum",
            Value::Enum(
                filament_exact::EnumMember::construct(
                    variant(9),
                    1,
                    fixture.bounds(),
                    fixture.storage(),
                )
                .expect("fixture enum member admits"),
            ),
        ),
        (
            "present option",
            fixture_option(copied_type(&digit), Some(int(7))),
        ),
        (
            "absent option",
            fixture_option(ValueType::Composite(copied_node(&point)), None),
        ),
        (
            "option of option payload type",
            fixture_option(
                fixture_option_type(fixture_option_type(copied_type(&digit))),
                None,
            ),
        ),
        (
            "option of sequence payload type",
            fixture_option(
                fixture_option_type(
                    ValueType::collection(
                        CollectionType::new(CollectionKind::Sequence, ValueType::Integer, None),
                        fsl_replay_base::test_support::fixture_bounds(),
                        fsl_replay_base::test_support::fixture_storage(),
                    )
                    .expect("fixture sequence type admits"),
                ),
                None,
            ),
        ),
        (
            "composite with an absent and a null slot",
            admitted_composite(
                copied_node(&gaps),
                vec![
                    FieldValue::Absent,
                    FieldValue::Null,
                    FieldValue::Present(int(3)),
                ]
                .into(),
            ),
        ),
        (
            "composite",
            admitted_composite(
                copied_node(&point),
                vec![FieldValue::Present(int(1)), FieldValue::Present(int(2))].into(),
            ),
        ),
        (
            "sequence",
            fixture_collection(sequence, vec![int(2), int(1), int(2)]),
        ),
        ("set", fixture_collection(set, vec![int(1), int(2)])),
        (
            "empty reference sequence",
            fixture_collection(references, Vec::new()),
        ),
        (
            "reference",
            Value::Reference(
                ObjectReference::construct(
                    crate::fixture_ids::universe(2),
                    object_type,
                    ObjectId::construct("root".to_owned(), fixture.bounds(), fixture.storage())
                        .expect("fixture object id admits"),
                    fixture.bounds(),
                    fixture.storage(),
                )
                .expect("fixture reference admits"),
            ),
        ),
    ];
    for (kind, element) in elements {
        let cause = cause_deciding(&unit, element);
        let text = encode_cause(&cause)
            .unwrap_or_else(|error| panic!("{kind}: {error}"));
        let read = decode_cause(&text, package)
            .unwrap_or_else(|error| panic!("{kind}: {error}"));
        assert!(disagreements_equal(
            Some(&(read)),
            Some(&(cause)),
            &mut comparison_owner
        ));
        assert_eq!(encode_cause(&read).unwrap(), text, "{kind}");
    }

    // A compound unit whose node the package's unit table does not hold refuses.
    let declared = cause_deciding(
        &unit,
        Value::Quantity(Quantity::new(
            rational(5, 2),
            UnitId::from_compound_terms(
                vec![(
                    fsl_replay_base::test_support::fixture_node(250),
                    fsl_replay_base::test_support::fixture_integer_value(1),
                )],
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("the unknown compound unit admits"),
        )),
    );
    let declared = encode_cause(&declared).unwrap();
    let refused = decode_cause(&declared, package).map(|_| ());
    assert!(
        matches!(refused, Err(ValueWire(ValueWireError::Unresolved("unit")))),
        "{refused:?}"
    );

    // Slots of another shape than `Point`'s refuse (FSpec FR-351-AC-5):
    // absent and null for its two required fields, one slot too few, and a
    // slot outside its field's type.
    for slots in [
        vec![FieldValue::Absent, FieldValue::Null],
        vec![FieldValue::Present(int(1))],
        vec![FieldValue::Present(int(1)), FieldValue::Present(int(10))],
    ] {
        let foreign = encode_cause(&cause_deciding(
            &unit,
            admitted_composite(copied_node(&point), slots.into()),
        ))
        .unwrap();
        assert!(matches!(
            decode_cause(&foreign, package),
            Err(ValueWire(ValueWireError::Value("slots")))
        ));
    }

    // The witness unit declares no `Point`: a well-shaped one refuses there.
    let composite = encode_cause(&cause_deciding(
        &unit,
        admitted_composite(
            copied_node(&point),
            vec![FieldValue::Present(int(1)), FieldValue::Present(int(2))].into(),
        ),
    ))
    .unwrap();
    assert!(decode_cause(&composite, package).is_ok());
    assert!(matches!(
        decode_cause(&composite, &witness_unit().compiled.package),
        Err(ValueWire(ValueWireError::Unresolved("declaration")))
    ));
}

/// A checked package whose unit table holds the declared unit `metre` of
/// dimension `Length`, both keyed from their FSpec FR-142 preimages, and
/// that unit's id.
fn metre_package() -> (
    fsl_package::CheckedPackage,
    filament_exact::NodeKey,
    filament_exact::NodeKey,
) {
    use fsl_semantics::value::{
        admit_unit_graph, DimensionPreimage, NodeOwner, OwnerSelection, UnitPreimage,
    };
    let fixture = FixtureContext::new();
    let owner = json!({"kind": "source", "authority": "agent-ix", "identity": "example", "package_name": "example"});
    let length = DimensionPreimage::from_json(
        json!({
            "version": "filament.dimension-node/v1",
            "owner": owner,
            "qualified_declaration": ["Example", "Length"],
            "terms": [],
        }),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("a base dimension");
    let length_key = length
        .key(fixture.bounds(), fixture.storage())
        .expect("a dimension declaration key");
    let metre = UnitPreimage::from_json(
        json!({
            "version": "filament.unit-node/v1",
            "owner": owner,
            "qualified_declaration": ["Example", "metre"],
            "dimension_node_id": fsl_foundation::node_wire::node_key_to_json(
                &length_key,
                fixture.bounds(),
                fixture.storage(),
            )
                .expect("a structural dimension key"),
            "target_unit_node_id": null,
            "scale": {"numerator": "1", "denominator": "1"},
            "offset": {"numerator": "0", "denominator": "1"},
        }),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("a root unit");
    let metre_key = metre
        .key(fixture.bounds(), fixture.storage())
        .expect("a unit declaration key");
    let kilometre = UnitPreimage::from_json(
        json!({
            "version": "filament.unit-node/v1",
            "owner": owner,
            "qualified_declaration": ["Example", "kilometre"],
            "dimension_node_id": fsl_foundation::node_wire::node_key_to_json(
                &length_key,
                fixture.bounds(),
                fixture.storage(),
            )
                .expect("a structural dimension key"),
            "target_unit_node_id": fsl_foundation::node_wire::node_key_to_json(
                &metre_key,
                fixture.bounds(),
                fixture.storage(),
            )
                .expect("a structural unit key"),
            "scale": {"numerator": "1000", "denominator": "1"},
            "offset": {"numerator": "0", "denominator": "1"},
        }),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("a scaled unit");
    let kilometre_key = kilometre
        .key(fixture.bounds(), fixture.storage())
        .expect("a unit declaration key");
    let selection: NodeOwner = serde_json::from_value(owner).expect("an owner");
    let graph = admit_unit_graph(
        [(length, length_key)],
        [
            (metre, metre_key.clone()),
            (kilometre, kilometre_key.clone()),
        ],
        &OwnerSelection::new([selection]),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the unit graph admits");
    let units = filament_semantic_value::quantity::UnitTable::declared(
        &graph,
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the unit table admits");
    let mut declarations = fsl_semantics::check::PackageDeclarations::new(
        fsl_semantics::check::fixture_source(),
        "fixture",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.types = filament_semantic_value::declaration::TypeEnvironment::bounded(
        std::iter::empty(),
        std::iter::empty(),
        filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the empty fixture type environment admits")
    .with_units(units);
    // FSpec FR-746 admits no empty checked graph: one function populates it.
    {
        use fsl_forms::{BuiltinType, Expression, FunctionDeclaration, TypeForm};
        let span = fsl_foundation::Span { start: 0, end: 0 };
        declarations.functions = vec![FunctionDeclaration::new(
            "Anchor",
            vec![],
            TypeForm::builtin(BuiltinType::Boolean, span),
            None,
            Expression::boolean(true),
        )];
    }
    let graph = declarations
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("the unit table checks");
    (
        fsl_package::CheckedPackage::link(graph),
        metre_key,
        kilometre_key,
    )
}

/// TC-744 step 3 (FR-269-AC-3): a quantity in a declared unit, or in a
/// compound unit over a root unit, that the package's unit table holds
/// round-trips; both resolve by lookup, and a compound term that is no root
/// unit refuses.
#[trace("TC-744", "FR-269-AC-3")]
#[test]
fn tc_744_a_declared_unit_quantity_round_trips() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_unit();
    let (package, metre_key, kilometre_key) = metre_package();
    let metre = filament_exact::UnitId::Declared(metre_key.clone());
    let magnitude = fixture_rational(5_i64, 2_i64);
    let cause = cause_deciding(
        &unit,
        Value::Quantity(filament_exact::Quantity::new(magnitude, metre)),
    );
    let text = encode_cause(&cause).unwrap();
    let read = decode_cause(&text, &package).unwrap();
    assert!(disagreements_equal(
        Some(&(read)),
        Some(&(cause)),
        &mut comparison_owner
    ));
    assert_eq!(encode_cause(&read).unwrap(), text);
    assert!(matches!(
        decode_cause(&text, &unit.compiled.package),
        Err(ValueWire(ValueWireError::Unresolved("unit")))
    ));

    let fixture = FixtureContext::new();
    let squared = |node: filament_exact::NodeKey| {
        let unit_id = filament_exact::UnitId::from_compound_terms(
            vec![(
                node,
                fsl_replay_base::test_support::fixture_integer_value(2),
            )],
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the compound unit admits");
        cause_deciding(
            &unit,
            Value::Quantity(filament_exact::Quantity::new(
                fixture_rational(5_i64, 2_i64),
                unit_id,
            )),
        )
    };
    let cause = squared(metre_key);
    let text = encode_cause(&cause).unwrap();
    let read = decode_cause(&text, &package).unwrap();
    assert!(disagreements_equal(
        Some(&(read)),
        Some(&(cause)),
        &mut comparison_owner
    ));
    assert_eq!(encode_cause(&read).unwrap(), text);
    let scaled = encode_cause(&squared(kilometre_key)).unwrap();
    let refused = decode_cause(&scaled, &package).map(|_| ());
    assert!(
        matches!(refused, Err(ValueWire(ValueWireError::Unresolved("unit")))),
        "{refused:?}"
    );
}

/// TC-744 step 3 (FR-269-AC-3): a value path with FSpec FR-207's member,
/// option-value, field and index steps round-trips, each step in order;
/// a field step and a member step of the same name read back distinct.
#[trace("TC-744", "FR-269-AC-3")]
#[test]
fn tc_744_member_option_value_and_field_steps_round_trip() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_unit();
    let package = &unit.compiled.package;
    let violation = ReplayResultVerdict::from_category(Category::Violation);
    let mut record = all_below_record(&unit);
    record.value_path.steps = vec![
        ValuePathStep::Member("record".to_owned()),
        ValuePathStep::OptionValue,
        ValuePathStep::Field("items".to_owned()),
        ValuePathStep::Index(1),
    ];
    let cause = DisagreementCause::Witness {
        proved: violation,
        replayed: violation,
        given: Some(Box::new(record.fixture_copy())),
        derived: None,
        failure: WitnessFailure::Mismatch,
    };
    let text = encode_cause(&cause).unwrap();
    let document: serde_json::Value = serde_json::from_str(&text).unwrap();
    assert_eq!(
        document["given"]["value_path"]["steps"],
        json!([
            {"tag": "member", "name": "record"},
            {"tag": "option_value"},
            {"tag": "field", "name": "items"},
            {"tag": "index", "index": 1},
        ])
    );
    assert!(disagreements_equal(
        Some(&decode_cause(&text, package).unwrap()),
        Some(&(cause)),
        &mut comparison_owner
    ));

    let mut renamed = record;
    renamed.value_path.steps[2] = ValuePathStep::Member("items".to_owned());
    assert!(!disagreements_equal(
        Some(&(cause)),
        Some(
            &(DisagreementCause::Witness {
                proved: violation,
                replayed: violation,
                given: Some(Box::new(renamed)),
                derived: None,
                failure: WitnessFailure::Mismatch,
            })
        ),
        &mut comparison_owner
    ));
}

/// TC-744 step 3 (FR-269-AC-3, FSpec FR-352-AC-7): a refused separation
/// step round-trips; a refusal whose code is not a catalog code, or whose
/// cause or a field name is empty or not a catalog spelling, refuses.
#[trace("TC-744", "FR-269-AC-3")]
#[test]
fn tc_744_a_refusal_reads_only_catalog_spellings() {
    let mut comparison_owner = fixture_output_owner();
    let unit = witness_unit();
    let package = &unit.compiled.package;
    let violation = ReplayResultVerdict::from_category(Category::Violation);
    let cause = DisagreementCause::Witness {
        proved: violation,
        replayed: violation,
        given: None,
        derived: Some(Box::new(all_below_record(&unit))),
        failure: WitnessFailure::Separation {
            step: SeparationStep::Domain,
            reason: SeparationReason::Refused(fsl_replay_base::result::SeparationRefusal {
                code: "integer_out_of_domain".to_owned(),
                cause: "value-out-of-domain".to_owned(),
                fields: BTreeMap::from([("value".to_owned(), "1".to_owned())]),
            }),
        },
    };
    let text = encode_cause(&cause).unwrap();
    assert!(disagreements_equal(
        Some(&decode_cause(&text, package).unwrap()),
        Some(&(cause)),
        &mut comparison_owner
    ));
    for (member, value) in [
        ("code", json!("")),
        ("code", json!("made_up_code")),
        ("cause", json!("")),
        ("cause", json!("Value Out")),
        ("fields", json!({"": "1"})),
        ("fields", json!({"Value": "1"})),
    ] {
        let mut document: serde_json::Value = serde_json::from_str(&text).unwrap();
        document["failure"]["reason"][member] = value.clone();
        assert!(
            matches!(
                decode_cause(&document.to_string(), package),
                Err(fsl_replay_base::result::CauseCodecError::Spelling(_))
            ),
            "{member} = {value}"
        );
    }
}

/// TC-743 step 4 (FR-268-AC-4): a record whose deciding element is a long
/// text, or whose value path names an object with a long identity, is
/// measured by those lengths and refuses past the reader bound.
#[trace("TC-743", "FR-268-AC-4")]
#[test]
fn tc_743_long_text_or_object_identity_exceeds_the_reader_bound() {
    let unit = witness_unit();
    let long = "x".repeat(fsl_replay_base::bounds::DEFAULT_INPUT_BYTES + 1);
    let mut limits = fsl_replay_base::test_support::scalar_limits();
    limits.text_input_bytes = u64::try_from(long.len()).unwrap();
    limits.text_scalars = u64::try_from(long.chars().count()).unwrap();
    let fixture = FixtureContext::new().with_limits(limits);
    let long_text = {
        let text_type = filament_exact::TextType::new(
            0,
            u64::try_from(long.len()).unwrap(),
            filament_exact::TextProfile::UnicodeScalars,
        )
        .unwrap();
        let payload = filament_exact::TextPayload::construct(
            &long,
            None,
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the bounded long payload is admitted");
        match filament_exact::admit_text(&payload, &text_type, fixture.bounds(), fixture.storage()) {
            Outcome::Completed(text) => Value::Text(text),
            other => panic!("the text admits: {other:?}"),
        }
    };
    let text_record = SeparatingWitnessRecord {
        deciding_element: DecidingElement::Value(long_text),
        ..all_below_record(&unit)
    };
    let object = filament_exact::ObjectReference::construct(
        crate::fixture_ids::universe(2),
        crate::fixture_ids::effective(3),
        filament_exact::ObjectId::construct(long, fixture.bounds(), fixture.storage())
            .expect("the long fixture identity is admitted"),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the long fixture reference is admitted");
    let mut object_record = all_below_record(&unit);
    object_record.value_path.subject = ValuePathSubject::Object(object);
    for record in [text_record, object_record] {
        assert!(record.measured_bytes() > fsl_replay_base::bounds::DEFAULT_INPUT_BYTES);
        let (_, envelope) = replay_case(
            &unit,
            "AllBelow",
            Snapshot::High,
            "mid",
            Some(record),
            witness_source(),
        );
        assert!(matches!(
            envelope,
            Err(fsl_replay_base::witness::WitnessRefusal::BoundExceeded(_))
        ));
    }
}

/// FR-574-AC-2, FR-574-AC-6 (TC-1414): a state-clause record with its
/// quantifier and index round-trips unchanged through the amended record type
/// and the cause codec; a protocol record omits both and round-trips; each
/// mismatched combination and each missing component is refused with its own
/// cause. The `native-run-result/2` reader stays state-only until the
/// producer lands (QSL-1895).
#[trace("FR-574-AC-2", "FR-574-AC-6", "TC-1414")]
#[test]
fn a_state_record_round_trips_unchanged_and_a_protocol_record_omits_quantifier_and_index() {
    let mut comparison_owner = fixture_output_owner();
    use fsl_replay_base::result::CauseCodecError;
    let unit = codec_unit();
    let package = &unit.compiled.package;
    let violation = ReplayResultVerdict::from_category(Category::Violation);
    let cause = |record: SeparatingWitnessRecord| DisagreementCause::Witness {
        proved: violation,
        replayed: violation,
        given: Some(Box::new(record)),
        derived: None,
        failure: WitnessFailure::Mismatch,
    };
    let state = all_below_record(&unit);
    assert!(state.quantifier.is_some() && state.index.is_some());
    let text = encode_cause(&cause(state.fixture_copy())).unwrap();
    let read = decode_cause(&text, package).unwrap();
    assert_eq!(encode_cause(&read).unwrap(), text);
    assert!(disagreements_equal(
        Some(&(read)),
        Some(&(cause(state.fixture_copy()))),
        &mut comparison_owner
    ));

    let node = fsl_replay_base::shared_wire::node_id_text::node_text(
        &filament_contract_model::CheckedNodeId {
            package: "pkg".into(),
            path: vec![filament_contract_model::CheckedNodePathSegment::Name(
                "c".into(),
            )],
            ordinal: 0,
        },
    )
    .unwrap();
    let protocol = SeparatingWitnessRecord {
        quantifier: None,
        deciding_element: DecidingElement::Protocol(node.clone()),
        index: None,
        trace_position: Some(fsl_replay_base::identity::TracePosition::new(
            "2".to_owned(),
        )),
        ..state.fixture_copy()
    };
    let text = encode_cause(&cause(protocol.fixture_copy())).unwrap();
    let record: serde_json::Value = serde_json::from_str(&text).unwrap();
    let given = &record["given"];
    assert!(given.get("quantifier").is_none() && given.get("index").is_none());
    assert_eq!(given["deciding_element"], node);
    let read = decode_cause(&text, package).unwrap();
    assert!(disagreements_equal(
        Some(&(read)),
        Some(&(cause(protocol.fixture_copy()))),
        &mut comparison_owner
    ));
    assert_eq!(encode_cause(&read).unwrap(), text);

    // The writer refuses what the reader would refuse, with the cause.
    let shape = |record| match encode_cause(&cause(record)) {
        Err(CauseCodecError::Shape(member)) => member,
        other => panic!("a shape refusal, not {other:?}"),
    };
    assert_eq!(
        shape(SeparatingWitnessRecord {
            index: Some(0),
            ..protocol.fixture_copy()
        }),
        "index"
    );
    assert_eq!(
        shape(SeparatingWitnessRecord {
            quantifier: Some(occurrence(&unit, "AllBelow", &[], Operator::Quantify)),
            ..protocol.fixture_copy()
        }),
        "quantifier"
    );
    assert_eq!(
        shape(SeparatingWitnessRecord {
            trace_position: None,
            ..protocol.fixture_copy()
        }),
        "trace_position"
    );
    assert_eq!(
        shape(SeparatingWitnessRecord {
            deciding_element: DecidingElement::Protocol("node".to_owned()),
            ..protocol.fixture_copy()
        }),
        "deciding_element"
    );
    assert_eq!(
        shape(SeparatingWitnessRecord {
            quantifier: None,
            ..state.fixture_copy()
        }),
        "quantifier"
    );
    assert!(matches!(
        encode_cause(&cause(SeparatingWitnessRecord {
            index: None,
            ..state.fixture_copy()
        })),
        Err(CauseCodecError::MissingIndex)
    ));

    // The reader: a present quantifier or index, a missing trace position,
    // deciding element or value path, and a string that is no node id.
    let read_with = |edit: &dyn Fn(&mut serde_json::Map<String, serde_json::Value>)| {
        let mut value: serde_json::Value = serde_json::from_str(&text).unwrap();
        edit(value["given"].as_object_mut().unwrap());
        decode_cause(&value.to_string(), package)
    };
    let shaped = |result: Result<DisagreementCause, CauseCodecError>, member: &str| {
        assert!(
            matches!(&result, Err(CauseCodecError::Shape(found)) if *found == member),
            "{member}: {result:?}"
        );
    };
    shaped(
        read_with(&|given| {
            given.insert("index".to_owned(), serde_json::json!(0));
        }),
        "index",
    );
    shaped(
        read_with(&|given| {
            given.insert(
                "quantifier".to_owned(),
                serde_json::json!({"node_id": "x", "role": "r", "ordinal": 0}),
            );
        }),
        "quantifier",
    );
    shaped(
        read_with(&|given| {
            given.remove("trace_position");
        }),
        "trace_position",
    );
    shaped(
        read_with(&|given| {
            given.insert("deciding_element".to_owned(), serde_json::json!("node"));
        }),
        "deciding_element",
    );
    for member in ["deciding_element", "value_path"] {
        let result = read_with(&|given| {
            given.remove(member);
        });
        assert!(
            matches!(&result, Err(CauseCodecError::Malformed(error))
                if error.to_string().contains(member)),
            "{member}: {result:?}"
        );
    }
}

/// TC-1040 step 5 (FR-107-AC-12): the elements of the list built inside
/// `GuardedAll` are read at the built-list subject, at their index.
#[trace("TC-1040", "FR-107-AC-12")]
#[test]
fn tc_1040_the_elements_of_a_built_list_are_read_at_their_index() {
    let unit = witness_unit();
    let (mid, evaluation) = evaluate(&unit, "GuardedAll", Snapshot::High, "mid");
    let (mid_reference, _) = evaluate(&unit, "GuardedAll", Snapshot::High, "mid");
    let (root, _) = evaluate(&unit, "GuardedAll", Snapshot::High, "root");
    let path = |subject: ValuePathSubject, steps| {
        Some(RuntimeValuePath {
            observation: observation(Snapshot::High),
            subject,
            steps,
        })
    };
    let member = |name: &str| ValuePathStep::Member(name.to_owned());
    let parent = path(
        ValuePathSubject::Object(mid.self_object),
        vec![member("parent")],
    );
    let reads: Vec<_> = evaluation
        .reads()
        .iter()
        .map(|read| read.path.as_ref().map(FixtureCheckedCopy::fixture_copy))
        .collect();
    let expected_reads = vec![
        parent.as_ref().map(FixtureCheckedCopy::fixture_copy),
        parent,
        path(
            ValuePathSubject::Built(occurrence(&unit, "GuardedAll", &[1, 0, 0], Operator::Collection)),
            vec![
                ValuePathStep::Index(0),
                ValuePathStep::Reference(root.self_object),
                member("versionNumber"),
            ],
        ),
        path(
            ValuePathSubject::Built(occurrence(&unit, "GuardedAll", &[1, 0, 0], Operator::Collection)),
            vec![
                ValuePathStep::Index(1),
                ValuePathStep::Reference(mid_reference.self_object),
                member("versionNumber"),
            ],
        ),
    ];
    assert_eq!(reads.len(), expected_reads.len());
    let mut path_owner = fixture_output_owner();
    for (actual, expected) in reads.iter().zip(&expected_reads) {
        match (actual, expected) {
            (None, None) => {}
            (Some(actual), Some(expected)) => {
                assert!(fixture_path_equal(actual, expected, &mut path_owner))
            }
            (actual, expected) => panic!("path presence differs: {actual:?}, {expected:?}"),
        }
    }
}

/// TC-2981 (FR-265-AC-11, AC-12): a separating path that ends at an authored
/// comparison derives the decisive basis and a record naming the comparison,
/// its operand values and the path to it.
#[trace("TC-2981", "FR-265-AC-11")]
#[trace("TC-2981", "FR-265-AC-12")]
#[trace("TC-2981", "FR-265-AC-13")]
#[trace("TC-2981", "FR-267-AC-23")]
#[trace("TC-2981", "FR-268-AC-5")]
#[trace("FSpec-TC-2014", "FSpec-FR-351-AC-9")]
#[test]
fn tc_2981_a_path_ending_at_a_comparison_records_the_comparison_and_its_operands() {
    let mut comparison_owner = fixture_output_owner();
    let unit = comparison_witness_unit();
    let Some((SettlementBasis::DecisiveCounterexample, Some(record))) =
        derive(&unit, "MatchesParent", Snapshot::High, "mid")
    else {
        panic!("MatchesParent over high ends at its `=` and is decisive");
    };
    let equality = occurrence(&unit, "MatchesParent", &[1], Operator::Binary);
    assert_eq!(record.deciding_comparison.as_ref(), Some(&equality));
    let operands = record.operands.as_ref().expect("comparison operands");
    assert!(fixture_value_equal(&operands[0], &integer(600)));
    assert!(fixture_value_equal(&operands[1], &integer(0)));
    assert_eq!(
        record.decision_path,
        Some(vec![
            occurrence(&unit, "MatchesParent", &[], Operator::Binary),
            occurrence(&unit, "MatchesParent", &[1], Operator::Binary),
        ])
    );
    assert!(matches!(
        &record.deciding_element,
        DecidingElement::Value(Value::Boolean(false))
    ));
    assert!(record.quantifier.is_none() && record.index.is_none());
    assert!(record.trace_position.is_none());
    assert!(record.value_path.steps.is_empty());
    assert_eq!(record.value_path.observation.identity, "high");
    assert!(matches!(
        &record.value_path.subject,
        ValuePathSubject::Object(reference) if reference.object().as_str() == "mid"
    ));
    let (_, comparison_evaluation) =
        evaluate(&unit, "MatchesParent", Snapshot::High, "mid");
    let fixture = FixtureContext::new();
    let comparison_reports = unit
        .compiled
        .package
        .checker_record()
        .occurrences(fixture.bounds(), fixture.storage())
        .expect("fixture occurrence ordering stays within bounds")
        .filter_map(|(_, _, location)| {
            matches!(
                &location.origin,
                filament_semantic_value::location::ExpressionOwner::StateClause {
                    clause: name,
                    ..
                } if name == "MatchesParent"
            )
            .then(|| comparison_evaluation.comparison(location))
            .flatten()
        })
        .collect::<Vec<_>>();
    assert_eq!(comparison_reports.len(), 1);
    assert_eq!(comparison_reports[0].comparison, equality);
    assert_eq!(
        super::witness_member::comparison_report_count_current("MemberAll", &[0, 600, 700]),
        0
    );
    let (observations, _) = evaluate(&unit, "MatchesParent", Snapshot::High, "mid");
    let fixture = FixtureContext::new();
    let wire_limits = fsl_foundation::identity_text::WireLimits::new(
        fixture.bounds(),
        fixture.storage(),
    );
    let mut context = fsl_replay_spine::route::route_ctx(fixture.bounds(), Default::default());
    assert_eq!(
        separate(
            &unit.compiled.package,
            "MatchesParent",
            &observations,
            &record,
            &[],
            &mut context,
            &mut comparison_owner
        )
        .unwrap(),
        SeparationOutcome::Holds
    );
    let mut missing_path = record.fixture_copy();
    missing_path.decision_path = Some(vec![occurrence(
        &unit,
        "MatchesParent",
        &[1],
        Operator::Binary,
    )]);
    assert_eq!(
        separate(
            &unit.compiled.package,
            "MatchesParent",
            &observations,
            &missing_path,
            &[],
            &mut context,
            &mut comparison_owner
        )
        .unwrap(),
        SeparationOutcome::Failed(SeparationStep::Quantifier, SeparationReason::Unmet)
    );
    let mut outside_comparison = record.fixture_copy();
    outside_comparison.deciding_comparison =
        Some(occurrence(&unit, "AtLeastParent", &[1], Operator::Binary));
    assert_eq!(
        separate(
            &unit.compiled.package,
            "MatchesParent",
            &observations,
            &outside_comparison,
            &[],
            &mut context,
            &mut comparison_owner
        )
        .unwrap(),
        SeparationOutcome::Failed(SeparationStep::Quantifier, SeparationReason::Unmet)
    );
    let mut wrong_operands = record.fixture_copy();
    wrong_operands.operands = Some([integer(600), integer(1)]);
    assert_eq!(
        separate(
            &unit.compiled.package,
            "MatchesParent",
            &observations,
            &wrong_operands,
            &[],
            &mut context,
            &mut comparison_owner
        )
        .unwrap(),
        SeparationOutcome::Failed(SeparationStep::Element, SeparationReason::Unmet)
    );
    let mut wrong_result = record.fixture_copy();
    wrong_result.deciding_element = DecidingElement::Value(Value::Boolean(true));
    assert_eq!(
        separate(
            &unit.compiled.package,
            "MatchesParent",
            &observations,
            &wrong_result,
            &[],
            &mut context,
            &mut comparison_owner
        )
        .unwrap(),
        SeparationOutcome::Failed(SeparationStep::Body, SeparationReason::Unmet)
    );
    let (selection, snapshots) = selection("MatchesParent", Snapshot::High, "mid");
    let domain = config_version_domain_document();
    let fixture = FixtureContext::new();
    let packages = fsl_model_intake::package_input(
        [domain.as_slice()],
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    let mut request = config_version_request_for(
        comparison_witness_unit_text(),
        packages,
        "comparison-witness.native",
        ClauseRunSelection::Clause(selection),
    );
    request.snapshots = snapshots;
    request.accounting = scalar_limits();
    let report = run_clause(request).expect("the comparison clause runs");
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let wire: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(
        wire["witness"]["deciding_comparison"]["node_id"],
        fsl_replay_base::id_text::node_text(equality.node(), &wire_limits).unwrap()
    );
    assert_eq!(wire["witness"]["operands"].as_array().unwrap().len(), 2);
    assert_eq!(
        wire["witness"]["decision_path"].as_array().unwrap().len(),
        2
    );
    let refuses_member = |invalid: serde_json::Value, member: &str| {
        let error =
            fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&invalid).unwrap())
                .err()
                .expect("a malformed comparison witness member is refused");
        assert!(error.to_string().contains(member), "{member}: {error}");
    };
    let mut missing_operands = wire.clone();
    missing_operands["witness"]
        .as_object_mut()
        .unwrap()
        .remove("operands");
    refuses_member(missing_operands, "operands");
    let mut one_operand = wire.clone();
    let first_operand = one_operand["witness"]["operands"][0].clone();
    one_operand["witness"]["operands"] = serde_json::json!([first_operand]);
    refuses_member(one_operand, "operands");
    let mut has_quantifier = wire.clone();
    has_quantifier["witness"]["quantifier"] = has_quantifier["witness"]["decision_path"][0].clone();
    refuses_member(has_quantifier, "quantifier");
    let fsl_replay_spine::spine::NativeRunResult::Clause(read) =
        fsl_replay_spine::spine::read_native_run_result(&bytes).unwrap()
    else {
        panic!("the report reads as a clause result");
    };
    assert!(records_equal(
        (read
            .witness(&unit.compiled.package, fixture.bounds(), fixture.storage())
            .unwrap())
        .as_ref(),
        (report.witness).as_ref(),
        &mut comparison_owner
    ));
    let replay = replay_with(
        &unit,
        "MatchesParent",
        Some(record.fixture_copy()),
        witness_source(),
    )
    .expect("the authored comparison record replays");
    let arm = witness_arm(&replay);
    assert_eq!(
        arm.settlement(),
        WitnessSettlement::ReproducedWithEvaluatedWitness
    );
    assert!(records_equal(
        arm.record(),
        Some(&record),
        &mut comparison_owner
    ));
    assert!(
        matches!(derive(&unit, "AtLeastParent", Snapshot::High, "mid"), Some((SettlementBasis::DecisiveWitness, Some(record))) if record.operands.as_ref().is_some_and(|operands| fixture_value_equal(&operands[0], &integer(600)) && fixture_value_equal(&operands[1], &integer(0))) && matches!(&record.deciding_element, DecidingElement::Value(Value::Boolean(true)))),
        "AtLeastParent over high ends at its `>=` and is a decisive witness"
    );
    // With no parent the walk ends at `present(self.parent)`, a call.
    assert_derived_fields(
        (derive(&unit, "MatchesParent", Snapshot::High, "root")).as_ref(),
        (closed()).as_ref(),
        &mut comparison_owner,
    );
    // FR-265-AC-3: `OrAll` ends at `self.versionNumber = 0`.
    assert!(
        matches!(
            derive(&unit, "OrAll", Snapshot::High, "mid"),
            Some((SettlementBasis::DecisiveCounterexample, Some(_)))
        ),
        "OrAll's walk ends at an authored `=`"
    );
}
