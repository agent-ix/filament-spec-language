// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-517 (FR-122): `crate::replay_state_clause` over FR-108's ConfigVersion
//! unit, and over TC-466 step 3's `probe` unit for the precondition. Each
//! envelope is built by hand, its clause node and `claim` occurrence taken
//! from the compiled package, with the unit's source, the domain package and
//! the observation documents in the byte provision.

use super::frame::object;
use super::frame_replay::{
    config_version_unit, packet, request, unit_for, wire, witness_source, Unit, IDENTITY,
};
use super::*;
use crate::spine::clause::StateClauseReplayResult;
use filament_exact::Identifier;
use filament_exact::NodeKey;
use filament_semantic_value::catalog::Category;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::temporal::StateClauseKind;
use fsl_replay_base::request::ReplayRequestRefusal;
use fsl_replay_base::result::{
    DisagreementCause, EvaluatedValue, InputSettlement, ReplayResult, ReplayResultVerdict,
    WitnessSettlement,
};
use fsl_replay_base::result::{ReplaySource, StateClauseCounterexample};
use fsl_replay_base::target::ReplayTarget;
use fsl_replay_base::witness::{FamilyPayload, WitnessEnvelope};
use fsl_replay_certificate_check::execute::refusal::target_member_pointer;
use fsl_replay_certificate_check::execute::refusal::{
    causes::ClauseIdentityMismatch, ReplayRefusal,
};
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
use fsl_semantics::model::observation::AdmissionFailure;
use fsl_semantics::model::observation::{ObservationForm, SnapshotValue};

fn replay_state_clause(
    wire: ReplayRequestWire,
    envelope: &WitnessEnvelope<StateClauseCounterexample>,
    limits: fsl_replay_base::bounds::ReplayLimits,
) -> Result<StateClauseReplayResult, ReplayRefusal> {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let fixture = FixtureContext::new();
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
    wire: ReplayRequestWire,
    envelope: &WitnessEnvelope<StateClauseCounterexample>,
    limits: fsl_replay_base::bounds::ReplayLimits,
) -> Result<
    Option<fsl_replay_base::result::SeparatingWitnessRecord>,
    crate::spine::clause::DerivationRefusal,
> {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let fixture = FixtureContext::new();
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

fn name(text: &str) -> Identifier {
    fsl_replay_base::test_support::fixture_identifier(text)
}

/// The `state_clause` replay target naming `clause`.
fn clause_target(clause: &str) -> ReplayTarget {
    ReplayTarget::state_clause(fsl_foundation::QualifiedName::new(vec![name(clause)]).unwrap())
}

/// `clause`'s node and `claim` occurrence in `unit`'s compiled package.
fn clause_identity(unit: &Unit, clause: &str) -> (NodeKey, OccurrenceKey) {
    let clause = unit
        .compiled
        .package
        .checked()
        .state_clause(clause)
        .expect("the clause is declared");
    let node = wire(clause.identity().clone());
    (
        node.clone(),
        OccurrenceKey::new(node, clause.claim().clone()),
    )
}

/// `occurrence` at the next ordinal of its role.
fn next_ordinal(occurrence: &OccurrenceKey) -> OccurrenceKey {
    let origin = occurrence.origin();
    let fixture = FixtureContext::new();
    OccurrenceKey::new(
        occurrence.node().clone(),
        filament_exact::Origin::construct(
            origin.role().clone(),
            origin.ordinal() + 1,
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the next occurrence origin is admitted"),
    )
}

fn assert_integer_bits_stop(stop: Option<&fsl_foundation::stop_record::StopRecord>, bound: u64) {
    let stop = stop.expect("the bounded run retains its stop");
    assert_eq!(
        stop.cause,
        fsl_foundation::stop_record::StopCause::ValueLimit
    );
    assert_eq!(stop.setting, Some("value.integer_bits"));
    assert_eq!(stop.bound, Some(bound));
    assert_eq!(
        stop.needed.as_ref().map(|needed| needed.unit),
        Some(fsl_foundation::stop_record::StopUnit::Bits)
    );
}

/// An observation's documents: what the payload names and the byte
/// provision holds.
pub(super) struct Documents {
    pub(super) observation: ClauseSelectionInput,
    /// The documents admission reads, in read order.
    pub(super) read: Vec<DocumentRef>,
    pub(super) bytes: Vec<(DocumentRef, Vec<u8>)>,
}

/// An `attemptUpdate` invocation with self `child` over `pre_objects` and
/// `post_objects`.
fn invocation(pre_objects: &[serde_json::Value], post_objects: &[serde_json::Value]) -> Documents {
    let (pre, pre_bytes) = document_ref_and_bytes("clause-pre", |label| {
        super::frame::snapshot(label, "pre", pre_objects)
    });
    let (post, post_bytes) = document_ref_and_bytes("clause-post", |label| {
        super::frame::snapshot(label, "post", post_objects)
    });
    let (invocation, invocation_bytes) = document_ref_and_bytes("clause-invocation", |label| {
        config_version_invocation_bytes(label, &pre, &post, "child")
    });
    Documents {
        observation: ClauseSelectionInput::Invocation {
            invocation: invocation.clone(),
        },
        read: vec![invocation.clone(), pre.clone(), post.clone()],
        bytes: vec![
            (invocation, invocation_bytes),
            (pre, pre_bytes),
            (post, post_bytes),
        ],
    }
}

/// changed-version: `child.versionNumber` 2 -> 3, inside the frame.
fn changed_version() -> Documents {
    invocation(
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 3, Some("root"))],
    )
}

/// unchanged-version: `child.versionNumber` stays 2.
fn unchanged_version() -> Documents {
    invocation(
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 2, Some("root"))],
    )
}

/// forbidden-parent-change: the post sets `child.parent` absent, outside
/// `attemptUpdate`'s frame (`modifies [versionNumber]`).
fn forbidden_parent_change() -> Documents {
    invocation(
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 2, None)],
    )
}

/// A current snapshot, anchor `handler validate`, self `child`, holding
/// `root` at `root_version` and `child` at `child_version` naming `root`,
/// with `config_history` marked `complete`.
fn current(identity: &str, root_version: i64, child_version: i64, complete: bool) -> Documents {
    let (snapshot, bytes) = document_ref_and_bytes(identity, |label| {
        let bytes = config_version_snapshot(label, root_version, Some(child_version));
        let mut document: serde_json::Value =
            serde_json::from_slice(&bytes).expect("the fixture is JSON");
        document["populations"][0]["complete"] = json!(complete);
        document.to_string().into_bytes()
    });
    let ClauseSelectionInput::Current {
        anchor,
        self_object,
        ..
    } = config_version_current_selection("ParentOrder", snapshot.clone(), "child").input
    else {
        unreachable!("a current selection")
    };
    Documents {
        observation: ClauseSelectionInput::Current {
            snapshot: snapshot.clone(),
            anchor,
            self_object,
        },
        read: vec![snapshot.clone()],
        bytes: vec![(snapshot, bytes)],
    }
}

/// healthy-parent: `root` 1, `child` 2 -- `ParentOrder` holds for `child`.
fn healthy_parent() -> Documents {
    current("healthy-parent", 1, 2, true)
}

/// violating-parent: `root` 3, `child` 2 -- `ParentOrder` fails for
/// `child`.
fn violating_parent() -> Documents {
    current("violating-parent", 3, 2, true)
}

/// incomplete-population: healthy-parent with `config_history` marked
/// `complete: false`.
fn incomplete_population() -> Documents {
    current("incomplete-population", 1, 2, false)
}

/// TC-466 step 3's `probe` unit: one precondition, `ReachesTarget`.
fn probe_unit() -> Unit {
    let (unit, _) = config_version_step3_unit_and_packages();
    unit_for(unit, config_version_step3_domain_document())
}

#[trace("FR-003-AC-9")]
#[test]
fn private_probe_source_keeps_format_identity() {
    let _ = probe_unit();
}

/// The chain `a -> b -> c` as `probe`'s pre state, with self `a` and
/// `target` naming `target`.
fn pre_call(target: &str) -> Documents {
    let (snapshot, bytes) = document_ref_and_bytes("chain-pre", |label| {
        config_version_step3_snapshot(label, "pre", &config_version_step3_chain_objects())
    });
    Documents {
        observation: ClauseSelectionInput::PreCall {
            snapshot: snapshot.clone(),
            self_object: Some(self_a()),
            parameters: BTreeMap::from([(name("target"), reference(target))]),
        },
        read: vec![snapshot.clone()],
        bytes: vec![(snapshot, bytes)],
    }
}

fn self_a() -> SelectedObject {
    SelectedObject {
        population: fsl_semantics::model::key::PopulationKey::decode(
            config_version_population_identity(),
        ),
        key: "a".to_owned(),
    }
}

fn reference(key: &str) -> SnapshotValue {
    SnapshotValue::reference(SelectedObject {
        population: fsl_semantics::model::key::PopulationKey::decode(
            config_version_population_identity(),
        ),
        key: key.to_owned(),
    })
}

/// One replay case: the request over `unit` with `documents` in the byte
/// provision, and the envelope for `clause` over `documents`' observation,
/// its clause node and occurrence key the compiled clause's.
pub(super) struct Case {
    unit: Unit,
    documents: Documents,
    wire: ReplayRequestWire,
    envelope: WitnessEnvelope<StateClauseCounterexample>,
}

pub(super) fn case(unit: Unit, clause: &str, documents: Documents) -> Case {
    case_with(unit, clause, documents, witness_source(), |_, _| {})
}

/// [`case`] on `source`'s arm, with `adjust` applied to the request and to
/// the envelope's clause node and occurrence key.
fn case_with(
    unit: Unit,
    clause: &str,
    documents: Documents,
    source: ReplaySource,
    adjust: impl FnOnce(&mut ReplayRequestWire, &mut (NodeKey, OccurrenceKey)),
) -> Case {
    case_targeting_with_witness(
        unit,
        clause,
        documents,
        source,
        clause_target(clause),
        clause_target(clause),
        None,
        adjust,
    )
}

fn case_with_comparison_witness(
    unit: Unit,
    clause: &str,
    documents: Documents,
    source: ReplaySource,
) -> Case {
    let witness = comparison_witness(clause, &documents);
    case_targeting_with_witness(
        unit,
        clause,
        documents,
        source,
        clause_target(clause),
        clause_target(clause),
        Some(witness),
        |_, _| {},
    )
}

/// Returns FR-265's comparison record for the same clause-run selection and
/// documents carried by a replay case.
fn comparison_witness(
    clause: &str,
    documents: &Documents,
) -> fsl_replay_base::result::SeparatingWitnessRecord {
    let selection = ClauseSelection {
        name: clause.to_owned(),
        input: documents.observation.clone(),
    };
    let mut request = config_version_request(ClauseRunSelection::Clause(selection));
    let invocation = match &documents.observation {
        ClauseSelectionInput::Invocation { invocation } => Some(invocation),
        _ => None,
    };
    for (reference, bytes) in &documents.bytes {
        if invocation == Some(reference) {
            request.invocations.insert(reference.clone(), bytes.clone());
        } else {
            request.snapshots.insert(reference.clone(), bytes.clone());
        }
    }
    run_clause(request)
        .expect("the comparison fixture reports")
        .witness
        .expect("the decisive comparison has a witness record")
}

/// [`case_with`] with the request's replay target and the envelope's given
/// (`clause` still names the clause whose identities the envelope carries).
fn case_targeting(
    unit: Unit,
    clause: &str,
    documents: Documents,
    source: ReplaySource,
    request_target: ReplayTarget,
    envelope_target: ReplayTarget,
    adjust: impl FnOnce(&mut ReplayRequestWire, &mut (NodeKey, OccurrenceKey)),
) -> Case {
    case_targeting_with_witness(
        unit,
        clause,
        documents,
        source,
        request_target,
        envelope_target,
        None,
        adjust,
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "the replay fixture independently selects the clause, documents, witness, and tampering hook"
)]
fn case_targeting_with_witness(
    unit: Unit,
    clause: &str,
    documents: Documents,
    source: ReplaySource,
    request_target: ReplayTarget,
    envelope_target: ReplayTarget,
    witness: Option<fsl_replay_base::result::SeparatingWitnessRecord>,
    adjust: impl FnOnce(&mut ReplayRequestWire, &mut (NodeKey, OccurrenceKey)),
) -> Case {
    let mut identity = clause_identity(&unit, clause);
    let function_target =
        request_target.member() == Ok(fsl_replay_base::target::TargetMember::Function);
    let mut wire = request(
        &unit.bytes,
        &unit.domain_document,
        &documents.bytes,
        request_target,
    );
    if function_target {
        wire.invocation = Some(fsl_replay_base::test_support::test_invocation_ref());
        wire.source_invocation = Some(fsl_replay_base::test_support::test_invocation_ref());
    }
    adjust(&mut wire, &mut identity);
    let payload = StateClauseCounterexample {
        observation: documents.observation.clone(),
        witness,
    };
    let (clause_node, occurrence_key) = identity;
    let fixture = FixtureContext::new();
    let envelope = WitnessEnvelope::reconstruct(
        packet(
            &unit.bytes,
            source,
            clause_node,
            occurrence_key,
            payload,
            envelope_target,
        ),
        fsl_replay_base::bounds::ReplayLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("a complete packet reconstructs");
    Case {
        unit,
        documents,
        wire,
        envelope,
    }
}

pub(super) fn replay(case: Case) -> Result<StateClauseReplayResult, ReplayRefusal> {
    replay_state_clause(
        case.wire,
        &case.envelope,
        fsl_replay_base::bounds::ReplayLimits::default(),
    )
}

pub(super) fn witness_arm(
    result: &StateClauseReplayResult,
) -> &fsl_replay_base::result::WitnessArmResult {
    match result.result() {
        ReplayResult::Witness(arm) => arm,
        ReplayResult::Input(arm) => panic!("expected the witness arm, got {arm:?}"),
        ReplayResult::ObservedTemporal(arm) => panic!("expected the witness arm, got {arm:?}"),
        ReplayResult::ModelGraph(arm) => panic!("expected the witness arm, got {arm:?}"),
        ReplayResult::ProtocolAnalysis(_) => panic!("a protocol analysis arm"),
        ReplayResult::Hybrid(_) => panic!("a hybrid arm"),
    }
}

/// Removes `reference`'s bytes from the request's byte provision.
fn without(wire: &mut ReplayRequestWire, reference: &DocumentRef) {
    super::frame_replay::withhold(wire, reference);
}

/// Replays `case` and checks it reproduced with an evaluated witness and
/// keeps the source identity, clause, envelope identities and documents
/// admitted during replay.
fn assert_reproduces_keeping_identities(case: Case, clause: &str) -> StateClauseReplayResult {
    let _unit_bytes = case.unit.bytes.clone();
    let (node, occurrence) = (
        case.envelope.clause_node().clone(),
        case.envelope.occurrence_key().clone(),
    );
    assert_eq!(
        (node.clone(), occurrence.clone()),
        clause_identity(&case.unit, clause)
    );
    let read = case.documents.read.clone();
    let result = replay(case).expect("the replay settles");
    let arm = witness_arm(&result);
    assert!(
        arm.stop().is_none(),
        "no evaluation stop was injected: {arm:?}"
    );
    assert_eq!(
        arm.settlement(),
        WitnessSettlement::ReproducedWithEvaluatedWitness,
        "{arm:?}"
    );
    assert_eq!(arm.category(), Category::Violation);
    assert_eq!(arm.value(), Some(EvaluatedValue::Boolean(false)));
    assert_eq!(result.source().identity(), IDENTITY);
    assert_eq!(result.clause().render_double_colon(), clause);
    assert_eq!(result.clause_node().clone(), node);
    assert_eq!(result.occurrence_key(), &occurrence);
    assert_eq!(result.documents(), &read[..]);
    result
}

/// TC-517 step 1 (FR-122-AC-1): `VersionUnchanged` over changed-version on
/// a `Witness`-arm envelope reproduces with an evaluated witness, keeping
/// the invocation and both snapshots.
#[trace("TC-517", "FR-122-AC-1", "FSpec-V1-EXPR-020")]
#[test]
fn a_violated_postcondition_reproduces_keeping_its_identities() {
    let mut comparison_owner = fixture_output_owner();
    let documents = changed_version();
    let expected = comparison_witness("VersionUnchanged", &documents);
    let result = assert_reproduces_keeping_identities(
        case_with_comparison_witness(
            config_version_unit(),
            "VersionUnchanged",
            documents,
            witness_source(),
        ),
        "VersionUnchanged",
    );
    assert!(super::witness::records_equal(
        witness_arm(&result).record(),
        Some(&expected),
        &mut comparison_owner
    ));
    assert_eq!(result.documents().len(), 3);
}

/// FR-268-AC-1: the same payload and comparison record on an `Input`-arm
/// envelope reproduces without a witness record in the result.
#[trace("TC-517", "FR-122-AC-1")]
#[test]
fn an_input_arm_envelope_reproduces_without_a_witness() {
    let documents = changed_version();
    let read = documents.read.clone();
    let case = case_with_comparison_witness(
        config_version_unit(),
        "VersionUnchanged",
        documents,
        ReplaySource::Input(Vec::new()),
    );
    let _unit_bytes = case.unit.bytes.clone();
    let (node, occurrence) = clause_identity(&case.unit, "VersionUnchanged");
    let result = replay(case).expect("the replay settles");
    let ReplayResult::Input(arm) = result.result() else {
        panic!("expected the input arm, got {:?}", result.result());
    };
    assert_eq!(arm.settlement(), InputSettlement::ReproducedWithoutWitness);
    assert_eq!(arm.value(), Some(EvaluatedValue::Boolean(false)));
    assert_eq!(result.clause().render_double_colon(), "VersionUnchanged");
    assert_eq!(result.clause_node().clone(), node);
    assert_eq!(result.occurrence_key(), &occurrence);
    assert_eq!(result.documents(), &read[..]);
}

/// FR-122-AC-1: a state-clause envelope yields its owned FR-072 result when consumed.
#[trace("TC-517", "FR-122-AC-1")]
#[test]
fn a_state_clause_result_can_be_consumed_for_its_owned_replay_result() {
    let result = replay(case_with_comparison_witness(
        config_version_unit(),
        "VersionUnchanged",
        changed_version(),
        witness_source(),
    ))
    .expect("the replay settles");
    assert!(matches!(result.result(), ReplayResult::Witness(_)));

    let ReplayResult::Witness(arm) = result.into_result() else {
        panic!("expected the consumed witness result");
    };
    assert_eq!(
        arm.settlement(),
        WitnessSettlement::ReproducedWithEvaluatedWitness
    );
    assert_eq!(arm.category(), Category::Violation);
}

/// TC-517 step 1 (FR-122-AC-1): `ParentOrder` over violating-parent's
/// current snapshot (anchor `handler validate`, self `child`) reproduces,
/// keeping the one snapshot.
#[trace("TC-517", "FR-122-AC-1", "FSpec-V1-EXPR-018")]
#[test]
fn a_violated_invariant_reproduces_keeping_its_snapshot() {
    let mut comparison_owner = fixture_output_owner();
    let documents = violating_parent();
    let expected = comparison_witness("ParentOrder", &documents);
    let result = assert_reproduces_keeping_identities(
        case_with_comparison_witness(
            config_version_unit(),
            "ParentOrder",
            documents,
            witness_source(),
        ),
        "ParentOrder",
    );
    assert!(super::witness::records_equal(
        witness_arm(&result).record(),
        Some(&expected),
        &mut comparison_owner
    ));
    assert_eq!(result.documents().len(), 1);
}

/// `result`'s witness arm settled `inconclusive`, `Verdicts`, `violation`
/// proved and `success` replayed, with the evaluated `true` and no FR-351
/// record.
fn assert_inconclusive_by_verdicts(result: &StateClauseReplayResult) {
    let mut comparison_owner = fixture_output_owner();
    let arm = witness_arm(result);
    assert_eq!(arm.settlement(), WitnessSettlement::Inconclusive);
    assert!(super::witness::disagreements_equal(
        arm.disagreement(),
        Some(&DisagreementCause::Verdicts {
            proved: ReplayResultVerdict::from_category(Category::Violation),
            replayed: ReplayResultVerdict::from_category(Category::Success),
        }),
        &mut comparison_owner
    ));
    assert_eq!(arm.value(), Some(EvaluatedValue::Boolean(true)));
    assert!(
        arm.record().is_none(),
        "a disagreement carries no decisive record"
    );
}

/// TC-517 step 2 (FR-122-AC-2): `VersionUnchanged` over unchanged-version
/// holds: `inconclusive`, `Verdicts`.
#[trace("TC-517", "FR-122-AC-2", "FSpec-V1-EXPR-020")]
#[test]
fn a_holding_postcondition_is_inconclusive_by_verdicts() {
    let result = replay(case(
        config_version_unit(),
        "VersionUnchanged",
        unchanged_version(),
    ))
    .expect("the replay settles");
    assert_inconclusive_by_verdicts(&result);
}

/// TC-517 step 2 (FR-122-AC-2): `ParentOrder` over healthy-parent holds:
/// `inconclusive`, `Verdicts`.
#[trace("TC-517", "FR-122-AC-2", "FSpec-V1-EXPR-018")]
#[test]
fn a_holding_invariant_is_inconclusive_by_verdicts() {
    let result = replay(case(config_version_unit(), "ParentOrder", healthy_parent()))
        .expect("the replay settles");
    assert_inconclusive_by_verdicts(&result);
}

/// TC-517 step 2 (FR-122-AC-2): a bounded evaluator stop leaves no value and
/// makes the replay inconclusive.
#[trace("TC-517", "FR-122-AC-2")]
#[test]
fn a_search_stopped_evaluation_is_inconclusive_with_no_value() {
    let mut comparison_owner = fixture_output_owner();
    let result = replay(case_with(
        config_version_unit(),
        "ParentOrder",
        violating_parent(),
        witness_source(),
        |wire, _| wire.value_limits.integer_bits = 0,
    ))
    .expect("the replay settles");
    let arm = witness_arm(&result);
    assert_eq!(arm.settlement(), WitnessSettlement::Inconclusive);
    assert!(super::witness::disagreements_equal(
        arm.disagreement(),
        Some(&DisagreementCause::NoValue {
            proved: ReplayResultVerdict::from_category(Category::Violation),
            replayed: ReplayResultVerdict::from_category(Category::Incomplete),
        }),
        &mut comparison_owner
    ));
    assert_eq!(arm.value(), None);
    assert!(arm.record().is_none());
    assert_integer_bits_stop(arm.stop(), 0);
}

/// The refusal a stale identity gives, over changed-version with `adjust`
/// applied to the envelope's identities; with its invocation removed from
/// the provision when `drop_invocation`.
fn stale_identity(
    drop_invocation: bool,
    adjust: impl FnOnce(&mut (NodeKey, OccurrenceKey)),
) -> ReplayRefusal {
    let documents = changed_version();
    let invocation = documents.read[0].clone();
    replay(case_with(
        config_version_unit(),
        "VersionUnchanged",
        documents,
        witness_source(),
        |wire, identity| {
            adjust(identity);
            if drop_invocation {
                without(wire, &invocation);
            }
        },
    ))
    .unwrap_err()
}

fn assert_content_mismatch(refusal: &ReplayRefusal) {
    assert_eq!(refusal.code(), fsl_foundation::Code::StaleDependency);
    assert!(
        refusal
            .to_string()
            .starts_with("stale_dependency/content-mismatch"),
        "{refusal}"
    );
}

/// TC-517 step 3 (FR-122-AC-3): an envelope whose `clause_node` is
/// `ParentOrder`'s node refuses `stale_dependency`/`content-mismatch`
/// naming both nodes, and so does one whose occurrence key is also at
/// ordinal 1 (the node goes first); each again with the invocation absent
/// from the provision, so no document was admitted.
#[trace("TC-517", "FR-122-AC-3")]
#[test]
fn a_stale_clause_node_refuses_naming_both_nodes_before_admission() {
    let unit = config_version_unit();
    let (parent_order, _) = clause_identity(&unit, "ParentOrder");
    let (version_unchanged, _) = clause_identity(&unit, "VersionUnchanged");
    assert_ne!(parent_order, version_unchanged);
    for drop_invocation in [false, true] {
        for bump_occurrence in [false, true] {
            let refusal = stale_identity(drop_invocation, |(node, occurrence)| {
                *node = parent_order.clone();
                if bump_occurrence {
                    *occurrence = next_ordinal(occurrence);
                }
            });
            assert!(
                matches!(
                    &refusal,
                    ReplayRefusal::ClauseIdentity(mismatch)
                        if **mismatch == ClauseIdentityMismatch::Node {
                            envelope: parent_order.clone(),
                            recompiled: version_unchanged.clone(),
                        }
                ),
                "{refusal:?}"
            );
            assert_content_mismatch(&refusal);
        }
    }
}

/// TC-517 step 3 (FR-122-AC-3): an envelope whose occurrence key alone is
/// at ordinal 1 refuses naming both occurrences, with and without the
/// invocation in the provision.
#[trace("TC-517", "FR-122-AC-3")]
#[test]
fn a_stale_occurrence_refuses_naming_both_occurrences_before_admission() {
    let (_, recompiled) = clause_identity(&config_version_unit(), "VersionUnchanged");
    let stale = next_ordinal(&recompiled);
    for drop_invocation in [false, true] {
        let refusal = stale_identity(drop_invocation, |(_, occurrence)| {
            *occurrence = next_ordinal(occurrence);
        });
        assert!(
            matches!(
                &refusal,
                ReplayRefusal::ClauseIdentity(mismatch)
                    if **mismatch == ClauseIdentityMismatch::Occurrence {
                        envelope: stale.clone(),
                        recompiled: recompiled.clone(),
                    }
            ),
            "{refusal:?}"
        );
        assert_content_mismatch(&refusal);
    }
}

/// TC-517 step 3 (FR-122-AC-3): a request `state_clause` naming `Absent`,
/// and one naming the function `sameIdentity`, each refuse
/// `missing_declaration`/`missing-name`.
#[trace("TC-517", "FR-122-AC-3")]
#[test]
fn a_clause_naming_no_state_clause_refuses_missing_name() {
    for missing in ["Absent", "sameIdentity"] {
        let case = case_targeting(
            config_version_unit(),
            "VersionUnchanged",
            changed_version(),
            witness_source(),
            clause_target(missing),
            clause_target(missing),
            |_, _| {},
        );
        let refusal = replay(case).unwrap_err();
        assert!(
            matches!(&refusal, ReplayRefusal::UnknownClause { clause, .. }
                if clause.render_dotted() == missing),
            "{refusal:?}"
        );
        assert_eq!(refusal.code(), fsl_foundation::Code::MissingDeclaration);
        assert!(refusal
            .to_string()
            .starts_with("missing_declaration/missing-name"));
    }
}

/// TC-517 step 4 (FR-122-AC-4): `ReachesTarget` over the chain's pre state
/// with `self` `a` and `target` `a` (`a` does not reach itself) reproduces,
/// holding the one pre snapshot, no post snapshot, and `self` `a` and
/// `target` `a` as the values it reproduced.
#[trace("TC-517", "FR-122-AC-4", "FSpec-V1-EXPR-019")]
#[test]
fn a_violated_precondition_reproduces_over_its_pre_call_state() {
    let result = assert_reproduces_keeping_identities(
        case(probe_unit(), "ReachesTarget", pre_call("a")),
        "ReachesTarget",
    );
    let [snapshot] = result.documents() else {
        panic!("one document: {:?}", result.documents());
    };
    assert_eq!(snapshot.identity, "chain-pre");
    let ClauseSelectionInput::PreCall {
        self_object,
        parameters,
        ..
    } = result.observation()
    else {
        panic!("a pre-call observation: {:?}", result.observation());
    };
    assert_eq!(self_object, &Some(self_a()));
    assert_eq!(
        parameters,
        &BTreeMap::from([(name("target"), reference("a"))])
    );
}

/// TC-517 step 4 (FR-122-AC-4): with `target` `c` the precondition holds:
/// `inconclusive`, `Verdicts`.
#[trace("TC-517", "FR-122-AC-4", "FSpec-V1-EXPR-019")]
#[test]
fn a_holding_precondition_is_inconclusive_by_verdicts() {
    let result =
        replay(case(probe_unit(), "ReachesTarget", pre_call("c"))).expect("the replay settles");
    assert_inconclusive_by_verdicts(&result);
}

/// Replays `clause` of `unit` over `documents`, once with its documents in
/// the provision and once without, and checks both refuse
/// `wrong_snapshot`/`wrong-observation` naming `kind` and `form`.
fn assert_wrong_observation(
    unit: fn() -> Unit,
    clause: &str,
    documents: fn() -> Documents,
    kind: StateClauseKind,
    form: ObservationForm,
) {
    for drop_documents in [false, true] {
        let supplied = documents();
        let read = supplied.read.clone();
        let refusal = replay(case_with(
            unit(),
            clause,
            supplied,
            witness_source(),
            |wire, _| {
                if drop_documents {
                    for reference in &read {
                        without(wire, reference);
                    }
                }
            },
        ))
        .unwrap_err();
        assert!(
            matches!(&refusal, ReplayRefusal::WrongObservation { kind: k, form: f }
                if *k == kind && *f == form),
            "{refusal:?}"
        );
        assert_eq!(refusal.code(), fsl_foundation::Code::WrongSnapshot);
        assert!(refusal
            .to_string()
            .starts_with("wrong_snapshot/wrong-observation"));
    }
}

/// The `probe` invocation over the chain, self `a`, `target` `c`.
fn probe_invocation() -> Documents {
    let documents = probe_documents(&config_version_step3_chain_objects(), "a", "c");
    let mut bytes: Vec<(DocumentRef, Vec<u8>)> = Vec::new();
    let mut read = vec![documents.invocation.clone()];
    for (key, document) in documents.invocations.iter().chain(&documents.snapshots) {
        let reference = key.clone();
        if *key != documents.invocation {
            read.push(reference.clone());
        }
        bytes.push((reference, document.clone()));
    }
    Documents {
        observation: ClauseSelectionInput::Invocation {
            invocation: documents.invocation,
        },
        read,
        bytes,
    }
}

/// A pre-call observation for `VersionUnchanged` over changed-version's
/// pre snapshot, self `child`.
fn version_unchanged_pre_call() -> Documents {
    let changed = changed_version();
    let (pre, pre_bytes) = changed.bytes[1].clone();
    Documents {
        observation: ClauseSelectionInput::PreCall {
            snapshot: pre.clone(),
            self_object: Some(SelectedObject {
                population: fsl_semantics::model::key::PopulationKey::decode(
                    config_version_population_identity(),
                ),
                key: "child".to_owned(),
            }),
            parameters: BTreeMap::new(),
        },
        read: vec![pre.clone()],
        bytes: vec![(pre, pre_bytes)],
    }
}

/// TC-517 step 4 (FR-122-AC-4): an observation form that is not the
/// clause kind's refuses `wrong_snapshot`/`wrong-observation` before any
/// admission: `ReachesTarget` with an `Invocation`, `VersionUnchanged` with
/// a `PreCall`, and `VersionUnchanged` with a `Current` over healthy-parent
/// -- each the same with its documents absent from the provision.
#[trace("TC-517", "FR-122-AC-4")]
#[test]
fn an_observation_form_other_than_the_clause_kinds_refuses_before_admission() {
    assert_wrong_observation(
        probe_unit,
        "ReachesTarget",
        probe_invocation,
        StateClauseKind::Precondition,
        ObservationForm::Invocation,
    );
    assert_wrong_observation(
        config_version_unit,
        "VersionUnchanged",
        version_unchanged_pre_call,
        StateClauseKind::Postcondition,
        ObservationForm::PreCall,
    );
    assert_wrong_observation(
        config_version_unit,
        "VersionUnchanged",
        healthy_parent,
        StateClauseKind::Postcondition,
        ObservationForm::Current,
    );
}

/// TC-517 step 5 (FR-122-AC-5): `VersionUnchanged` over
/// forbidden-parent-change refuses with FR-106's `frame_violation`/
/// `unauthorized-change` record naming `child` and `parent`.
#[trace("TC-517", "FR-122-AC-5")]
#[test]
fn a_frame_violating_invocation_refuses_with_the_admission_record() {
    let refusal = replay(case(
        config_version_unit(),
        "VersionUnchanged",
        forbidden_parent_change(),
    ))
    .unwrap_err();
    let ReplayRefusal::Admission(AdmissionFailure::Refused(record)) = &refusal else {
        panic!("expected a refused admission, got {refusal:?}");
    };
    assert_eq!(record.catalog.code(), "frame_violation");
    assert_eq!(record.catalog.cause(), "unauthorized-change");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("child")
    );
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("parent")
    );
}

/// TC-517 step 5 (FR-122-AC-5): changed-version with its pre snapshot
/// absent from the provision refuses with FR-106's
/// `unavailable_observation` record.
#[trace("TC-517", "FR-122-AC-5")]
#[test]
fn an_absent_pre_snapshot_refuses_with_the_admission_record() {
    let documents = changed_version();
    let pre = documents.read[1].clone();
    let refusal = replay(case_with(
        config_version_unit(),
        "VersionUnchanged",
        documents,
        witness_source(),
        |wire, _| without(wire, &pre),
    ))
    .unwrap_err();
    let ReplayRefusal::Admission(AdmissionFailure::Incomplete(record)) = &refusal else {
        panic!("expected an incomplete admission, got {refusal:?}");
    };
    assert_eq!(record.catalog.code(), "unavailable_observation");
    assert_eq!(record.catalog.cause(), "missing-required-artifact");
    assert_eq!(refusal.code().as_str(), record.catalog.code());
}

/// TC-517 step 5 (FR-122-AC-5): `ParentOrder` over incomplete-population's
/// snapshot refuses with FR-106's `Incomplete` `incomplete_population`/
/// `incomplete-scope` record.
#[trace("TC-517", "FR-122-AC-5")]
#[test]
fn an_incomplete_population_refuses_with_the_incomplete_record() {
    let refusal = replay(case(
        config_version_unit(),
        "ParentOrder",
        incomplete_population(),
    ))
    .unwrap_err();
    let ReplayRefusal::Admission(AdmissionFailure::Incomplete(record)) = &refusal else {
        panic!("expected an incomplete admission, got {refusal:?}");
    };
    assert_eq!(record.catalog.code(), "incomplete_population");
    assert_eq!(record.catalog.cause(), "incomplete-scope");
}

/// TC-517 step 6 (FR-122-AC-6): replaying step 1's `VersionUnchanged`
/// envelope twice gives equal results. `StateClauseCounterexample:
/// FamilyPayload`, the envelope carries it as its generic parameter, and a
/// payload's observation is one of the three forms.
#[trace("TC-517", "FR-122-AC-6")]
#[test]
fn replaying_one_envelope_twice_gives_equal_results() {
    fn family_payload<P: FamilyPayload>(envelope: &WitnessEnvelope<P>) -> &P {
        envelope.family_payload()
    }
    let first = case(config_version_unit(), "VersionUnchanged", changed_version());
    assert_eq!(
        family_payload(&first.envelope).observation.form(),
        ObservationForm::Invocation
    );
    let second = case(config_version_unit(), "VersionUnchanged", changed_version());
    let first = replay(first).unwrap();
    let second = replay(second).unwrap();
    let mut result_owner = fixture_output_owner();
    assert_eq!(first.source(), second.source());
    assert_eq!(first.package_name(), second.package_name());
    assert_eq!(first.clause(), second.clause());
    assert_eq!(first.clause_node(), second.clause_node());
    assert_eq!(first.occurrence_key(), second.occurrence_key());
    assert_eq!(first.observation(), second.observation());
    assert_eq!(first.documents(), second.documents());
    assert!(first.range_violations().is_empty());
    assert!(second.range_violations().is_empty());
    super::witness::assert_replay_witness_fields(
        first.result(),
        second.result(),
        &mut result_owner,
    );
    let forms: Vec<ObservationForm> = [
        healthy_parent().observation,
        pre_call("a").observation,
        changed_version().observation,
    ]
    .iter()
    .map(ClauseSelectionInput::form)
    .collect();
    assert_eq!(
        forms,
        [
            ObservationForm::Current,
            ObservationForm::PreCall,
            ObservationForm::Invocation
        ]
    );
}

/// TC-517 step 6 (FR-122-AC-6): the payload names no clause. An exhaustive
/// destructure naming only `observation` and `witness` compiles, so a
/// clause member added back fails here.
#[trace("TC-517", "FR-122-AC-6")]
#[test]
fn the_payload_has_no_member_naming_the_clause() {
    let case = case(config_version_unit(), "VersionUnchanged", changed_version());
    let StateClauseCounterexample {
        observation,
        witness,
    } = case.envelope.family_payload();
    assert_eq!(observation.form(), ObservationForm::Invocation);
    assert!(witness.is_none());
}

/// TC-517 step 8 (FR-122-AC-8): over the changed-version `VersionUnchanged`
/// envelope, a request target that is a function or a frame operation
/// refuses `invalid_runtime_input`/`unknown-member` at that member's
/// pointer, naming `replay_state_clause` and `state_clause` (check 1
/// precedes check 2, though each target also differs from the envelope's),
/// and a `state_clause` request against a `ParentOrder` envelope refuses
/// `stale_dependency`/`content-mismatch` naming both targets. Each refusal
/// is unchanged when the request's source does not compile, and becomes the
/// byte-provision refusal when the source's entry is removed.
#[trace("TC-517", "FR-122-AC-8")]
#[test]
fn a_replay_target_the_entry_does_not_read_refuses_before_the_recompile() {
    #[derive(Clone, Copy)]
    enum Source {
        Compiles,
        DoesNotCompile,
        EntryRemoved,
    }
    let function = ReplayTarget::function(
        fsl_foundation::QualifiedName::new(vec![name("sameIdentity")]).unwrap(),
        Some(fsl_replay_base::target::test_key()),
    );
    let frame = ReplayTarget::FrameOperation(fsl_replay_base::target::FrameOperation {
        object: fsl_foundation::QualifiedName::new(vec![name("Config"), name("ConfigVersion")])
            .unwrap(),
        operation: name("attemptUpdate"),
    });
    let own = clause_target("VersionUnchanged");
    let other = clause_target("ParentOrder");
    let cases = [(function, own.clone()), (frame, own.clone()), (own, other)];
    for (request_target, envelope_target) in cases {
        for source in [
            Source::Compiles,
            Source::DoesNotCompile,
            Source::EntryRemoved,
        ] {
            let unit = config_version_unit();
            let documents = changed_version();
            let refusal = replay(case_targeting(
                unit,
                "VersionUnchanged",
                documents,
                witness_source(),
                request_target.clone(),
                envelope_target.clone(),
                |wire, _| match source {
                    Source::Compiles => {}
                    Source::DoesNotCompile => {
                        wire.byte_provision[0].2 = b"this is not an FSL unit\n".to_vec();
                    }
                    Source::EntryRemoved => wire.byte_provision.clear(),
                },
            ))
            .unwrap_err();
            if matches!(source, Source::EntryRemoved) {
                assert!(
                    matches!(
                        &refusal,
                        ReplayRefusal::Request(
                            ReplayRequestRefusal::IncompleteByteProvision { .. }
                        )
                    ),
                    "{refusal:?}"
                );
                assert_eq!(refusal.code(), fsl_foundation::Code::MissingImport);
                continue;
            }
            match (&request_target, &refusal) {
                (
                    ReplayTarget::Declaration {
                        kind: fsl_replay_base::target::NamedKind::Function,
                        ..
                    }
                    | ReplayTarget::FrameOperation(_),
                    ReplayRefusal::WrongReplayTarget {
                        target,
                        entry,
                        member,
                    },
                ) => {
                    assert_eq!(**target, request_target);
                    assert_eq!(
                        *entry,
                        fsl_replay_base::target::ReplayEntry::ReplayStateClause
                    );
                    assert_eq!(*member, fsl_replay_base::target::TargetMember::StateClause);
                    assert_eq!(refusal.code(), fsl_foundation::Code::InvalidRuntimeInput);
                    assert_eq!(refusal.cause(), Some("unknown-member"));
                    assert_eq!(
                        target_member_pointer(target),
                        match request_target {
                            ReplayTarget::Declaration { .. } => "/replay/function",
                            _ => "/replay/frame_operation",
                        }
                    );
                }
                (
                    ReplayTarget::Declaration {
                        kind: fsl_replay_base::target::NamedKind::StateClause,
                        ..
                    },
                    ReplayRefusal::TargetMismatch { request, envelope },
                ) => {
                    assert_eq!(**request, request_target);
                    assert_eq!(**envelope, envelope_target);
                    assert_content_mismatch(&refusal);
                }
                _ => panic!("unexpected refusal for {request_target:?}: {refusal:?}"),
            }
        }
    }
}

/// FR-122-AC-7: the post-state range violations of `result` as `(object
/// key, field, lower, upper, observed)`.
fn range_violations(
    result: &StateClauseReplayResult,
) -> Vec<(String, String, String, String, String)> {
    result
        .range_violations()
        .iter()
        .map(|violation| {
            (
                violation.object.object().as_str().to_owned(),
                violation.field.name.clone(),
                violation.range.lower().fixture_to_string(),
                violation.range.upper().fixture_to_string(),
                violation.observed.as_ref().fixture_to_string(),
            )
        })
        .collect()
}

/// TC-517 step 7 (FR-122-AC-7): the wrapping debit. `child.versionNumber`
/// goes from 0 to a native post-state of -1 outside `Int[0, 1000]`. The
/// replay admits -1 exactly, reproduces a violation, and names `child`,
/// `versionNumber`, `[0, 1000]` and -1. `VersionUnchanged` evaluates `false`
/// on the exact -1; clamped to 0 it would hold.
#[trace("TC-517", "FR-122-AC-7")]
#[test]
fn an_out_of_range_post_state_value_reproduces_as_a_violation_naming_its_range() {
    let wrapping_debit = invocation(
        &[object("root", 1, None), object("child", 0, Some("root"))],
        &[object("root", 1, None), object("child", -1, Some("root"))],
    );
    let result = replay(case(
        config_version_unit(),
        "VersionUnchanged",
        wrapping_debit,
    ))
    .expect("the replay settles");
    let arm = witness_arm(&result);
    assert_eq!(
        arm.settlement(),
        WitnessSettlement::ReproducedWithEvaluatedWitness
    );
    assert_eq!(arm.category(), Category::Violation);
    assert_eq!(arm.value(), Some(EvaluatedValue::Boolean(false)));
    assert_eq!(
        range_violations(&result),
        [(
            "child".to_owned(),
            "versionNumber".to_owned(),
            "0".to_owned(),
            "1000".to_owned(),
            "-1".to_owned()
        )]
    );
}

/// TC-517 step 7 (FR-122-AC-7): an out-of-range post-state value the clause
/// does not read still settles a violation: `root.versionNumber` goes to
/// 1001 while `child` is unchanged, so `VersionUnchanged` holds over the
/// exact values, and the result reproduces with the evaluated `true` and
/// names `root`.
#[trace("TC-517", "FR-122-AC-7")]
#[test]
fn an_out_of_range_post_state_value_violates_even_when_the_clause_holds() {
    let root_overflows = invocation(
        &[object("root", 1000, None), object("child", 2, Some("root"))],
        &[object("root", 1001, None), object("child", 2, Some("root"))],
    );
    let result = replay(case(
        config_version_unit(),
        "VersionUnchanged",
        root_overflows,
    ))
    .expect("the replay settles");
    let arm = witness_arm(&result);
    assert_eq!(
        arm.settlement(),
        WitnessSettlement::ReproducedWithEvaluatedWitness
    );
    assert_eq!(arm.category(), Category::Violation);
    assert_eq!(arm.value(), Some(EvaluatedValue::Boolean(true)));
    assert_eq!(
        range_violations(&result),
        [(
            "root".to_owned(),
            "versionNumber".to_owned(),
            "0".to_owned(),
            "1000".to_owned(),
            "1001".to_owned()
        )]
    );
}

/// FR-269-AC-8: post-state range violations precede both true and false
/// clause outcomes in the public witness derivation entry.
#[trace("TC-3121", "FR-269-AC-8")]
#[test]
fn public_witness_derivation_refuses_out_of_range_post_state_before_clause_truth() {
    for (pre, post) in [
        (
            vec![object("root", 1, None), object("child", 0, Some("root"))],
            vec![object("root", 1, None), object("child", -1, Some("root"))],
        ),
        (
            vec![object("root", 1000, None), object("child", 2, Some("root"))],
            vec![object("root", 1001, None), object("child", 2, Some("root"))],
        ),
    ] {
        let case = case(
            config_version_unit(),
            "VersionUnchanged",
            invocation(&pre, &post),
        );
        let refusal = derive_state_clause_witness(
            case.wire,
            &case.envelope,
            fsl_replay_base::bounds::ReplayLimits::default(),
        )
        .expect_err("an out-of-range post value takes precedence over clause truth");
        assert_eq!(
            refusal.code(),
            fsl_foundation::diagnostic::Code::InvalidRuntimeInput.as_str()
        );
        assert_eq!(refusal.cause(), Some("invalid-value"));
        assert_eq!(
            refusal.pointer().as_deref(),
            Some("/family_payload/observation")
        );
        assert!(matches!(
            refusal,
            crate::spine::clause::DerivationRefusal::RangeViolation(violations) if violations.len() == 1
        ));
    }
}

/// TC-517 step 7 (FR-122-AC-7): an out-of-range pre-state value is still an
/// input defect, refused `invalid_runtime_input`/`invalid-value` naming
/// `child` and `versionNumber`, whatever the post-state holds.
#[trace("TC-517", "FR-122-AC-7")]
#[test]
fn an_out_of_range_pre_state_value_still_refuses() {
    let bad_pre = invocation(
        &[object("root", 1, None), object("child", 1001, Some("root"))],
        &[object("root", 1, None), object("child", 2, Some("root"))],
    );
    let refusal = replay(case(config_version_unit(), "VersionUnchanged", bad_pre)).unwrap_err();
    let ReplayRefusal::Admission(AdmissionFailure::Refused(record)) = &refusal else {
        panic!("expected a refused admission, got {refusal:?}");
    };
    assert_eq!(record.catalog.code(), "invalid_runtime_input");
    assert_eq!(record.catalog.cause(), "invalid-value");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("child")
    );
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("versionNumber")
    );
}

/// TC-517 step 7 (FR-122-AC-7): an in-range post-state settles as before and
/// reports no range violation.
#[trace("TC-517", "FR-122-AC-7")]
#[test]
fn an_in_range_post_state_reports_no_range_violation() {
    let mut comparison_owner = fixture_output_owner();
    let documents = changed_version();
    let expected = comparison_witness("VersionUnchanged", &documents);
    let result = assert_reproduces_keeping_identities(
        case_with_comparison_witness(
            config_version_unit(),
            "VersionUnchanged",
            documents,
            witness_source(),
        ),
        "VersionUnchanged",
    );
    assert!(super::witness::records_equal(
        witness_arm(&result).record(),
        Some(&expected),
        &mut comparison_owner
    ));
    assert!(result.range_violations().is_empty());
    let holding = replay(case(
        config_version_unit(),
        "VersionUnchanged",
        unchanged_version(),
    ))
    .expect("the replay settles");
    assert!(holding.range_violations().is_empty());
    assert_inconclusive_by_verdicts(&holding);
}

/// TC-517 step 7 (FR-122-AC-7): the range violation is retained as the
/// witness even when a value bound stops evaluation before it produces a
/// value. Eleven bits admit every observed value and the declared range; the
/// clause's first operand, 4096, needs thirteen.
#[trace("TC-517", "FR-122-AC-7")]
#[test]
fn a_range_violation_settles_even_when_a_value_bound_stops_evaluation() {
    let (text, _) = config_version_unit_and_packages();
    let text = text.replacen(
        "self.versionNumber = pre(self.versionNumber)",
        "self.versionNumber < 4096 and self.versionNumber = pre(self.versionNumber)",
        1,
    );
    for source in [witness_source(), ReplaySource::Input(Vec::new())] {
        let wrapping_debit = invocation(
            &[object("root", 1, None), object("child", 0, Some("root"))],
            &[object("root", 1, None), object("child", -1, Some("root"))],
        );
        let result = replay(case_with(
            unit_for(text.clone(), config_version_domain_document()),
            "VersionUnchanged",
            wrapping_debit,
            source,
            |wire, _| wire.value_limits.integer_bits = 11,
        ))
        .expect("the replay settles");
        let (category, value, reproduced) = match result.result() {
            ReplayResult::Witness(arm) => {
                assert_integer_bits_stop(arm.stop(), 11);
                (
                    arm.category(),
                    arm.value(),
                    arm.settlement() == WitnessSettlement::ReproducedWithEvaluatedWitness,
                )
            }
            ReplayResult::Input(arm) => {
                assert_integer_bits_stop(arm.stop(), 11);
                (
                    arm.category(),
                    arm.value(),
                    arm.settlement() == InputSettlement::ReproducedWithoutWitness,
                )
            }
            ReplayResult::ObservedTemporal(_) => panic!("state-clause replay returned temporal"),
            ReplayResult::ModelGraph(_) => {
                panic!("state-clause replay returned a state-graph result")
            }
            ReplayResult::ProtocolAnalysis(_) => {
                panic!("state-clause replay returned a protocol analysis result")
            }
            ReplayResult::Hybrid(_) => {
                panic!("state-clause replay returned a hybrid result")
            }
        };
        assert!(reproduced);
        assert_eq!(category, Category::Violation);
        assert_eq!(value, None);
        assert_eq!(range_violations(&result).len(), 1);
    }
}
