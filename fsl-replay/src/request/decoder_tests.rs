// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request decoding tests owned by the upper decoder.

use super::*;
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

use crate::bounds::DEFAULT_INPUT_BYTES;
use crate::limits::spine_limits::is_replay_wire_stage_setting;
use crate::target::ReplayTargetMembers;
use filament_exact::Identifier;
use filament_semantic_value::provenance::OccurrenceKey as OccurrenceKeyForTest;
use fsl_foundation::{QualifiedName, Setting};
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
        package: raw_package_descriptor("fixture", &[("registry".to_owned(), "pkg-a".to_owned())]),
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
    let base = super::measured_encoded_bytes(&without_observation);

    let authority = "observation-authority".to_owned();
    let identity = "observation-identity".to_owned();
    let mut with_observation = without_observation;
    with_observation.observation = Some(ObservationIdentity {
        authority: authority.clone(),
        identity: identity.clone(),
    });

    let measured = super::measured_encoded_bytes(&with_observation);
    assert_eq!(
        measured,
        base.saturating_add(authority.len())
            .saturating_add(identity.len())
    );

    let bound = u64::try_from(measured - 1).expect("fixture size fits the configured bound");
    let actual = u128::try_from(measured).expect("fixture size fits the measured count");
    let Err(ReplayRequestRefusal::BoundExceeded(refusal)) = super::decode(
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
    let valid = super::decode(wire(1), crate::ReplayLimits::default())
        .expect("a function request with the source-selected invocation identity decodes");
    assert_eq!(valid.invocation(), Some(&crate::test_invocation_ref()));
    assert_eq!(
        valid.source_invocation(),
        Some(&crate::test_invocation_ref())
    );
    let round_trip = super::to_wire(&valid).expect("external request target converts");
    assert_eq!(round_trip.invocation, Some(crate::test_invocation_ref()));
    assert_eq!(
        round_trip.source_invocation,
        Some(crate::test_invocation_ref())
    );

    let mut missing_source = wire(1);
    missing_source.source_invocation = None;
    assert!(matches!(
        super::decode(missing_source, crate::ReplayLimits::default()),
        Err(ReplayRequestRefusal::InvocationIdentity {
            pointer: "/replay/source/invocation",
            cause: InvocationIdentityCause::Missing,
        })
    ));

    let mut missing_request = wire(1);
    missing_request.invocation = None;
    assert!(matches!(
        super::decode(missing_request, crate::ReplayLimits::default()),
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
        super::decode(malformed, crate::ReplayLimits::default()),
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
        super::decode(malformed_source, crate::ReplayLimits::default()),
        Err(ReplayRequestRefusal::InvocationIdentity {
            pointer: "/replay/source/invocation",
            cause: InvocationIdentityCause::Invalid,
        })
    ));

    let mut substituted = wire(1);
    substituted.invocation.as_mut().unwrap().revision = "other".to_owned();
    assert!(matches!(
        super::decode(substituted, crate::ReplayLimits::default()),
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
    assert!(super::decode(non_function.clone(), crate::ReplayLimits::default()).is_ok());

    let mut non_function_product_invocation = wire(1);
    non_function_product_invocation.replay_target =
        RequestTargetWire::frame_operation(frame_target());
    non_function_product_invocation.source_invocation = None;
    non_function_product_invocation.invocation = Some(crate::test_invocation_ref());
    non_function_product_invocation.observation = None;
    assert!(matches!(
        super::decode(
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
        super::decode(non_function, crate::ReplayLimits::default()),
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
    let request = super::decode(wire(999), crate::ReplayLimits::default()).unwrap();
    assert_eq!(request.stage_limits().bound(Setting::S1Tokens), Some(999));
    assert_eq!(
        request.profile_selections(),
        &[ProfileSelection::new(
            "filament.profile.v1".to_owned(),
            "finite-state".to_owned(),
        )]
    );

    let round_tripped = super::decode(
        crate::replay_request_to_wire(&request)
            .expect("external request target converts"),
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
    assert!(request.byte_provision() == round_tripped.byte_provision());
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

    let other = super::decode(wire(1000), crate::ReplayLimits::default()).unwrap();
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
        let refusal = super::decode(request, ReplayLimits::default())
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
    super::decode(wire(999), ReplayLimits::default())
        .expect("the request decodes without the entry");
    let mut request = wire(999);
    request
        .stage_limits
        .insert("smt_encoding.max_constants".to_owned(), 8);
    let refusal =
        super::decode(request, ReplayLimits::default()).expect_err("a replay encodes no SMT query");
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
    let request = super::decode(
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
    let wire = super::to_wire(&request).expect("external request target converts");
    assert_eq!(
        wire.dependencies,
        entries
            .iter()
            .map(|(entry, _)| entry.clone())
            .collect::<Vec<_>>()
    );
    let round_tripped = super::decode(wire, crate::ReplayLimits::default()).unwrap();
    assert!(round_tripped.dependencies() == request.dependencies());

    // An entry's source absent from the byte provision.
    let mut incomplete = with_dependencies(vec![dependency("test/a", 0x0A)]);
    incomplete.byte_provision.pop();
    let refused = super::decode(incomplete, crate::ReplayLimits::default()).unwrap_err();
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
    let refused = super::decode(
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
    let refused = super::decode(incomplete, crate::ReplayLimits::default()).unwrap_err();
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
    let request = super::decode(wire(1), crate::ReplayLimits::default()).unwrap();
    assert!(request
        .byte_provision()
        .get(&request.sources()[0])
        .is_some());

    // QC-1: a domain package document enters by what it declares.
    let mut domain_package = wire(1);
    domain_package
        .documents
        .push(br#"{"b": 1, "a": [true]}"#.to_vec());
    let admitted = super::decode(domain_package, crate::ReplayLimits::default()).unwrap();
    assert_eq!(admitted.byte_provision().package_documents().count(), 1);

    // Incomplete byte provision: omit the one entry.
    let mut incomplete = wire(1);
    incomplete.byte_provision.clear();
    let refused = super::decode(incomplete, crate::ReplayLimits::default()).unwrap_err();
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
        super::decode(oversized, crate::ReplayLimits::default()),
        Err(ReplayRequestRefusal::BoundExceeded(_))
    ));
    // The bound measures the `dependencies` entries too.
    let (mut entry, bytes) = dependency("test/a", 0x0A);
    entry.identity = "x".repeat(DEFAULT_INPUT_BYTES + 1);
    assert!(matches!(
        super::decode(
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
    let baseline = super::measured_encoded_bytes(&absent);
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
        match super::decode(oversized.clone(), ReplayLimits::default()) {
            Err(refusal) => refusal,
            Ok(_) => panic!("oversized dependency internals bypassed the reader bound"),
        },
        expected(ReplayLimits::default().input_bytes)
    );
    assert_eq!(
        match super::decode(
            oversized.clone(),
            ReplayLimits::default().with_input_bytes(exact - 1)
        ) {
            Err(refusal) => refusal,
            Ok(_) => panic!("one below the complete size must refuse"),
        },
        expected(exact - 1)
    );
    let admitted = super::decode(oversized, ReplayLimits::default().with_input_bytes(exact))
        .expect("the exact complete size fits");
    assert_eq!(
        admitted.dependencies()[0].refinement_internals(),
        Some(rows.as_slice())
    );
    let absent = super::decode(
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
        super::decode(empty, crate::ReplayLimits::default()),
        Err(ReplayRequestRefusal::EmptyBackendIdentity)
    ));
    assert_eq!(
        ReplayRequestRefusal::EmptyBackendIdentity.code(),
        Code::InvalidIdentifier
    );

    let mut spaced = wire(1);
    spaced.backend = " kani ".to_owned();
    let request = super::decode(spaced, crate::ReplayLimits::default()).unwrap();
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
    let request = super::decode(wire(1), crate::ReplayLimits::default()).unwrap();
    let Some(function) = request.replay_target().and_then(ReplayTarget::as_function) else {
        panic!("the wire's target is a function");
    };
    assert_eq!(function.segments().len(), 2);
    let round_tripped = super::decode(
        super::to_wire(&request).expect("external request target converts"),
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
    let request = super::decode(owned, crate::ReplayLimits::default()).unwrap();
    let target = request.replay_target().unwrap();
    assert_eq!(target.function_owner(), Some(&owner));
    assert_eq!(target.as_function(), Some(&function));
    let again = super::decode(
        super::to_wire(&request).expect("external request target converts"),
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
    let plain = super::decode(plain, crate::ReplayLimits::default()).unwrap();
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
    let refusal = super::decode(orphan, crate::ReplayLimits::default()).unwrap_err();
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
    let refusal = super::decode(wire.clone(), crate::ReplayLimits::default()).unwrap_err();
    assert_eq!(
        refusal,
        ReplayRequestRefusal::ObservationIdentity {
            pointer: "/replay/observation",
            cause: InvocationIdentityCause::Unknown,
        }
    );

    wire.observation = None;
    let request = super::decode(wire, crate::ReplayLimits::default()).unwrap();
    assert_eq!(request.over(), Some(&binding));

    let round_tripped = super::decode(
        super::to_wire(&request).expect("external request target converts"),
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
            kind: fsl_route::deadlock::ObligationKind::StateGraphAuthored(crate::target::test_key()),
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
    super::decode(wire, crate::ReplayLimits::default()).unwrap_err()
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
        let request = super::decode(wire, crate::ReplayLimits::default()).unwrap();
        assert_eq!(request.replay_target(), Some(&target));
        let again = super::decode(
            super::to_wire(&request).expect("external request target converts"),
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
        let request = super::decode(wire, crate::ReplayLimits::default()).unwrap();
        assert_eq!(
            request
                .replay_target()
                .and_then(ReplayTarget::occurrence_key),
            Some(&key)
        );
        let again = super::decode(
            super::to_wire(&request).expect("external request target converts"),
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
    let request = super::decode(request_wire, crate::ReplayLimits::default()).unwrap();
    assert_eq!(request.replay_target(), None);
    assert!(matches!(request.source(), ReplaySource::ModelGraph(_)));

    let mut with_target = wire(1);
    with_target.source = model_graph_source();
    with_target.observation = None;
    assert!(matches!(
        super::decode(with_target, crate::ReplayLimits::default()),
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
        super::decode(ordinary_without_target, crate::ReplayLimits::default()).unwrap_err(),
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
    let refused = super::decode(bad_profile, crate::ReplayLimits::default())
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
    let request = super::decode(request_wire, crate::ReplayLimits::default()).unwrap();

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
        Some(fsl_package_base::obligation_identity::ModelIdentity::new(
            "test/counter",
        )),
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
            super::decode(request_wire.clone(), crate::ReplayLimits::default()),
            Err(ReplayRequestRefusal::MissingReplayTarget)
        ),
        "external FR-323 decoding must not accept the internal source"
    );
    let request = super::decode_model_subject(
        request_wire,
        target.clone(),
        crate::ReplayLimits::default(),
        false,
    )
    .expect("the typed internal request accepts no FR-323 target");
    assert_eq!(request.model_subject_target(), Some(&target));
    assert_eq!(request.obligation_identity(), identity);
    assert!(matches!(
        super::to_wire(&request),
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
