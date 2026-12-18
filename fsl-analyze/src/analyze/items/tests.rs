// SPDX-License-Identifier: AGPL-3.0-or-later
use std::collections::BTreeMap;

use fsl_foundation::Code;
use fsl_replay::statistical::StatisticalRefusal;
use fsl_replay::{IncompleteCause, TerminalValue};
use fsl_semantics::model::observation::AdmissionRecord;
use ix_trace_rs::trace;
use serde_json::json;

use super::*;

fn assert_handed_off_accounting<Record>(
    mut record: crate::analyze::AnalyzeRecord<Record>,
    accounting: Result<
        fsl_replay::outcome::accounting::ItemAccounting,
        fsl_replay::outcome::accounting::AccountingError,
    >,
    index: RequestIndex,
    entry: &str,
    result_record: bool,
    handed_off: bool,
) {
    use fsl_replay::outcome::accounting::AccountingSettlement;

    restore_native_protocol_accounting(&mut record, accounting, handed_off);
    let retained = record
        .accounting
        .as_ref()
        .as_ref()
        .expect("restored accounting");
    assert_eq!(retained.request_index(), index.get() as u64, "{entry}");
    assert_eq!(
        retained.settled_by(),
        if result_record {
            AccountingSettlement::Result
        } else {
            AccountingSettlement::Disposition
        },
        "the entry keeps its result or identity-only disposition"
    );
    assert_eq!(
        retained.spill_memory_ceiling_bytes(),
        result_record.then_some(4096),
        "{entry} retains producer spill for results and keeps dispositions identity-only"
    );
}

#[trace("FR-226-AC-13", "FR-621-AC-37")]
#[test]
fn native_main_record_returns_seeded_accounting_for_each_early_entry() {
    use fsl_foundation::budget::{DiagnosticBudget, DiagnosticGrant, OutputAdmissionLimits};
    use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};

    let engine = crate::analyze::Engine::model_check().expect("registered model-check engine");
    let cancel = filament_exact::Cancel::new();
    let grant = DiagnosticGrant {
        retained_bytes: 1_000_000,
        scalar_limits: fsl_replay::spine::default_accounting(1_000_000),
        max_candidates: 1_000_000,
    };
    let diagnostic_budget = DiagnosticBudget::new(1_000_000, grant.scalar_limits, &cancel);
    let diagnostics =
        fsl_eval::simulation::protocol::LoadBufferingDiagnostics::new(&diagnostic_budget, &grant);
    let identity = filament_semantic_value::identity_limits::IdentityLimits {
        input_bytes: filament_semantic_value::identity_limits::DEFAULT_IDENTITY_INPUT_BYTES,
    };
    let mut output = fsl_foundation::budget::OutputAdmission::new(OutputAdmissionLimits {
        work_units: 1_000_000,
        output_bytes: 1_000_000,
    });

    use fsl_eval::model_subject::{ModelInstance, RoleBinding};
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelCheckInput, ModelSystem, PopulationUniverse,
    };
    use fsl_eval::simulation::protocol::{
        ProtocolLoopProofKind, ProtocolLoopProofTarget, ProtocolSystem, Sc,
    };
    use fsl_foundation::SourceIdentity;
    use fsl_replay::spine::{
        check, parse, select, DependencyInput, ParseRequest, SpineLimits, UnitCheckOptions,
    };
    use fsl_semantics::model::observation::DocumentRef;
    use std::collections::BTreeMap;

    let model_bytes = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../examples/config-version/model.semantic-ir.json"
    ));
    let model_inputs = fsl_model_intake::package_input([model_bytes.as_slice()])
        .expect("the original configuration model is admitted");
    let source_text = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
protocol Flow using p over (input: Boolean) on origin {
  role Observer on M::ConfigVersion;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}
"#;
    let source = SourceIdentity::new("test", "native-accounting-handoff");
    let spine = SpineLimits::default();
    let parsed = parse(
        &ParseRequest {
            source: &source,
            path: "native-accounting-handoff.native",
            bytes: source_text.as_bytes(),
        },
        spine.source,
        &cancel,
    )
    .expect("the protocol source parses")
    .into_value();
    let selected = select(&parsed, &model_inputs, spine.model, &cancel)
        .expect("the protocol model is selected")
        .into_value();
    let dependencies = DependencyInput::default();
    let checked = check(
        &parsed,
        UnitCheckOptions::new(
            "native-accounting-handoff".to_owned(),
            &selected,
            &dependencies,
            spine,
            &cancel,
        ),
    )
    .expect("the source protocol checks")
    .into_value();
    let package = checked.package();
    let initial = DocumentRef {
        authority: "test".to_owned(),
        identity: "native-accounting-handoff".to_owned(),
    };
    let snapshots = BTreeMap::from([(
        initial.clone(),
        serde_json::json!({
            "format":"filament.state.snapshot/v1",
            "identity":{"authority":"test","identity":"native-accounting-handoff"},
            "observation":"current",
            "model":{"identity":"example/config-version"},
            "anchor":{"kind":"initialization","name":"start"},
            "populations":[{"population":"ix://example/config-version/config_history",
                "complete":true,"objects":[{"key":"c1",
                    "type":"ix://example/config-version/ConfigVersion",
                    "fields":{"versionNumber":{"integer":"1"},"parent":{"absent":{}}}}]}]
        })
        .to_string()
        .into_bytes(),
    )]);
    let population = filament_checked::key::DeclarationKey {
        package: "example/config-version".to_owned(),
        node: "ix://example/config-version/config_history".to_owned(),
    };
    let subject_limits = fsl_eval::simulation::model::SubjectRunLimits {
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        observation: fsl_semantics::model::observation::ObservationLimits::default(),
        expansion: ExpansionLimits {
            max_candidates: 100,
        },
        evaluation_live_occurrences: 1_048_576,
        accounting_work_units: 1_000_000,
        meter: fsl_replay::spine::default_accounting(1_000_000),
        emit: fsl_package::EmitLimits::new(1_000_000),
    };
    let subject = crate::protocol_analysis::protocol_subject(
        crate::protocol_analysis::SubjectPackage {
            input: ModelCheckInput::source(package),
            packages: &model_inputs,
            snapshots: &snapshots,
        },
        crate::protocol_analysis::SubjectBindings {
            protocol: "Flow".to_owned(),
            over: ModelInstance {
                population: population.clone(),
                key: "c1".to_owned(),
            },
            roles: vec![RoleBinding {
                role: "Observer".to_owned(),
                model: "example/config-version".to_owned(),
            }],
            capacities: Vec::new(),
            memory: Vec::new(),
            initial: vec![initial],
            universes: vec![PopulationUniverse {
                population,
                keys: vec!["c1".to_owned()],
            }],
            normalization: subject_limits.normalization,
            observation: subject_limits.observation,
            expansion: subject_limits.expansion,
            meter: subject_limits.meter,
            emit: subject_limits.emit,
        },
    )
    .expect("the original protocol subject resolves");

    // Exercise the actual no-construction, model-prepared and recovered
    // construction callbacks. The latter two own the original model products
    // and run the production native diagnostic consumer before restoring the
    // same accounting borrow.
    let cases = [
        (
            "unprepared Ok",
            Ok(fsl_replay::ModelCheckOutcome::BoundReached {
                depth: 1,
                stats: fsl_replay::RunStats::default(),
            }),
            true,
        ),
        (
            "unprepared refusal",
            Err(ModelCheckRefusal::Workers),
            false,
        ),
        (
            "model-prepared",
            Ok(fsl_replay::ModelCheckOutcome::BoundReached {
                depth: 1,
                stats: fsl_replay::RunStats::default(),
            }),
            true,
        ),
        (
            "construction-prepared",
            Ok(fsl_replay::ModelCheckOutcome::BoundReached {
                depth: 1,
                stats: fsl_replay::RunStats::default(),
            }),
            true,
        ),
    ];

    for (offset, (entry, result, result_record)) in cases.into_iter().enumerate() {
        let index = RequestIndex::new(offset);
        let report = if result_record {
            EngineReport::FiniteHyper(Box::new(crate::analyze::FiniteHyperReport {
                terminal: fsl_replay::TerminalRecord::incomplete(
                    index,
                    engine.id().clone(),
                    IncompleteCause::CertificateUnchecked,
                ),
                counterexample: None,
            }))
        } else {
            EngineReport::Refused(Refusal::Unsupported(CatalogCode::new(
                "unsupported_construct",
                "test-finalizer-refusal",
            )))
        };
        let mut reports = Some(report);
        let mut finalizer = NativeProtocolSettlement {
            finish: Some(
                move |_: Result<
                    fsl_replay::ModelCheckOutcome<ProtocolTransition>,
                    ModelCheckRefusal,
                >,
                      _: Option<filament_exact::ObjectReference>,
                      _: &mut fsl_foundation::budget::OutputAdmission|
                      -> Result<EngineReport, AnalyzeRefusal> {
                    Ok(reports.take().expect("one report"))
                },
            ),
            transform: Some(|report: EngineReport| report),
            owner: &mut output,
            backend: Some(engine.id().clone()),
            index,
            kind: Capability::TemporalSatisfaction,
            engine: &engine,
            claim: None,
            cancel: &cancel,
            diagnostics: &diagnostics,
            identity,
            session: fsl_eval::simulation::model::native_protocol_session_policy(),
            applicable: false,
            accounting_handed_off: false,
        };
        let mut accounting = Ok(ItemAccounting::new(index, AccountingSettlement::Result)
            .expect("valid request index and result settlement"));
        accounting
            .as_mut()
            .expect("seeded accounting")
            .set_spill_memory_ceiling(4096)
            .expect("valid spill ceiling");
        if entry.starts_with("unprepared") {
            let (record, _, _, _) = finalizer
                .unprepared(result, Some(&mut accounting))
                .unwrap_or_else(|error| panic!("{entry} settlement: {error:?}"));
            assert!(
                finalizer.accounting_handed_off,
                "{entry} reports the borrow"
            );
            assert_handed_off_accounting(
                record,
                accounting,
                index,
                entry,
                result_record,
                finalizer.accounting_handed_off,
            );
        } else if entry == "model-prepared" {
            let model = ModelSystem::new(subject.model.simulation.clone())
                .expect("the original model system prepares");
            let (record, _, _, _) = finalizer
                .model_prepared(result, model, Some(&mut accounting))
                .unwrap_or_else(|error| panic!("{entry} settlement: {error:?}"));
            assert!(
                finalizer.accounting_handed_off,
                "{entry} reports the borrow"
            );
            assert_handed_off_accounting(
                record,
                accounting,
                index,
                entry,
                result_record,
                finalizer.accounting_handed_off,
            );
        } else {
            let model = ModelSystem::new(subject.model.simulation.clone())
                .expect("the original model system prepares");
            let result_for_callback = result;
            let (record, _, _, _) = ProtocolSystem::new_with_preparation_recovery(
                model,
                &subject,
                Sc,
                Some(ProtocolLoopProofTarget {
                    repeat: filament_checked::model::protocol::ProtocolNodeId::new(usize::MAX),
                    kind: ProtocolLoopProofKind::Invariant,
                }),
                |construction, recovered| {
                    assert!(construction.is_err(), "invalid target exercises recovery");
                    let preparation = recovered.expect("the actual prepared owner is recovered");
                    finalizer
                        .construction_prepared(
                            result_for_callback,
                            preparation,
                            3,
                            Some(&mut accounting),
                        )
                        .unwrap_or_else(|error| panic!("{entry} settlement: {error:?}"))
                },
            );
            assert!(
                finalizer.accounting_handed_off,
                "{entry} reports the borrow"
            );
            assert_handed_off_accounting(
                record,
                accounting,
                index,
                entry,
                result_record,
                finalizer.accounting_handed_off,
            );
        }
    }
}

#[test]
#[trace("FR-630-AC-13")]
fn refinement_dependency_native_denial_keeps_original_stage_budget() {
    use filament_contract_model::{
        NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
    };
    let mut budget = NativeJoinBudget::new(3, 7);
    let denied = budget.accounted_charge(
        NativeJoinChargeKind::Work,
        4,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "refinement_abstract_owner",
        },
    );
    assert!(
        denied.is_err(),
        "the actual original owner's allowance is exhausted"
    );
    let failure = fsl_package_base::NativeJoinFailure::UnitDefinitions {
        setting: fsl_foundation::Setting::I2WorkUnits,
    }
    .with_budget(&budget);
    let refusal = model_refusal(ModelCheckRefusal::RefinementSubject(Box::new(
        fsl_replay::ProtocolSystemsRefusal::Package(Box::new(
            fsl_eval::simulation::model::PendingPackageForm::World(Box::new(
                fsl_package::BareSelectionFailure::NativeJoin(failure),
            )),
        )),
    )));
    let Refusal::FailedWithDetail(code, detail) = refusal else {
        panic!("the native stage limit must retain its own diagnostic");
    };
    assert_eq!(
        code,
        CatalogCode::new("stage_limit_exceeded", "work-budget-exceeded")
    );
    assert_eq!(detail["setting"], "i2.work_units");
    assert_eq!(detail["bound"], "3");
    assert_eq!(detail["actual"], "4");
    assert!(
        matches!(model_refusal(ModelCheckRefusal::RefinementSubject(Box::new(
            fsl_replay::ProtocolSystemsRefusal::BudgetUnavailable,
        ))), Refusal::Failed(code) if code == BROKEN),
        "missing or poisoned authority invents no replacement budget limit"
    );
}

#[test]
#[trace("FR-621-AC-40")]
fn temporal_conversion_refusal_retains_the_actual_unspelled_member() {
    let mut found: fsl_replay::TemporalCounterexample = fsl_replay::TemporalCounterexample {
        initial_state: 0,
        prefix: Vec::new(),
        over_binding: None,
        fairness: Vec::new(),
        kind: fsl_replay::CounterexampleKind::Formula,
        lasso: Some(fsl_replay::Lasso {
            entry: 0,
            terminal_stutter: true,
            terminal_stutter_delay: None,
        }),
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    let error = fsl_replay::temporal_wire(&found, None, None)
        .expect_err("an initial terminal stutter has no retained terminal state");
    let Refusal::FailedWithDetail(code, detail) = counterexample_wire_refusal(error) else {
        panic!("the original conversion fault retains its detail");
    };
    assert_eq!(code, BROKEN);
    assert_eq!(
        detail.as_ref(),
        &serde_json::Map::from_iter([(
            "member".to_owned(),
            serde_json::json!("initial terminal stutter")
        )])
    );
    found.lasso = None;
    let wire = fsl_replay::temporal_wire(&found, None, None)
        .expect("the finite empty prefix has its ordinary spelling");
    assert_eq!(wire["kind"], "formula");
    assert_eq!(wire["prefix"], serde_json::json!([]));
    assert_eq!(wire["loop"], serde_json::json!([]));
}

fn record(code: Code, cause: &'static str) -> AdmissionRecord {
    AdmissionRecord {
        catalog: CatalogCode::new(code.as_str(), cause),
        fields: BTreeMap::new(),
        path: Vec::new(),
        kernel: None,
    }
}

/// FR-255-AC-24: a clause-root read that reached a caller `i2.*` limit
/// keeps that limit (`stage_limit_exceeded`, setting, bound, count), and
/// does not become the broken-invariant failure.
#[trace("TC-3242", "FR-255-AC-1")]
#[test]
fn a_clause_root_limit_refusal_keeps_its_setting_bound_and_actual() {
    let limit = fsl_foundation::diagnostic::LimitExceeded::new(
        fsl_foundation::Setting::I2InputBytes,
        1_000,
        1_001,
    );
    let refusal = model_refusal(ModelCheckRefusal::Item(ItemRefusal::ClauseRoot(
        ClauseRootRefusal::Limit(limit),
    )));
    let Refusal::FailedWithDetail(code, detail) = refusal else {
        panic!("a failed refusal carrying the limit");
    };
    assert_eq!(code.code(), "stage_limit_exceeded");
    assert_ne!(code, BROKEN);
    assert_eq!(detail["setting"], "i2.input_bytes");
    assert_eq!(detail["bound"], "1000");
    assert_eq!(detail["actual"], "1001");
}

fn code(refusal: &Refusal) -> Option<String> {
    match refusal {
        Refusal::ReplayMaterialization(original) => original
            .cause()
            .map(|cause| format!("{}/{cause}", original.code().as_str())),
        Refusal::ReferenceOutput(cause) => Some(cause.catalog_code().to_string()),
        Refusal::Recording(cause) => Some(
            cause
                .native_join()
                .and_then(|native| native.limit())
                .map_or_else(
                    || cause.code(),
                    filament_semantic_value::catalog::CatalogCoded::catalog_code,
                )
                .to_string(),
        ),
        Refusal::Declined(_, _, code)
        | Refusal::DeclinedWithDetail(_, _, code, _)
        | Refusal::DeclinedWithAdmissionDiagnostic(_, _, code, _, _)
        | Refusal::DeclinedWithOutcomeDiagnostic(_, _, code, _)
        | Refusal::Unsupported(code)
        | Refusal::InvalidRequest(code)
        | Refusal::UnsupportedWithDetail(code, _)
        | Refusal::FailedWithDetail(code, _)
        | Refusal::Failed(code) => Some(code.to_string()),
        Refusal::UnavailableEmission(refusal) => Some(refusal.code().to_string()),
        Refusal::ReplayInputBytes(_) => Some("stage_limit_exceeded".to_owned()),
        Refusal::RequiresBound
        | Refusal::ProtocolRequiresBound(_)
        | Refusal::OperationContractRequiresBound { .. }
        | Refusal::RequiresFiniteHyperBound { .. }
        | Refusal::NotStatistical
        | Refusal::InvalidOptionValue { .. }
        | Refusal::NotEmitted
        | Refusal::UnsupportedConstruct(_)
        | Refusal::Incomplete(_)
        | Refusal::SpillStorage(_)
        | Refusal::Allocation { .. }
        | Refusal::NativeStatistical(_)
        | Refusal::NativeExactBuild(_)
        | Refusal::NativeProduct(_)
        | Refusal::GraphStopRetention { .. }
        | Refusal::NativeGraphConstruction { .. }
        | Refusal::NativeGraphAllocation { .. }
        | Refusal::NativeReplayAllocation(_)
        | Refusal::UnboundProtocolCapacities(_)
        | Refusal::TaskReplay(_)
        | Refusal::TaskCounterexampleWire(_)
        | Refusal::Identity(_) => None,
    }
}

/// FR-281-AC-11: a refused admission is `declined` `invalid-input` and an
/// incomplete one `incomplete-input`, each carrying the record's full
/// code and cause, and an admission fault is `failed`.
#[trace("TC-763", "FR-281-AC-11")]
#[test]
fn admission_declines_with_the_records_full_diagnostic() {
    let refused = AdmissionFailure::Refused(Box::new(record(
        Code::InvalidRuntimeInput,
        "wrong-role-mapping",
    )));
    let Refusal::Declined(cause, decline, diagnostic) = admission(&refused) else {
        panic!("expected declined");
    };
    assert_eq!(cause, ProofRefusalCause::InvalidInput);
    assert_eq!(decline, DeclineCode::Fsl(Code::InvalidRuntimeInput));
    assert_eq!(
        diagnostic.to_string(),
        "invalid_runtime_input/wrong-role-mapping"
    );

    let incomplete = AdmissionFailure::Incomplete(Box::new(record(
        Code::UnavailableObservation,
        "missing-required-artifact",
    )));
    let Refusal::Declined(cause, _, diagnostic) = admission(&incomplete) else {
        panic!("expected declined");
    };
    assert_eq!(cause, ProofRefusalCause::IncompleteInput);
    assert_eq!(
        diagnostic.to_string(),
        "unavailable_observation/missing-required-artifact"
    );
}

/// The existing item diagnostic retains the selected snapshot identity,
/// the admission's population-relative pointer and its original message.
#[trace("FSpec-FR-520-AC-15", "FSpec-FR-739-AC-3", "FR-663-AC-5")]
#[test]
fn selected_snapshot_admission_keeps_its_document_locus() {
    let document = fsl_semantics::model::observation::DocumentRef {
        authority: "test-authority".into(),
        identity: "snapshot-1".into(),
    };
    let mut admission = record(Code::InvalidRuntimeInput, "invalid-value");
    admission.fields = BTreeMap::from([
        ("document", document.identity.clone()),
        ("population", "workers".into()),
        ("object", "worker-1".into()),
        ("member", "enabled".into()),
        ("path", "/populations/0/objects/0/fields/enabled".into()),
    ]);
    let failure = AdmissionFailure::Refused(Box::new(admission));

    let Refusal::DeclinedWithAdmissionDiagnostic(_, _, _, detail, diagnostic) =
        selected_snapshot_admission(&failure, &document, None)
    else {
        panic!("selected document refusal retains its item diagnostic");
    };
    let wire = serde_json::to_value(diagnostic).expect("diagnostic serializes");
    assert_eq!(wire["code"], "invalid_runtime_input");
    assert_eq!(wire["cause"], "invalid-value");
    assert_eq!(wire["message"], failure.to_string());
    assert_eq!(wire["locus"]["kind"], "document");
    assert_eq!(wire["locus"]["document"]["authority"], "test-authority");
    assert_eq!(wire["locus"]["document"]["identity"], "snapshot-1");
    assert_eq!(wire["locus"]["path"], serde_json::Value::Null);
    assert_eq!(
        wire["locus"]["pointer"],
        "/populations/0/objects/0/fields/enabled"
    );
    assert_eq!(
        wire["locus"]["object"],
        json!({"population": "workers", "key": "worker-1"})
    );
    assert_eq!(wire["locus"]["member"], "enabled");
    assert_eq!(
        detail["path"],
        json!("/populations/0/objects/0/fields/enabled")
    );

    let Refusal::DeclinedWithAdmissionDiagnostic(_, _, _, _, diagnostic) =
        selected_snapshot_admission(&failure, &document, Some("/caller/snapshot.json"))
    else {
        panic!("selected document refusal retains its item diagnostic");
    };
    let wire = serde_json::to_value(diagnostic).expect("diagnostic serializes");
    assert_eq!(wire["locus"]["path"], "/caller/snapshot.json");
}

/// FR-1000-AC-4/10: subject-binding admission fields reach the outcome's
/// structured diagnostic details.
#[trace("TC-2957", "FR-1000-AC-4", "FR-1000-AC-10")]
#[test]
fn admission_preserves_reference_literal_type_and_key_details() {
    let mut admission_record = record(Code::IllTyped, "operator-ineligible");
    admission_record.fields.insert("type", "Counter".to_owned());
    admission_record.fields.insert("key", "62".to_owned());
    let failure = AdmissionFailure::Refused(Box::new(admission_record));
    let Refusal::DeclinedWithDetail(_, _, diagnostic, details) = admission(&failure) else {
        panic!("expected the admission fields to be retained");
    };
    assert_eq!(diagnostic.to_string(), "ill_typed/operator-ineligible");
    assert_eq!(details["type"], "Counter");
    assert_eq!(details["key"], "62");
}

/// FR-281-AC-11: a malformed symmetry declaration is `declined`,
/// `invalid-input`, `invalid_runtime_input`/`invalid-value`.
#[trace("TC-763", "FR-281-AC-11")]
#[test]
fn symmetry_declines_invalid_value() {
    let Refusal::Declined(cause, decline, diagnostic) = symmetry() else {
        panic!("expected declined");
    };
    assert_eq!(cause, ProofRefusalCause::InvalidInput);
    assert_eq!(decline, DeclineCode::Fsl(Code::InvalidRuntimeInput));
    assert_eq!(diagnostic, INVALID_VALUE);
}

/// QSL-1039: a refused `holds` atom settles `failed` with the refusal's
/// own code and cause as FR-203 and FR-192 settle the same outcome, a
/// refusal naming none and a non-refusal settle the broken invariant,
/// and an unobservable state settles by its stop's own cause.
#[trace("TC-763")]
#[test]
fn a_refused_holds_atom_and_an_unobservable_state_settle_failed_with_their_own_code() {
    use filament_exact::{BoundViolation, CardinalityBound, CollectionKind, Refusal as Kernel};

    let failed = |refusal: ModelCheckRefusal| match model_refusal(refusal) {
        Refusal::Failed(code) => code,
        _ => panic!("expected failed"),
    };
    let above = Kernel::CardinalityOutOfBound {
        violation: BoundViolation::AboveMaximum,
        kind: CollectionKind::Set,
        bound: CardinalityBound::new(0, 1).expect("a bound"),
        count: 2,
    };
    assert_eq!(
        failed(ModelCheckRefusal::AtomRefused(
            ClauseOutcome::KernelRefused(above)
        )),
        CatalogCode::new("cardinality_out_of_bound", "above-maximum")
    );
    let family = CatalogCode::new("integer_out_of_domain", "outside-domain");
    assert_eq!(
        failed(ModelCheckRefusal::AtomRefused(
            ClauseOutcome::FamilyRefused(family)
        )),
        family
    );
    assert_eq!(
        failed(ModelCheckRefusal::AtomRefused(ClauseOutcome::NotBoolean)),
        BROKEN
    );
    let exhausted = CatalogCode::new("resource_exhausted", "insufficient-next-charge");
    assert_eq!(
        failed(ModelCheckRefusal::StateUnobservable(
            fsl_eval::simulation::ExpansionStop {
                allocation_requested: None,
                cause: exhausted,
                limit: None
            }
        )),
        exhausted
    );
    assert_eq!(
        failed(ModelCheckRefusal::StateUnobservable(
            fsl_eval::simulation::ExpansionStop {
                allocation_requested: None,
                cause: BROKEN,
                limit: None
            }
        )),
        BROKEN
    );
}

/// FR-281's table: only a refusal whose own code is `unsupported_*` is
/// `unsupported`; liveness and hyper request or engine defects are
/// `failed`.
#[trace("TC-763", "FR-281-AC-11")]
#[test]
fn model_refusals_are_unsupported_only_for_unsupported_codes() {
    let unsupported = |refusal: ModelCheckRefusal| match model_refusal(refusal) {
        Refusal::Unsupported(code) => Some(code.to_string()),
        _ => None,
    };
    let failed = |refusal: ModelCheckRefusal| match model_refusal(refusal) {
        Refusal::Failed(code) => Some(code.to_string()),
        _ => None,
    };
    let not_yet = Some("unsupported_construct/not-yet-implemented".to_owned());
    let broken = Some("runtime_invariant/established-invariant-broken".to_owned());
    // QSL-2850: a routing fault is the engine's own (`failed`), never a form
    // the spec defines and no engine builds.
    for fault in [
        ModelCheckRefusal::Hyper(HyperRefusal::FormNotDecided {
            form: Some(filament_checked::model::hyper::HyperForm::StepRelation),
        }),
        ModelCheckRefusal::Hyper(HyperRefusal::NotSingleExistential { form: None }),
    ] {
        let shown = format!("{fault:?}");
        assert_eq!(failed(fault), broken, "{shown}");
    }
    assert_eq!(
        failed(ModelCheckRefusal::ConcreteProtocolMismatch),
        Some(super::INVALID_VALUE.to_string())
    );
    // The forms the spec defines and EN-1 does not build stay unbuilt.
    for unbuilt in [
        ModelCheckRefusal::ProtocolAbstractSide,
        ModelCheckRefusal::FormNotDecided {
            form: Some(filament_semantic_value::fairness::PropertyForm::Liveness),
        },
        ModelCheckRefusal::Hyper(HyperRefusal::FormNotDecided {
            form: Some(filament_checked::model::hyper::HyperForm::Other {
                reason:
                    filament_checked::model::hyper::HyperUnsupported::ExistentialBeforeUniversal,
            }),
        }),
    ] {
        let shown = format!("{unbuilt:?}");
        assert_eq!(unsupported(unbuilt), not_yet, "{shown}");
    }
    // Open question (FR-337 standing decision QSL-1092; FR-174 states no
    // verdict): the current outcome is pinned, not decided.
    assert_eq!(
        unsupported(ModelCheckRefusal::CaptureRead {
            clause: "c".to_owned(),
            capture: "x".to_owned()
        }),
        not_yet
    );
    assert_eq!(
        unsupported(ModelCheckRefusal::Hyper(
            HyperRefusal::ConstraintUndefined {
                cause: fsl_eval::temporal::UndefinedCause::Kernel(
                    filament_exact::Undefined::DivisionByZero
                )
            }
        )),
        not_yet
    );
    assert_eq!(
        unsupported(ModelCheckRefusal::FormNotDecided { form: None }),
        not_yet
    );
    assert_eq!(
        unsupported(ModelCheckRefusal::Hyper(HyperRefusal::FormNotDecided {
            form: None
        })),
        not_yet
    );
    assert_eq!(
        failed(ModelCheckRefusal::Liveness(
            LivenessRefusal::UnknownOperation {
                name: "op".to_owned()
            }
        )),
        Some("invalid_runtime_input/invalid-value".to_owned())
    );
    assert_eq!(
        failed(ModelCheckRefusal::Hyper(HyperRefusal::SubjectCount {
            expected: 2,
            found: 1
        })),
        Some("invalid_runtime_input/invalid-value".to_owned())
    );
    assert_eq!(
        failed(ModelCheckRefusal::Hyper(HyperRefusal::UnknownOperation {
            name: "op".to_owned()
        })),
        Some("invalid_runtime_input/invalid-value".to_owned())
    );
    assert_eq!(
        failed(ModelCheckRefusal::Hyper(HyperRefusal::NoPartnerPath)),
        Some("runtime_invariant/established-invariant-broken".to_owned())
    );
    assert_eq!(
        failed(ModelCheckRefusal::UnknownConstraint {
            name: "c".to_owned()
        }),
        Some("invalid_runtime_input/invalid-value".to_owned())
    );
    assert!(matches!(
        model_refusal(ModelCheckRefusal::Admission(Box::new(
            AdmissionFailure::Refused(Box::new(record(
                Code::InvalidRuntimeInput,
                "wrong-role-mapping",
            )))
        ))),
        Refusal::Declined(..)
    ));
}

/// FR-281's table for EN-4: a refused predicate is not intercepted, so
/// `analyze` settles it as FR-192-AC-7's rows do (a family refusal by its
/// own code, an exhausted meter `incomplete`/`limit-reached`, anything else
/// broken), equal to the provider entry's record (FR-280); `NotStatistical`
/// is a disposition; the rest settle through FR-192's map.
#[trace("TC-763", "FR-281-AC-11")]
#[test]
fn statistical_refusals_follow_the_table() {
    use filament_exact::{ChargePoint, Incomplete, Integer, LimitKind};

    let settled = |source: &dyn Fn() -> StatisticalRefusal| match statistical_refusal(source()) {
        EngineReport::Statistical(record, _) => {
            let expected = settle_statistical_refusal(source()).expect("a terminal record");
            assert_eq!(record.diagnostic(), expected.diagnostic());
            match (record.value(), expected.value()) {
                (TerminalValue::Failed, TerminalValue::Failed) => {}
                (
                    TerminalValue::Incomplete(IncompleteCause::LimitReached {
                        limit: fsl_replay::ModelCheckLimit::EvaluationMeter { counter },
                        value,
                        required,
                    }),
                    TerminalValue::Incomplete(IncompleteCause::LimitReached {
                        limit:
                            fsl_replay::ModelCheckLimit::EvaluationMeter {
                                counter: expected_counter,
                            },
                        value: expected_value,
                        required: expected_required,
                    }),
                ) => {
                    assert_eq!(counter, expected_counter);
                    assert_eq!(value, expected_value);
                    assert_eq!(required, expected_required);
                }
                other => panic!("the original refusal table differs: {other:?}"),
            }
            *record
        }
        _ => panic!("expected the map's record"),
    };
    let outside = CatalogCode::new("integer_out_of_domain", "outside-domain");
    let family =
        settled(&|| StatisticalRefusal::PredicateRefused(ClauseOutcome::FamilyRefused(outside)));
    assert!(matches!(family.value().native_value(), TerminalValue::Failed));
    assert_eq!(family.diagnostic(), Some(outside));

    let exhausted = settled(&|| {
        StatisticalRefusal::PredicateRefused(ClauseOutcome::Incomplete(Incomplete {
            limit_kind: LimitKind::WorkUnits,
            limit: 9,
            consumed: 9,
            next_charge: Integer::from(1_i64),
            charge_point: ChargePoint::TextInputBytes,
        }))
    });
    assert!(matches!(
        exhausted.value(),
        TerminalValue::Incomplete(IncompleteCause::LimitReached { value: 9, .. })
    ));

    let broken = settled(&|| StatisticalRefusal::PredicateRefused(ClauseOutcome::NotBoolean));
    assert!(matches!(broken.value().native_value(), TerminalValue::Failed));
    assert_eq!(broken.diagnostic(), Some(BROKEN));

    let class = |refusal: StatisticalRefusal| match statistical_refusal(refusal) {
        EngineReport::Refused(refusal) => code(&refusal),
        _ => None,
    };
    assert_eq!(
        class(StatisticalRefusal::Admission(Box::new(
            AdmissionFailure::Refused(Box::new(record(
                Code::InvalidRuntimeInput,
                "wrong-role-mapping",
            )))
        ))),
        Some("invalid_runtime_input/wrong-role-mapping".to_owned())
    );
}
#[trace("FR-192-AC-7", "FSpec-FR-331-AC-74")]
#[test]
fn allocation_predicate_refusals_keep_the_original_owned_and_shared_source() {
    use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
    use std::sync::Arc;

    let owned_location = ExpressionLocation::at(ExpressionOwner::Expression, &[4, 1]);
    let owned_chain = owned_location.chain_address();
    let owned = statistical_refusal(StatisticalRefusal::PredicateRefused(
        ClauseOutcome::Allocation {
            requested: 41,
            location: Some(owned_location),
        },
    ));
    let EngineReport::Refused(Refusal::NativeStatistical(original)) = owned else {
        panic!("an owned allocation predicate must retain its original refusal");
    };
    let (requested, location) = original.allocation().expect("allocation metadata");
    assert_eq!(requested, 41);
    let location = location.expect("original expression location");
    assert_eq!(location.chain_address(), owned_chain);
    assert_eq!(location.origin, ExpressionOwner::Expression);
    assert_eq!(location.depth(), 2);
    assert_eq!(location.last_index(), Some(1));
    assert!(matches!(
        original,
        fsl_replay::settle::UnsettledRefusal::PredicateRefused(ClauseOutcome::Allocation { .. })
    ));

    let source = Arc::new(ClauseOutcome::Allocation {
        requested: 43,
        location: Some(ExpressionLocation::at(ExpressionOwner::Expression, &[7, 2])),
    });
    let shared = statistical_refusal(StatisticalRefusal::PredicateShared(Arc::clone(&source)));
    let EngineReport::Refused(Refusal::NativeStatistical(original)) = shared else {
        panic!("a shared allocation predicate must retain its original refusal");
    };
    let (requested, location) = original.allocation().expect("allocation metadata");
    assert_eq!(requested, 43);
    assert_eq!(location.unwrap().last_index(), Some(2));
    let fsl_replay::settle::UnsettledRefusal::PredicateShared(actual) = original else {
        panic!("the shared source variant must remain intact");
    };
    assert!(Arc::ptr_eq(&actual, &source));
}

#[trace("FR-259-AC-7", "FR-259-AC-8")]
#[test]
fn identity_resource_refusals_survive_every_translation_wrapper() {
    use fsl_eval::automaton::{KeyRefusal, TranslationRefusal};
    use fsl_foundation::diagnostic::EncodingRefusal;
    for error in [
        EncodingRefusal::Limit(fsl_foundation::diagnostic::LimitExceeded::new(
            fsl_foundation::Setting::IdentityInputBytes,
            1000,
            1001,
        )),
        EncodingRefusal::Allocation { requested: 4096 },
    ] {
        for refusal in [
            ModelCheckRefusal::Encoding(error.clone()),
            ModelCheckRefusal::Key(KeyRefusal::Canonical(error.clone())),
            ModelCheckRefusal::Item(ItemRefusal::Translation(TranslationRefusal::Key(
                KeyRefusal::Canonical(error.clone()),
            ))),
        ] {
            let Refusal::Identity(actual) = model_refusal(refusal) else {
                panic!("typed identity resource refusal")
            };
            assert_eq!(actual, error);
        }
    }
}

/// FR-255-AC-1: a canonical-encoding refusal inside the independent product
/// checker keeps its type through settlement; only a genuine recompute fault
/// settles `failed` as a broken invariant.
#[trace("FR-255-AC-1")]
#[test]
fn product_closure_identity_refusals_settle_by_kind_and_recompute_stays_a_fault() {
    use fsl_foundation::diagnostic::{EncodingRefusal, LimitExceeded};
    use fsl_replay::{ModelCheckLimit, ProductClosureRefusal};

    let settle = |error: EncodingRefusal| {
        let Ok(Refusal::Identity(error)) =
            product_settlement_refusal(ProductClosureRefusal::Identity(error))
        else {
            panic!("an identity refusal stays an identity refusal");
        };
        crate::analyze::settle_frames::identity_refusal(
            RequestIndex::new(0),
            fsl_replay::BackendId::new("en-1"),
            error,
        )
    };

    let limit = LimitExceeded::new(fsl_foundation::Setting::IdentityInputBytes, 1, 9);
    let record = settle(EncodingRefusal::Limit(limit));
    assert!(matches!(
        record
            .terminal()
            .expect("a terminal record")
            .value()
            .native_value(),
        TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::IdentityInputBytes,
            value: 1,
            ..
        })
    ));

    let allocation = ProductClosureRefusal::Identity(EncodingRefusal::Allocation { requested: 64 });
    assert_eq!(allocation.allocation_requested(), Some(64));
    assert!(matches!(
        product_settlement_refusal(allocation),
        Ok(Refusal::Identity(EncodingRefusal::Allocation {
            requested: 64
        }))
    ));

    let record = settle(EncodingRefusal::NoEncoding("x".to_owned()));
    assert!(matches!(
        record
            .terminal()
            .expect("a terminal record")
            .value()
            .native_value(),
        TerminalValue::Failed
    ));

    assert!(matches!(
        product_settlement_refusal(ProductClosureRefusal::Recompute("product-key")),
        Ok(Refusal::Failed(code)) if code == BROKEN
    ));
}
