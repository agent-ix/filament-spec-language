// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original record ownership; no H-production or wire-projection oracle.

use filament_exact::{Cancel, CancelCause, ScalarLimits};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_foundation::budget::{
    BudgetStop, DiagnosticGrant, DiagnosticStop, DiagnosticWarningStream, OutputAdmission,
    OutputAdmissionLimits,
};
use fsl_foundation::diagnostic::DiagnosticEvaluation;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::outcome::{ModelCheckOutcome, RunStats};
use fsl_replay_base::proof_result::RecordWarning;
use fsl_replay_settle::model_check::settle::record::ModelCheckRecord;
use fsl_replay_settle::model_check::settle::{model_terminal, try_map_model_diagnostics};
use fsl_semantics::model::object_environment::ReferenceOrigins;
use ix_trace_rs::trace;

// The native evaluation deliberately has no Clone / Eq / Serialize capability.
// Record transfer must not add any of those bounds to the original value.
type OriginalStream =
    DiagnosticWarningStream<ModelTransition, DiagnosticEvaluation<ReferenceOrigins>>;

fn settled() -> ModelCheckRecord {
    use fsl_eval::simulation::model::SubjectRunLimits;
    use fsl_replay_base::certificate::subject::vocabulary::{
        CheckedSubject, SubjectBinding, SubjectPackage,
    };
    use fsl_replay_certificate_check::certificate::closure::CertificateRequest;
    let packages = fsl_semantics::model::intake::ModelPackageInput::default();
    let composed = crate::composition_fixture::compose(
        fsl_foundation::SourceIdentity::new("diagnostic", "bound-record"),
        "bound-record.native",
        b"language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction ready using v(): Boolean pure { true }\n",
        &packages,
        &fsl_replay_spine::spine::DependencyInput::default(),
        fsl_replay_spine::spine::SpineLimits::default(),
    ).expect("the unconsulted certificate subject is genuinely checked");
    let snapshots = Default::default();
    // This empty-initial request cannot certify anything. BoundReached must
    // settle before consulting it, just as the original panic checker did.
    let certificate = CertificateRequest {
        subject: CheckedSubject {
            package: SubjectPackage::Source {
                package: &composed.package,
                read: None,
            },
            binding: SubjectBinding {
                universe_selectors: Vec::new(),
                packages: &packages,
                snapshots: &snapshots,
                initial: Vec::new(),
                universes: Vec::new(),
            },
            limits: SubjectRunLimits {
                normalization: Default::default(),
                observation: Default::default(),
                expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates: 0 },
                meter: fsl_replay_base::limits::spine_limits::default_accounting(0),
                emit: fsl_package::EmitLimits::fixture(),
            },
            proof_bounds: Vec::new(),
            reference_budget: None,
        },
        package_provision: Ok(None),
        temporal_clock_selections: &[],
        item: fsl_replay_base::model_check::item::CheckItem::DeadlockFreedom,
        smt_encoding: Default::default(),
    };
    let mut owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: u64::MAX,
        output_bytes: u64::MAX,
    });
    fsl_replay_settle::model_check::settle::settle_model_check(
        ModelCheckOutcome::<ModelTransition>::BoundReached {
            depth: 0,
            stats: RunStats::default(),
        },
        fsl_replay_settle::model_check::settle::ModelSettlementRequest {
            certificate: &certificate,
            limits: &ModelCheckLimits::default(),
            cancel: &Cancel::new(),
            clocks: fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Err(fsl_replay_certificate_check::execute::refusal::ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "proof-replay-not-demanded",
                ),
            )),
        },
        &mut owner,
    )
    .expect("a bound-reached record settles")
}

fn bound_depth(value: &crate::TerminalValue) -> Option<u64> {
    match value {
        crate::TerminalValue::Inconclusive(crate::InconclusiveCause::BoundReached { depth }) => {
            Some(*depth)
        }
        _ => None,
    }
}

fn assert_same_bound_model(actual: &ModelCheckRecord, expected: &ModelCheckRecord) {
    assert!(actual.canonical_refusal().is_none());
    assert!(expected.canonical_refusal().is_none());
    assert_eq!(bound_depth(actual.value()), Some(0));
    assert_eq!(bound_depth(actual.value()), bound_depth(expected.value()));
    assert_eq!(actual.label(), expected.label());
    assert_eq!(actual.basis(), expected.basis());
    assert_eq!(actual.execution(), expected.execution());
    assert_eq!(actual.truth(), expected.truth());
    assert_eq!(actual.method(), expected.method());
    assert_eq!(actual.depth(), expected.depth());
    assert_eq!(actual.limits(), expected.limits());
    assert_eq!(actual.limit_reached(), expected.limit_reached());
    assert!(actual.counterexample().is_none());
    assert!(expected.counterexample().is_none());
    assert!(actual.hints().is_empty());
    assert!(expected.hints().is_empty());
    assert!(actual.warnings().is_empty());
    assert!(expected.warnings().is_empty());
    assert!(actual.load_buffering_diagnostics().is_none());
    assert!(expected.load_buffering_diagnostics().is_none());
    assert!(actual.verdict_cancellation().is_none());
    assert!(expected.verdict_cancellation().is_none());
    assert!(actual.memory_bound().is_none());
    assert!(expected.memory_bound().is_none());
    assert!(actual.instance_bound().is_none());
    assert!(expected.instance_bound().is_none());
    assert_eq!(actual.exploration(), expected.exploration());
    assert!(actual.checker().is_none());
    assert!(expected.checker().is_none());
}

fn assert_same_bound_terminal(actual: &crate::TerminalRecord, expected: &crate::TerminalRecord) {
    assert_eq!(actual.request_index(), expected.request_index());
    assert_eq!(actual.backend(), expected.backend());
    assert_eq!(bound_depth(actual.value()), Some(0));
    assert_eq!(bound_depth(actual.value()), bound_depth(expected.value()));
    assert_eq!(actual.warnings().count(), expected.warnings().count());
    assert_eq!(
        actual.load_buffering_diagnostics().is_some(),
        expected.load_buffering_diagnostics().is_some()
    );
    assert_eq!(
        actual.verdict_cancellation(),
        expected.verdict_cancellation()
    );
}

fn zero_grant() -> DiagnosticGrant {
    DiagnosticGrant {
        retained_bytes: 0,
        scalar_limits: ScalarLimits {
            integer_bits: 0,
            decimal_digits: 0,
            scale_expansion: 0,
            text_input_bytes: 0,
            text_scalars: 0,
            normalized_scalars: 0,
            projection_bytes: 0,
            unit_edges: 0,
            value_occurrences: 0,
            work_units: 0,
            result_units: 0,
        },
        max_candidates: 0,
    }
}

fn assert_original_denial(stream: &OriginalStream) {
    let DiagnosticWarningStream::Incomplete {
        warnings,
        cause:
            DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::Budget(BudgetStop::Limit(original)),
                location: None,
                locus: None,
            },
        usage,
    } = stream
    else {
        panic!("the original unlocated retained-byte denial stays native and incomplete");
    };
    assert_eq!(warnings.len(), 1, "preserve the supplied transport prefix");
    assert_eq!(
        original.setting(),
        fsl_foundation::Setting::AnalysisRetainedBytes
    );
    assert_eq!(original.configured_bound(), 0);
    assert_eq!(usage.retained_bytes, 0);
    assert_eq!(usage.work_units, 0);
}

#[trace("FR-226-AC-6", "FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_nonclone_incomplete_moves_through_records_and_survives_conversion_denial() {
    let expected_model = settled();
    let mut expected_terminal =
        model_terminal(settled(), RequestIndex::new(0), BackendId::new("en-1"))
            .expect("ordinary bound settlement");
    let expected_item = crate::OutcomeItem::from_terminal(&mut expected_terminal);

    // These are supplied transport inputs, prepared before the denial. This
    // control does not claim that H validated this pair or that its production
    // cost was zero. Each actual native transition is created by its owner.
    let limits = filament_canonical::Limits::new(1024);
    let load = ModelTransition::new(r#""Cell::load""#.to_owned(), None, vec![], limits)
        .expect("canonical supplied native load");
    let store = ModelTransition::new(r#""Cell::store""#.to_owned(), None, vec![], limits)
        .expect("canonical supplied native store");
    let warnings = vec![RecordWarning::LoadBufferingShape { load, store }];
    let original_prefix_storage = warnings.as_ptr();

    let cancel = Cancel::new();
    let grant = zero_grant();
    let owner = grant.budget(&cancel);
    let original = owner.retain(1).expect_err("actual original owner denial");
    let stream: OriginalStream = DiagnosticWarningStream::Incomplete {
        warnings,
        cause: DiagnosticEvaluation::Stopped {
            cause: DiagnosticStop::Budget(original),
            location: None,
            locus: None,
        },
        usage: owner.usage(),
    };
    let mut model = try_map_model_diagnostics(settled(), |previous| {
        assert!(previous.is_none());
        Ok::<
            _,
            (
                Option<crate::RecordedDiagnosticStream>,
                core::convert::Infallible,
            ),
        >(Some(stream))
    })
    .expect("move original native stream without a shared allocation");
    assert_original_denial(model.load_buffering_diagnostics().unwrap());

    owner.cancel(CancelCause::Deadline);
    model = match try_map_model_diagnostics::<_, _, crate::RecordedDiagnosticStream, _>(
        model,
        |original| {
            let projection = owner.retain(1).expect_err("real later projection denial");
            Err((original, projection))
        },
    ) {
        Err((model, BudgetStop::Cancelled(CancelCause::Deadline))) => model,
        _ => panic!("the separate projection refusal returns the same original native record"),
    };
    assert_original_denial(model.load_buffering_diagnostics().unwrap());

    let mut native = None;
    let model = try_map_model_diagnostics(model, |original| {
        native = original;
        Ok::<_, (Option<OriginalStream>, core::convert::Infallible)>(
            None::<crate::RecordedDiagnosticStream>,
        )
    })
    .expect("move the field out; keep all original model verdict and evidence fields");
    assert_same_bound_model(&model, &expected_model);

    let terminal = model_terminal(model, RequestIndex::new(0), BackendId::new("en-1"))
        .expect("same main verdict conversion");
    let terminal = terminal
        .try_map_load_buffering_diagnostics(|previous| {
            assert!(previous.is_none());
            Ok::<
                _,
                (
                    Option<crate::RecordedDiagnosticStream>,
                    core::convert::Infallible,
                ),
            >(native.take())
        })
        .expect("move the same native input into the original terminal holder");
    assert_original_denial(terminal.load_buffering_diagnostics().unwrap());
    let mut terminal = terminal
        .try_map_load_buffering_diagnostics(|original| {
            native = original;
            Ok::<_, (Option<OriginalStream>, core::convert::Infallible)>(
                None::<crate::RecordedDiagnosticStream>,
            )
        })
        .expect("move the native field back out without copying it");
    assert_same_bound_terminal(&terminal, &expected_terminal);

    let item = crate::OutcomeItem::from_terminal(&mut terminal)
        .try_map_load_buffering_diagnostics(|previous| {
            assert!(previous.is_none());
            Ok::<
                _,
                Box<(
                    Option<crate::RecordedDiagnosticStream>,
                    core::convert::Infallible,
                )>,
            >(native.take())
        })
        .expect("the same OutcomeItem owns a native diagnostic field");
    let stream = item.load_buffering_diagnostics().unwrap();
    assert_original_denial(stream);
    let DiagnosticWarningStream::Incomplete { warnings, .. } = stream else {
        unreachable!("assert_original_denial checked the discriminant");
    };
    assert_eq!(
        warnings.as_ptr(),
        original_prefix_storage,
        "storage proof only: no prefix copy"
    );
    let item = item
        .try_map_load_buffering_diagnostics(|original| {
            native = original;
            Ok::<_, Box<(Option<OriginalStream>, core::convert::Infallible)>>(
                None::<crate::RecordedDiagnosticStream>,
            )
        })
        .expect("preserve all original outcome fields");
    assert_eq!(
        serde_json::to_value(&item).expect("serialize the original outcome projection"),
        serde_json::to_value(&expected_item).expect("serialize the prepared outcome projection")
    );
    assert_original_denial(native.as_ref().unwrap());
    assert_eq!(
        owner.usage().retained_bytes,
        0,
        "record moves allocate no diagnostic envelope"
    );
}

#[trace("FR-226-AC-6", "FSpec-FR-331-AC-79")]
#[test]
fn projected_record_capabilities_and_absence_are_preserved() {
    fn serializable<T: serde::Serialize>() {}
    serializable::<crate::OutcomeItem>();
    fn projected_encoding<T: crate::outcome::ProjectedDiagnosticEncoding>() {}
    projected_encoding::<crate::RecordedDiagnosticStream>();
    let _default_getter: fn(&crate::TerminalRecord) -> Option<&crate::RecordedDiagnosticStream> =
        crate::TerminalRecord::load_buffering_diagnostics;

    let expected = settled();
    assert!(expected.load_buffering_diagnostics().is_none());
    let recovered = try_map_model_diagnostics(settled(), |original| {
        assert!(original.is_none());
        Ok::<
            _,
            (
                Option<crate::RecordedDiagnosticStream>,
                core::convert::Infallible,
            ),
        >(original)
    })
    .expect("absence remains absence with the same projected type");
    assert!(recovered.load_buffering_diagnostics().is_none());
    assert_eq!(recovered.label(), expected.label());
    assert_eq!(recovered.basis(), expected.basis());
    assert_eq!(recovered.execution(), expected.execution());
    assert_eq!(recovered.truth(), expected.truth());
    assert_eq!(recovered.method(), expected.method());
    assert_eq!(recovered.depth(), expected.depth());
    assert_eq!(recovered.limits(), expected.limits());
    assert_eq!(recovered.limit_reached(), expected.limit_reached());
    let bound_depth = |value: &crate::TerminalValue| match value {
        crate::TerminalValue::Inconclusive(crate::InconclusiveCause::BoundReached { depth }) => {
            Some(*depth)
        }
        _ => None,
    };
    assert_eq!(bound_depth(recovered.value()), Some(0));
    assert_eq!(bound_depth(recovered.value()), bound_depth(expected.value()));
}

#[trace("FR-226-AC-6", "FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn prepared_original_targets_receive_the_native_stop_without_late_construction() {
    // All ordinary targets are independently prepared before the native
    // denial. The transfer below only moves existing fields.
    let model = settled();
    let expected_model = settled();
    let mut terminal = model_terminal(settled(), RequestIndex::new(0), BackendId::new("en-1"))
        .expect("original terminal prepared before diagnostics");
    let mut expected_terminal =
        model_terminal(settled(), RequestIndex::new(0), BackendId::new("en-1"))
            .expect("prepare the expected terminal independently");
    let mut item = crate::OutcomeItem::from_terminal(&mut terminal);
    let expected_item = crate::OutcomeItem::from_terminal(&mut expected_terminal);
    let expected_item_wire =
        serde_json::to_value(&expected_item).expect("serialize the prepared outcome projection");
    let previous_stream = || {
        crate::RecordedDiagnosticStream::from_inline(DiagnosticWarningStream::Complete {
            warnings: Vec::new(),
            usage: fsl_foundation::budget::DiagnosticUsage {
                retained_bytes: 0,
                work_units: 0,
            },
        })
        .expect("genuine empty projected completion needs no shared allocation")
    };
    let terminal = terminal
        .try_map_load_buffering_diagnostics(|previous| {
            assert!(previous.is_none());
            Ok::<
                _,
                (
                    Option<crate::RecordedDiagnosticStream>,
                    core::convert::Infallible,
                ),
            >(Some(previous_stream()))
        })
        .expect("target's previous diagnostic is prepared before production");
    let item = item
        .try_map_load_buffering_diagnostics(|previous| {
            assert!(previous.is_none());
            Ok::<
                _,
                Box<(
                    Option<crate::RecordedDiagnosticStream>,
                    core::convert::Infallible,
                )>,
            >(Some(previous_stream()))
        })
        .expect("outcome's previous diagnostic is prepared before production");
    let limits = filament_canonical::Limits::new(1024);
    let load = ModelTransition::new(r#""Cell::load""#.to_owned(), None, vec![], limits)
        .expect("canonical supplied transport load");
    let store = ModelTransition::new(r#""Cell::store""#.to_owned(), None, vec![], limits)
        .expect("canonical supplied transport store");
    let warnings = vec![RecordWarning::LoadBufferingShape { load, store }];
    let original_storage = warnings.as_ptr();
    let cancel = Cancel::new();
    let owner = zero_grant().budget(&cancel);
    let original = owner.retain(1).expect_err("actual original owner denial");
    let stream: OriginalStream = DiagnosticWarningStream::Incomplete {
        warnings,
        cause: DiagnosticEvaluation::Stopped {
            cause: DiagnosticStop::Budget(original),
            location: None,
            locus: None,
        },
        usage: owner.usage(),
    };
    owner.cancel(CancelCause::Deadline);
    let model = match try_map_model_diagnostics(model, |previous| {
        assert!(previous.is_none());
        Ok::<
            _,
            (
                Option<crate::RecordedDiagnosticStream>,
                core::convert::Infallible,
            ),
        >(Some(stream))
    }) {
        Ok(model) => model,
        Err((_, never)) => match never {},
    };
    let (model, terminal, previous) = super::move_model_diagnostics_to_terminal(model, terminal);
    assert!(matches!(
        previous.expect("return the terminal's previous stream").native(),
        DiagnosticWarningStream::Complete { warnings, .. } if warnings.is_empty()
    ));
    assert_same_bound_model(&model, &expected_model);
    assert_original_denial(terminal.load_buffering_diagnostics().unwrap());
    let (terminal, item, previous) =
        crate::move_load_buffering_diagnostics_to_outcome(terminal, item);
    assert!(matches!(
        previous.expect("return the outcome's previous stream").native(),
        DiagnosticWarningStream::Complete { warnings, .. } if warnings.is_empty()
    ));
    assert_same_bound_terminal(&terminal, &expected_terminal);
    let stream = item.load_buffering_diagnostics().unwrap();
    assert_original_denial(stream);
    let DiagnosticWarningStream::Incomplete { warnings, .. } = stream else {
        panic!("the moved native diagnostic stays incomplete");
    };
    assert_eq!(warnings.as_ptr(), original_storage, "same prefix backing");
    let item = match item.try_map_load_buffering_diagnostics(|original| {
        assert_original_denial(original.as_ref().unwrap());
        Ok::<_, Box<(Option<OriginalStream>, core::convert::Infallible)>>(
            None::<crate::RecordedDiagnosticStream>,
        )
    }) {
        Ok(item) => item,
        Err((_, never)) => match never {},
    };
    assert_eq!(
        serde_json::to_value(&item).expect("serialize the moved outcome projection"),
        expected_item_wire
    );
    assert_eq!(owner.usage().retained_bytes, 0);
    assert_eq!(owner.usage().work_units, 0);
    assert!(matches!(
        owner.retain(1),
        Err(BudgetStop::Cancelled(CancelCause::Deadline))
    ));
}
